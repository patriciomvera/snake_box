import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s37988 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 774708755769425936) (lf 9003056054142271029322) (lf 1138823)) (node (lf 3288670225) (lf 7822122132363240767512) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 1044909887320309768) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1007731) (lf 1126008768426885190) (lf 1007731) (lf 1007731))) (node (node (lf 43433863667727) (lf 810737553727979550) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 6862999537914772619308) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176198) (lf 115459056828428) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16846119099) (lf 127556637229126) (lf 16846119099) (lf 16846119099))) (node (node (lf 837756402579759242) (lf 954870335063883822) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 14094180500) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 1125981280233537550) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 129756466200684) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 981896879892283468) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 6051171642093026263048) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465800) (lf 1126015365093998606) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359067) (lf 115461874810922) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188989886728962057) (lf 1080953530431176720) (lf 1126035160866701430) (lf 1188989886728962057)) (node (lf 7717969973) (lf 7896161310237346398232) (lf 7717969973) (lf 7717969973)) (node (lf 16174948559) (lf 9224281838754483224584) (lf 16174948559) (lf 16174948559)) (node (lf 138554908508340) (lf 1126035156705951862) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7600842271574581174410) (lf 878300894658461736) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 137451571470490) (lf 9298113876334496874550) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 115458116468748) (lf 14564384981) (lf 14564384981)) (node (lf 16846348511) (lf 134155988795496) (lf 16846348511) (lf 16846348511))) (node (node (lf 846764701413228684) (lf 927840490224205876) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178125984563269) (lf 1720449) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 84671925141518) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 891802890870767652) (lf 3424553) (lf 3424553))) (node (node (lf 8560118009301034107016) (lf 1117009266760155220) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8634058124478226456770) (lf 882786899952435208) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 15838904428) (lf 16846266603) (lf 16846266603)) (node (lf 3342691) (lf 1126010965704917034) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9597722763) (lf 837759151089598488) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 9297978754052024352796) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 639588115450806284) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929))) (node (node (lf 114910844559497) (lf 1080971124227833896) (lf 114910844559497) (lf 114910844559497)) (node (lf 16980091067) (lf 725157614459142152) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 8707745985290935238668) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 10335109158) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 981884785264377910) (lf 270365) (lf 270365)) (node (lf 118210990497927) (lf 90168610832420) (lf 118210990497927) (lf 118210990497927)) (node (lf 128658297077922) (lf 9076536752677232869390) (lf 128658297077922) (lf 128658297077922)) (node (lf 3408193) (lf 8707755005684329529380) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 5829855753602429288464) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 127552476479496) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 90169885933604) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506545) (lf 9002920942854914785348) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112709673787531) (lf 783715955829489692) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252682408119) (lf 7379454321087469649950) (lf 135252682408119) (lf 135252682408119)) (node (lf 1098997070630109332) (lf 10335911948) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1121531563521933496) (lf 13153894442) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330573028833030774792) (lf 963864889196724268) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 88520081621004) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 9003056020057410568204) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 137449289236522) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629730) (lf 918844286085726280) (lf 94569275629730) (lf 94569275629730)) (node (lf 57729259970569) (lf 115461875310660) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1125977980355821582) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 135247849406502) (lf 3342663) (lf 3342663))) (node (node (lf 3154468903) (lf 7379454313390888255504) (lf 3154468903) (lf 3154468903)) (node (lf 44535523139599) (lf 7231862342004387381256) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194665) (lf 14094073898) (lf 7584194665) (lf 7584194665)) (node (lf 3244411) (lf 1044950575559278662) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 1597579) (lf 819744752043212816) (lf 9224434997425697816650) (lf 1597579)) (node (lf 11879702697) (lf 7379454317788934766616) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 7453367386077380771848) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 1126010967450140746) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87420906365063) (lf 918823944785068062) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416524441) (lf 7600878309163263246382) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951430) (lf 1107970180124688396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 137452242026566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981886983952621706) (lf 981891932828155950) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548449) (lf 311329) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9529802766) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 1062977065743908968) (lf 3490079) (lf 3490079))) (node (node (lf 97318121808009) (lf 954876381639639118) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560226109437932765320) (lf 7305550239107557474312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621220008) (lf 9076897040647423164430) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3318163) (lf 1107993268392067114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 734172511369134104) (lf 9224480056511715786868) (lf 92919001325703)) (node (lf 7718002743) (lf 9298239960631389061144) (lf 7718002743) (lf 7718002743)) (node (lf 14027432081) (lf 1108000966181830664) (lf 14027432081) (lf 14027432081)) (node (lf 13798705064518622167126) (lf 13154598980) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 9346855575561) (lf 878304193193394216) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 8855365006862502707272) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1107962482066243596) (lf 14564368585) (lf 14564368585)) (node (lf 16779231454) (lf 137455329034356) (lf 16779231454) (lf 16779231454))) (node (node (lf 1288081172622204942) (lf 981883685752750132) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 954875284611965122) (lf 16510099574) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777825) (lf 115459056844814) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 1098968476816818212) (lf 3195179) (lf 3195179))) (node (node (lf 1342130966965370923) (lf 1080981571400237142) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478159274122) (lf 1044916486538067976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 90170289455140) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 135254024044586) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624270987) (lf 918823944382414872) (lf 13624270987) (lf 13624270987)) (node (lf 846777897163456660) (lf 7822320292945868685340) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530437) (lf 8559928838321111941132) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955257345633878072) (lf 135250937036836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 878297596391964716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 74769341095944) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 8707754992490189996044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 127553684439078) (lf 3547567) (lf 3547567))) (node (node (lf 1319069) (lf 1135007172595253302) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 127554154201126) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 115458250686478) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 1062964971787092004) (lf 3522881) (lf 3522881))) (node (node (lf 130304812884133) (lf 7600743184681767469072) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 137448081276936) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 1044925283436396580) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211639) (lf 1098993770953605188) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112710479126669) (lf 900809546141335580) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 8855337962174994251806) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907527) (lf 108861046964236) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056315) (lf 15570108458) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007061) (lf 1080958479508570156) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292319) (lf 738678859104550926) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 9933275150) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 1062957274534608964) (lf 3375385) (lf 3375385))) (node (node (lf 56628003282983) (lf 954873083104755784) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 1108013062487457896) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 945864782928986126) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162443) (lf 1062957271447273510) (lf 3162443) (lf 3162443))) (node (node (lf 12752126127) (lf 7600842263873569800208) (lf 12752126127) (lf 12752126127)) (node (lf 5302214671) (lf 8560027915313891016712) (lf 5302214671) (lf 5302214671)) (node (lf 132507057660081) (lf 135249863295018) (lf 132507057660081) (lf 132507057660081)) (node (lf 3416479) (lf 1126015368852095046) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 13355835527) (lf 918823943845543952) (lf 1099005866521034856) (lf 13355835527)) (node (lf 11879686289) (lf 9297942723055982067736) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 945864782526332936) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 135254024290422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113811198713999) (lf 981874339568369694) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 9298059828740921819182) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 7453223273088327909388) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 134153975529546) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1279072875734892573) (lf 1135002774548742190) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 855787295642878112) (lf 1318954) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14966972575) (lf 14094024718) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 1099008061786194028) (lf 3227941) (lf 3227941))) (node (node (lf 128104447385737) (lf 1080977173353726030) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 8707502788712033533960) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 11007066148) (lf 7315742795) (lf 7315742795)) (node (lf 3473761) (lf 1044943972181000234) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187435657) (lf 774708756306296856) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 7379454319987958022172) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9076842994153359736840) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130791) (lf 15570518120) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724190736521) (lf 918841537642201128) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 9298239987019668127816) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 909804095509184524) (lf 14564270233) (lf 14564270233)) (node (lf 16510599358) (lf 882795697253416996) (lf 16510599358) (lf 16510599358))) (node (node (lf 105014032031887) (lf 837769597188259894) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 107762945310788) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 738668406764765198) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 115459727114276) (lf 3457325) (lf 3457325))) (node (node (lf 59926672416811) (lf 1080983770423492698) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 10335879176) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 108861987127366) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211631) (lf 1108013059601661994) (lf 3211631) (lf 3211631)))) (node (node (node (lf 24740957921293) (lf 963859940656201752) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675319459988) (lf 7822338307344378200092) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 117112149942421) (lf 84672328597516) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 13288128550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117110136316053) (lf 837764099630121004) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 1044909887320236040) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 8707773006888699510796) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178765) (lf 137449289236518) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 927843788759089210) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 127554154201130) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843815) (lf 882783596853936142) (lf 843815) (lf 843815)) (node (lf 3227973) (lf 9076843009546522525732) (lf 3227973) (lf 3227973))) (node (node (lf 1062952877965025444) (lf 7379400270195359711248) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886822541) (lf 891797397742075912) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 107762072191014) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3408249) (lf 9224416979728653418564) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918820095555379338) (lf 954870333855924252) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825639449) (lf 8043564134837543878696) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 129751768203276) (lf 119311441748167) (lf 119311441748167)) (node (lf 114248065300118170422165562) (lf 16778215466) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 972878685320454292) (lf 819750800632234030) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564831) (lf 909815644944941070) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 882786900355088398) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 115462009733190) (lf 3490073) (lf 3490073))) (node (node (lf 1324114369164148775) (lf 1080973872671359048) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128107668906183) (lf 6051162634893771505672) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 8560199055398266290190) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342667) (lf 1098987168514752550) (lf 3342667) (lf 3342667))) (node (node (lf 1450033) (lf 7822320286348798918672) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 891787497707978760) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506990543024) (lf 1098986071150985284) (lf 132506990543024) (lf 132506990543024)) (node (lf 3539325) (lf 9076897071433748742214) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 40133852274697) (lf 954852740864573456) (lf 1108015264799047788) (lf 40133852274697)) (node (lf 16174686353) (lf 8855337958876459368472) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9224263824355973709832) (lf 5436416017) (lf 5436416017)) (node (lf 138555110105300) (lf 1126027460124557416) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 113811198828687) (lf 774711505823563816) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001528610971) (lf 9298113871936450363438) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 9224110704167666089996) (lf 5973385241) (lf 5973385241)) (node (lf 139105000128748) (lf 15839412332) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 103914386186381) (lf 900818892459933748) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 13288611910) (lf 1728707) (lf 1728707)) (node (lf 778321) (lf 135249460641806) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 1126034057596977268) (lf 3211559) (lf 3211559))) (node (node (lf 1044936280432255140) (lf 963886879429279828) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1486246157188972619) (lf 84672328564744) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 876587) (lf 13288767558) (lf 876587) (lf 876587)) (node (lf 3195235) (lf 115462277513258) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900803498022609030) (lf 810737553325326360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11363716799950966136868) (lf 7600842270470639566876) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119860996235458) (lf 666610819571761164) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905775308983) (lf 11006165028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697059465) (lf 954870334661230632) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 8855401042256591503444) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 1098955282677317644) (lf 67626206978123) (lf 67626206978123)) (node (lf 3187075) (lf 1062939682348564516) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609754) (lf 927841589735833654) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1468229559387750471) (lf 134151224377460) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1892515) (lf 945846091231035406) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8560172045895129923620) (lf 3424565) (lf 3424565))) (node (node (lf 59927477723179) (lf 1135039058432458864) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 107761266884616) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408012) (lf 134150754566260) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342703) (lf 1108019656671526954) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1207006483456327693) (lf 1134996726496591896) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7986405415) (lf 8855392004271011168284) (lf 7986405415) (lf 7986405415)) (node (lf 134704738771093) (lf 882786900220870668) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238713) (lf 15838576678) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 116560313385109) (lf 918841537910636588) (lf 116560313385109) (lf 116560313385109)) (node (lf 4228309039) (lf 725157614727577612) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967331868826) (lf 1098993767195508748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 127553684439082) (lf 3211535) (lf 3211535))) (node (node (lf 160532187676709) (lf 1080966176089964602) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259986953) (lf 137449758998570) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1044913185855193102) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 107756703268902) (lf 3162439) (lf 3162439))) (node (node (lf 1433647) (lf 9297861653864642740240) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1107970179856252936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648379043383132206) (lf 134150351650854) (lf 1648379043383132206) (lf 1648379043383132206)) (node (lf 3506553) (lf 8560199086184591867974) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 8855337967672552390696) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 84671790891020) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067163867) (lf 127556503011396) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407194837147) (lf 918829992434565166) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056817) (lf 10805788820) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 1044916486940721166) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 1107994370320023622) (lf 3440925) (lf 3440925))) (node (node (lf 22542605918217) (lf 927853684363739212) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 8559919828922833928200) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 1044950571801182222) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424597) (lf 1062977062656868390) (lf 3424597) (lf 3424597))) (node (node (lf 7583703087) (lf 8855391997673941401616) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 1125974681820905480) (lf 122609439662223) (lf 122609439662223)) (node (lf 8255348851) (lf 1044943975134068806) (lf 8255348851) (lf 8255348851)) (node (lf 734172510832263184) (lf 1098993771356258378) (lf 734172510832263184) (lf 734172510832263184)))))) (node (node (node (node (node (lf 1335431) (lf 783715955024183312) (lf 9224416983027188301898) (lf 1335431)) (node (lf 7583703081) (lf 6420178589958019465240) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 1098953083654062088) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007157) (lf 115462278119498) (lf 2007157) (lf 2007157))) (node (node (lf 1216014783430656015) (lf 819744752982736926) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622761) (lf 8855256905078282829868) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 1044919785341386764) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 138004481663163) (lf 129755660517446) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 981871590655615114) (lf 963865988708352046) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564833) (lf 135249863385206) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 10335928334) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 134154512711796) (lf 3408159) (lf 3408159))) (node (node (lf 89462576903014139050622984) (lf 1080976071694614604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906121) (lf 639585916427550728) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465768) (lf 8707908115977032499214) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391835) (lf 1044942872669356074) (lf 3391835) (lf 3391835)))) (node (node (node (lf 84122371432583) (lf 1080971122617221136) (lf 9076861061328427384936) (lf 84122371432583)) (node (lf 483381) (lf 8855392002071987912728) (lf 483381) (lf 483381)) (node (lf 14027448465) (lf 1044950571398529032) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 11007115300) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581174406) (lf 819747502097350696) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 137451705688218) (lf 8855355999663247949896) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 1044912086343532556) (lf 14564384969) (lf 14564384969)) (node (lf 16846348479) (lf 135255500439656) (lf 16846348479) (lf 16846348479))) (node (node (lf 846764701413179532) (lf 954862087988478004) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 178126521434181) (lf 15570575464) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 882790198889971726) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 115459727081508) (lf 3457321) (lf 3457321))) (node (node (lf 32438747504683) (lf 1135023665269669972) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 891794099207192584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 16375775348) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 127557442535466) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10403029131) (lf 878304192119652376) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460773) (lf 9150422815860589019164) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531274456747122756) (lf 639588115719241740) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 66528440393833) (lf 14094204964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6493974569610265067656) (lf 1116985077504344104) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058221) (lf 9127075848) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 9002893890470824935436) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 107762474844198) (lf 3449251) (lf 3449251))) (node (node (lf 270361) (lf 1080963977066709046) (lf 270361) (lf 270361)) (node (lf 127007083520135) (lf 90170758348836) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 882783596853903374) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 9224263839749136498724) (lf 3440961) (lf 3440961))) (node (node (lf 130304007577765) (lf 6420151563962208682000) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 129751499767816) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 882795696850763812) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539313) (lf 9076707919149887209540) (lf 3539313) (lf 3539313)))) (node (node (node (lf 95118293049483) (lf 810737553593761820) (lf 95118293049483) (lf 95118293049483)) (node (lf 16510337207) (lf 7379481342685233922078) (lf 16510337207) (lf 16510337207)) (node (lf 1098995421161226388) (lf 9395552268) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521802424) (lf 13288128554) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028833030774792) (lf 963877534184423468) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 891801246301208588) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 9003074034455920082956) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 891820488694218820) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140834) (lf 918844288233209928) (lf 98967322140834) (lf 98967322140834)) (node (lf 99135754527527676485877768) (lf 1044943976006484038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500754985) (lf 7453367389375915655182) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457353) (lf 891820483057057830) (lf 3457353) (lf 3457353))) (node (node (lf 3154468879) (lf 7527046280379342618640) (lf 3154468879) (lf 3154468879)) (node (lf 5302214727) (lf 7305649318299359805448) (lf 5302214727) (lf 5302214727)) (node (lf 111225898279994892218925104) (lf 127553281785898) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277179) (lf 1062964974068793414) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 106663500660870) (lf 837759150552727568) (lf 9076897073632771997770) (lf 106663500660870)) (node (lf 11879702673) (lf 7822176175558769311768) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 945863683014688776) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 127557442895976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113809185431687) (lf 927831144039825438) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622825) (lf 7600959373956556062766) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 738667307253137420) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 14094516298) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1080959579020197934) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 1318950) (lf 1515697) (lf 1515697)) (node (lf 1827031) (lf 107761669537806) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 1099005862762938472) (lf 3522847) (lf 3522847))) (node (node (lf 128104984289445) (lf 963883580894396494) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262138234951729288) (lf 7453124191697502322696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 9224470993237368012814) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 1126007667169984554) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110511187370119) (lf 734173610880778264) (lf 110511187370119) (lf 110511187370119)) (node (lf 942135) (lf 6862900449926877265948) (lf 942135) (lf 942135)) (node (lf 16174948553) (lf 1126015364691345416) (lf 16174948553) (lf 16174948553)) (node (lf 13798705064518622167094) (lf 13288816710) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 82209907429036952849072140) (lf 900812295390167080) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 9298086864632337252424) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 1125976880844161036) (lf 16711885013) (lf 16711885013)) (node (lf 16779231422) (lf 137455463252086) (lf 16779231422) (lf 16779231422))) (node (node (lf 1288081174635479071) (lf 1080962877555081268) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 112163609419970) (lf 16778535034) (lf 112163609419970) (lf 112163609419970)) (node (lf 1712289) (lf 1044919785475604494) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 1125990074983694372) (lf 3244331) (lf 3244331))) (node (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1098959682066612232) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 10335977510) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342697) (lf 137453047332906) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624369291) (lf 927831143637172248) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925860) (lf 7896107269240841109532) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771155) (lf 8707502790911056789516) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554793) (lf 137449960325156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252833928) (lf 810742501865848876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 88519813152776) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356763) (lf 9002902897670079692812) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178761) (lf 129752707727398) (lf 3178761) (lf 3178761))) (node (node (lf 1319065) (lf 900822190994817082) (lf 1319065) (lf 1319065)) (node (lf 7896134315035445444742) (lf 108862456250410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 1044913185855160334) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 1098993768806121508) (lf 3547567) (lf 3547567))) (node (node (lf 130303739076749) (lf 7822104113566684741648) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 84671522455560) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 1062939681945911332) (lf 139104127393965) (lf 139104127393965)) (node (lf 3252619) (lf 1108000970208362564) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552868493) (lf 918823944650850332) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 7379481348182792060968) (lf 3825655833) (lf 3825655833)) (node (lf 1540282755513507910) (lf 111060070252556) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 68727731871803) (lf 15838576682) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119309428007049) (lf 1116987276527599660) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564855) (lf 88520215805966) (lf 1564855) (lf 1564855)) (node (lf 6241820701) (lf 84672328613902) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 1098986071553638468) (lf 3408153) (lf 3408153))) (node (node (lf 56628540203047) (lf 954873085252239432) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 5239505895649074839560) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 8560181040999756775438) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 909835981346619430) (lf 3195211) (lf 3195211))) (node (node (lf 11812593806) (lf 8855220860888101011472) (lf 11812593806) (lf 11812593806)) (node (lf 5302181903) (lf 9076536749378697986056) (lf 5302181903) (lf 5302181903)) (node (lf 132506789224625) (lf 137448886583338) (lf 132506789224625) (lf 132506789224625)) (node (lf 3441021) (lf 8707908146763358076998) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 108861181722759) (lf 918841536031588368) (lf 1108013065775792232) (lf 108861181722759)) (node (lf 16174686381) (lf 7600959361861928157208) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 8560181037701221892104) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 137453047545978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 96217938911367) (lf 1080953531370700830) (lf 96217938911367) (lf 96217938911367)) (node (lf 8254873643) (lf 8855364992568851546158) (lf 8254873643) (lf 8254873643)) (node (lf 5973401625) (lf 945846091096817676) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245805) (lf 135253487173706) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958028) (lf 1135014320159031342) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1614019) (lf 13154656324) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 127552879132686) (lf 1826975) (lf 1826975)) (node (lf 3309861) (lf 1108015261040951404) (lf 3309861) (lf 3309861))) (node (node (lf 128104984289417) (lf 1117005968225271886) (lf 128104984289417) (lf 128104984289417)) (node (lf 50033081294923) (lf 9002650693891923230728) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 1212454) (lf 7315742763) (lf 7315742763)) (node (lf 3514795) (lf 1062958370958917674) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 878296495538143256) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639461) (lf 6862963500321660567580) (lf 3825639461) (lf 3825639461)) (node (lf 120410953392339) (lf 9224416946743304585224) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 15838953580) (lf 16712130775) (lf 16712130775))) (node (node (lf 97316511015053) (lf 927833893154439208) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107765) (lf 9298113888429124780108) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 115458116501516) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 891802896508174372) (lf 1056893) (lf 1056893))) (node (node (lf 122606218076303) (lf 900819991971561526) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 108861986488353) (lf 47834058006599) (lf 47834058006599)) (node (lf 194621209395302) (lf 738668407033200654) (lf 194621209395302) (lf 194621209395302)) (node (lf 3277107) (lf 1044925280483098660) (lf 3277107) (lf 3277107))) (node (node (lf 33538124898341) (lf 1117012565295038554) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 14094123156) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244399) (lf 1126027458379579434) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42333143965709) (lf 981874339165716504) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 9298077833243826683932) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 738671712144752652) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775456441) (lf 13556596774) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117110136348821) (lf 900814494413422636) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341815) (lf 1044923633363648520) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 9002920912068589207564) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 107762474844202) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 954865386523361338) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 129753177489450) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 891790796242894862) (lf 7986798663) (lf 7986798663)) (node (lf 3260741) (lf 9224416962136467374116) (lf 3260741) (lf 3260741))) (node (node (lf 1062946280693858444) (lf 7526974222785304559632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697860) (lf 115459056795656) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135037413930401964) (lf 108861583835174) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3424633) (lf 9003074065242245660740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 918828891648401546) (lf 963859940924637212) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639541) (lf 7600959370658021179432) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 134149814779916) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 108864805060676) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320454280) (lf 837765199141748782) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 466993) (lf 115459526606862) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 891794099609845774) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 1044943975536721990) (lf 3522841) (lf 3522841))) (node (node (lf 1324114369164197927) (lf 1080973874818842696) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 119310502125705) (lf 630578717172793352) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404841) (lf 8707773007988211138574) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 1107994367903711270) (lf 3457357) (lf 3457357))) (node (node (lf 3288719405) (lf 7896107262643771342864) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 909801896485896200) (lf 122609439695047) (lf 122609439695047)) (node (lf 132506722107568) (lf 1126007668915257412) (lf 132506722107568) (lf 132506722107568)) (node (lf 3383707) (lf 9224471024023693590598) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 40134926016521) (lf 954870333050617872) (lf 1126029663308562540) (lf 40134926016521)) (node (lf 8855234388183685070992) (lf 9298059816646293913624) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 945866981549621256) (lf 7583965201) (lf 7583965201)) (node (lf 138555110105268) (lf 1099008061383540844) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 6420178585566483398790) (lf 783718705078321192) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 104466222637210) (lf 9298122879135705120814) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 76968632827916) (lf 8120901705) (lf 8120901705)) (node (lf 139105000128700) (lf 16376283252) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 103914386137229) (lf 900827139937992756) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 13557309514) (lf 1613893) (lf 1613893)) (node (lf 1056863) (lf 137448483930126) (lf 1056863) (lf 1056863)) (node (lf 3227943) (lf 1126035157108605046) (lf 3227943) (lf 3227943))) (node (node (lf 1044931881915941000) (lf 981901277938794580) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 120410416455883) (lf 738671711876317192) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 13557203018) (lf 8255266891) (lf 8255266891)) (node (lf 3228003) (lf 1044946171204288554) (lf 3228003) (lf 3228003)))) (node (node (node (lf 900812294115631238) (lf 878300893584719896) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716973625493) (lf 7822203199355556839452) (lf 101716973625493) (lf 101716973625493)) (node (lf 119861130453186) (lf 78074720927756) (lf 119861130453186) (lf 119861130453186)) (node (lf 16577781975) (lf 11006197796) (lf 16577781975) (lf 16577781975))) (node (node (lf 114910844559503) (lf 963862690173468712) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107381) (lf 9298239993616737894484) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 1125976880844193804) (lf 67626341195851) (lf 67626341195851)) (node (lf 3219847) (lf 1098968479367594020) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627843104910) (lf 927848737836482614) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1468229559387799623) (lf 135250736005238) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1925315) (lf 8560027918612425900046) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 8707745998485074772004) (lf 3506491) (lf 3506491))) (node (node (lf 59926403964941) (lf 1135039060579942512) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 108860778528776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749316948012) (lf 135250266194038) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3441009) (lf 1126034055449444394) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1207006484530069517) (lf 756694358065217564) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12752191671) (lf 9298113862040845713436) (lf 12752191671) (lf 12752191671)) (node (lf 134704470204565) (lf 115458654175244) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641107641) (lf 16375513126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116560313417877) (lf 927836092177694764) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228309023) (lf 81373256753164) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331803290) (lf 1108000966450266124) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 129752707727402) (lf 3244303) (lf 3244303))) (node (node (lf 1315079681447624741) (lf 1080971125435793466) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729796874309) (lf 891820483057057825) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1062927584633110542) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 108856349114406) (lf 3211591) (lf 3211591))) (node (node (lf 26941189349415) (lf 6198817656675055681552) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027648652) (lf 1125984578365767688) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503521123394619293742) (lf 107762072191018) (lf 13503521123394619293742) (lf 13503521123394619293742)) (node (lf 3539321) (lf 8707773038774536716358) (lf 3539321) (lf 3539321)))) (node (node (node (lf 25840603766799) (lf 756694358199435294) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 9150485872852442087464) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 84671790923788) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 135253084520516) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120407060603019) (lf 927837191689322542) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 10805739558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 1062930885450235918) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 1126008768829538374) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241189) (lf 954875282128011340) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 8707493781512778776584) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1062964970310696974) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539285) (lf 1108019656671526950) (lf 3539285) (lf 3539285))) (node (node (lf 3288703017) (lf 9298113855443775946768) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728646) (lf 882780298319052808) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 958579) (lf 1062958373643583558) (lf 958579) (lf 958579)) (node (lf 734173610343907344) (lf 1108000970611015754) (lf 734173610343907344) (lf 734173610343907344)))))) (node (node (node (node (node (lf 1597575) (lf 878297594512916496) (lf 9003074068540780544074) (lf 1597575)) (node (lf 7583703057) (lf 7600770210677578252312) (lf 7583703057) (lf 7583703057)) (node (lf 999912930287337614) (lf 1125974681820938248) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867093) (lf 1062960572666839114) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1216014783430770703) (lf 837759151492251678) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 7527172396562072010796) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 1062934183850901516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135045110511911098) (lf 134153707094086) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 981886983952629915) (lf 963877534318641198) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548473) (lf 1319066) (lf 1548473) (lf 1548473)) (node (lf 1827035) (lf 90169483231246) (lf 1827035) (lf 1827035)) (node (lf 3440927) (lf 135254024339574) (lf 3440927) (lf 3440927))) (node (node (lf 89464347826477860678582280) (lf 1117004868713644108) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 639585916695986184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 9003056021156922195982) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490139) (lf 1062957271447273514) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92918464454791) (lf 1116982327450206224) (lf 9224480049914646020200) (lf 92918464454791)) (node (lf 942133) (lf 9298113859841822457880) (lf 942133) (lf 942133)) (node (lf 14027432137) (lf 1062964969908043784) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 1261606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7600842271574514024582) (lf 878301994170105896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1548349) (lf 9298077857433082495048) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 1062926485121449996) (lf 16711885015) (lf 16711885015)) (node (lf 16846151871) (lf 135255768875116) (lf 16846151871) (lf 16846151871))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 15839010924) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 891797398144729102) (lf 1826977) (lf 1826977)) (node (lf 3522857) (lf 1044925280483065892) (lf 3522857) (lf 3522857))) (node (node (lf 1342130966160048171) (lf 981902377450422358) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8634004080183119200394) (lf 909808497716707336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 16509993078) (lf 16846250187) (lf 16846250187)) (node (lf 3211625) (lf 129756465823786) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624254603) (lf 900809545872900120) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 9297996768450533867548) (lf 134702859460757) (lf 134702859460757)) (node (lf 1531287651155116117) (lf 7305550241306580729868) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 113643749955258445950812216) (lf 127554355527716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674566190327676371080) (lf 1134999476013858856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058205) (lf 10805641224) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066907) (lf 9076680866765797359628) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 108861986488358) (lf 3482023) (lf 3482023))) (node (node (lf 270353) (lf 1080971125167358006) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 10804871206) (lf 127008023109831) (lf 127008023109831)) (node (lf 860263) (lf 891790796242862094) (lf 860263) (lf 860263)) (node (lf 3473729) (lf 8707773020082839044132) (lf 3473729) (lf 3473729))) (node (node (lf 130304007577741) (lf 7379382255796850196496) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 134149546344456) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 891802896105521188) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277173) (lf 9224281871739832057924) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552835723) (lf 819744752848519196) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 7600959365160463040542) (lf 1515577) (lf 1515577)) (node (lf 1098997070629994644) (lf 9395585036) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1121531562716496056) (lf 13556596778) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101715094446217) (lf 981879287706239020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564859) (lf 10805690382) (lf 1564859) (lf 1564859)) (node (lf 6241869853) (lf 9076861010750892507148) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 115461875515460) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576290) (lf 927851485340483656) (lf 98967590576290) (lf 98967590576290)) (node (lf 114912455614661) (lf 135254024134774) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 8707745986390446866446) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490121) (lf 115461874810918) (lf 3490121) (lf 3490121))) (node (node (lf 3154436111) (lf 7600833256674315042832) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 7453223270889304653832) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856721) (lf 129752305074218) (lf 132507057856721) (lf 132507057856721)) (node (lf 3375485) (lf 1098993771087822918) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 9597689991) (lf 900809545336029200) (lf 9224471026222716846154) (lf 9597689991)) (node (lf 16174686383) (lf 8855211858086892765208) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 8560172030501967134728) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272185396) (lf 129756466151532) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 96217938927759) (lf 954852741804097566) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 7822320302841473335342) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 7231862344203410636812) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 127556905664586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1279055281669775372) (lf 1080971124630487086) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1515681) (lf 1056806) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 108861181181966) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 1108013062017695848) (lf 3178789) (lf 3178789))) (node (node (lf 101716168319113) (lf 981897979403911246) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 945833996200296456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 893035) (lf 9224480000436622770190) (lf 893035) (lf 893035)) (node (lf 3408225) (lf 909835981346619434) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110512261111943) (lf 756694357796782104) (lf 110512261111943) (lf 110512261111943)) (node (lf 942139) (lf 7526983236581629083676) (lf 942139) (lf 942139)) (node (lf 14027399313) (lf 8707908112678497615880) (lf 14027399313) (lf 14027399313)) (node (lf 113038991888536552793096246) (lf 13557252170) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 82209907429036952849072136) (lf 900827139132686376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107771) (lf 8855392028460266979400) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 882782497342308364) (lf 14564368537) (lf 14564368537)) (node (lf 137455464071358) (lf 90170288554020) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 10551960982613844549646) (lf 1116991674574110772) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 116561655931074) (lf 10805788710) (lf 116561655931074) (lf 116561655931074)) (node (lf 122060287901856) (lf 1062934183985119246) (lf 122060287901856) (lf 122060287901856)) (node (lf 3309867) (lf 891802890870800420) (lf 3309867) (lf 3309867))) (node (node (lf 26941055131685) (lf 1135024764781297750) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1107966881321369608) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 10335977514) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178861) (lf 1062977062656868394) (lf 3178861) (lf 3178861)))) (node (node (node (lf 909811796654784651) (lf 954852741401444376) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1098981675520925844) (lf 8855337961075482624028) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311307530389) (lf 9002650696090946486284) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775554777) (lf 344102) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 99516339658901) (lf 819749701120606252) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091037) (lf 88519813185544) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855819) (lf 9224263826554996965388) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 134150754304038) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 900827140340645946) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 108860308766762) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974951) (lf 1062927584633077774) (lf 974951) (lf 974951)) (node (lf 3178821) (lf 1126015366570393636) (lf 3178821) (lf 3178821))) (node (node (lf 130304812884109) (lf 7895891089861657165840) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 84671522488328) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399416012) (lf 1098968478964940836) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3277175) (lf 1126015368717877316) (lf 3277175) (lf 3277175)))) (node (node (node (lf 112711552966797) (lf 927831143905607708) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 7527055300772736909352) (lf 8120639543) (lf 8120639543)) (node (lf 1540295950055702615) (lf 14094008332) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 67627683373115) (lf 16375513130) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 828750302635262088) (lf 1135001675037114412) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819226783) (lf 88520215838734) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 81373390225422) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 1107993270808395844) (lf 3424537) (lf 3424537))) (node (node (lf 10847144912193109426215) (lf 963880282359513160) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 128107132035271) (lf 666609719791681544) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960348811304) (lf 8707754993589701623822) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244363) (lf 115462009045030) (lf 3244363) (lf 3244363))) (node (node (lf 104465417232526) (lf 9297942718657935556624) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858300615) (lf 9224110701968642834440) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506990739664) (lf 891820488291565636) (lf 132506990739664) (lf 132506990739664)) (node (lf 3473789) (lf 9003056051943247773766) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1122313) (lf 927831143100301328) (lf 1126027464285306984) (lf 1122313)) (node (lf 11879653521) (lf 7822320290746845429784) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 8707754990291166740488) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 1099005862360285288) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124955783) (lf 1116982328389730334) (lf 113810124955783) (lf 113810124955783)) (node (lf 11585104751533025091626) (lf 9150512897748741242926) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973385289) (lf 8560027917512914272268) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245757) (lf 137452510462026) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 819754099167117364) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 13288128545) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 129751902421006) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 1126029659550466156) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160329) (lf 1135020366734786638) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486246156383649867) (lf 9224011622776840503304) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1007723) (lf 1212458) (lf 1007723) (lf 1007723)) (node (lf 3539297) (lf 1098987168514752554) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261243017) (lf 783715955561054232) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094074917) (lf 8855211860285916020764) (lf 4094074917) (lf 4094074917)) (node (lf 981902380739748034) (lf 9003074032256896827400) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16712130743) (lf 16510042230) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697059469) (lf 927848736896958504) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094009373) (lf 8855392031758801862734) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 1044912086343565324) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 115459728031780) (lf 1056889) (lf 1056889))) (node (node (lf 122608365592731) (lf 900827140072210486) (lf 122608365592731) (lf 122608365592731)) (node (lf 12027736550504854519879) (lf 108861986971718) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925351) (lf 7305649321597894688782) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 7305793448880598712356) (lf 3326259) (lf 3326259))) (node (node (lf 24741897609229) (lf 1135026963804553306) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458688525) (lf 9127116808) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722466349) (lf 127553684799592) (lf 62129722466349) (lf 62129722466349)) (node (lf 3285391) (lf 1099008059235991594) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 1080953530968047640) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655847) (lf 7822347314543632957468) (lf 3825655847) (lf 3825655847)) (node (lf 134704738771141) (lf 81373256007692) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775325369) (lf 1720358) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966516727957) (lf 900827139401121836) (lf 98966516727957) (lf 98966516727957)) (node (lf 4228341807) (lf 1098966828892192776) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331868874) (lf 1044950571666964492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 108861986488362) (lf 3293453) (lf 3293453))) (node (node (lf 160531650773029) (lf 963872585778118714) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259987013) (lf 134151224066090) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 909805195020812302) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 9224434976534976888868) (lf 3293509) (lf 3293509))) (node (node (lf 1062952877965025420) (lf 7600761199080276983824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 936861435992506508) (lf 1044919785072951304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1135039063399170220) (lf 14094073894) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3449251) (lf 9224471022924181962820) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918828892453707914) (lf 1080953531236483100) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825541145) (lf 7896107275837910876200) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 135249326424076) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 111063828348996) (lf 16980599003) (lf 16980599003))) (node (node (lf 7969822190145161560200) (lf 900815593925050414) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056825) (lf 1044923633766301710) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 909808498119360526) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 1062958374046236742) (lf 3375389) (lf 3375389))) (node (node (lf 1384489) (lf 1117002669690388552) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 630578717441228808) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 9002920913168100835342) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490125) (lf 127557442535462) (lf 3490125) (lf 3490125))) (node (node (lf 3288719401) (lf 8855337954478412857360) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 115457848033288) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085497268139327664) (lf 909835986312708166) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 734170311808974864) (lf 1044950575827714122) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 40134926082057) (lf 963859940119330832) (lf 1108019662845558900) (lf 40134926082057)) (node (lf 3959873589) (lf 7822347312344609701912) (lf 3959873589) (lf 3959873589)) (node (lf 14027448525) (lf 8560199052099731406856) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 1126029659147812972) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7600770206283894702214) (lf 878297596123529256) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 137451705696443) (lf 9298239972726016966702) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 882782497342275596) (lf 5973286937) (lf 5973286937)) (node (lf 139105000063164) (lf 16510500982) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 720662262378037388) (lf 918833290969448500) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 1720353) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 738675010813853710) (lf 778273) (lf 778273)) (node (lf 3309863) (lf 90162772361252) (lf 3309863) (lf 3309863))) (node (node (lf 1044936279962452104) (lf 1080980469741125716) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 129207314784459) (lf 81372987572232) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 1720468) (lf 8255266859) (lf 8255266859)) (node (lf 3260771) (lf 1062960569982205994) (lf 3260771) (lf 3260771)))) (node (node (node (lf 900812294652502150) (lf 819744752580083736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702591025317) (lf 9297942725255005323292) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 693632417335984140) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 107763145932836) (lf 16577650871) (lf 16577650871))) (node (node (lf 97316510998665) (lf 981877088682983464) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107373) (lf 9298239994716249522262) (lf 12685107373) (lf 12685107373)) (node (lf 1558312547588472923) (lf 7305793435686459179020) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3252619) (lf 1107975678622351396) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609742) (lf 954863187500105782) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 127007486189767) (lf 137449759260794) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 8707601871202370748430) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 945864784405381156) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 1135043456478969976) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 111059801817096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845393964) (lf 137449289449594) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457393) (lf 1126035154961088554) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1207006484530167821) (lf 878294296783290396) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135252682408119) (lf 8855401011470265925660) (lf 135252682408119) (lf 135252682408119)) (node (lf 1098997070630109380) (lf 1062930885316018188) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136904835801273) (lf 16509747238) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1253401) (lf 954857689941966892) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 10805673996) (lf 4228243487) (lf 4228243487)) (node (lf 1126020317460381850) (lf 1126015364959780876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375377) (lf 134150754304042) (lf 3375377) (lf 3375377))) (node (node (lf 99517413531813) (lf 1116994973108994106) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745221) (lf 891820487016497220) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1098956382188945422) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 14093205542) (lf 3227975) (lf 3227975))) (node (node (lf 34637770743847) (lf 7379409277394614468624) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 738665108229881864) (lf 1695823) (lf 1695823)) (node (lf 1648375744579616814) (lf 108861583835178) (lf 1648375744579616814) (lf 1648375744579616814)) (node (lf 3187075) (lf 9002920943954426413126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43432789811215) (lf 774708756708950046) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 9298059825442386935848) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 882790198755753996) (lf 135804653068487) (lf 135804653068487)) (node (lf 16846250203) (lf 111063962566726) (lf 16846250203) (lf 16846250203))) (node (node (lf 120409073885339) (lf 927848737299611694) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9933168678) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1098959682469265422) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1126010967852793930) (lf 3490077) (lf 3490077))) (node (node (lf 31338833174537) (lf 954875284275494988) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 78074452492296) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 1098993767329726478) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359063) (lf 891820483057057834) (lf 3359063) (lf 3359063))) (node (node (lf 3288702993) (lf 9298239956233342550032) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 891787497708011528) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255365235) (lf 1098987170662613062) (lf 8255365235) (lf 8255365235)) (node (lf 756694357259911184) (lf 1126015369120530506) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 1335435) (lf 810737552788455440) (lf 9076861044835752968266) (lf 1335435)) (node (lf 11879702701) (lf 6420223625954293252120) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1098989369685868618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113809185431691) (lf 900809546275553310) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622837) (lf 8855401020266358947884) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 1098962980869931020) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2072701) (lf 135253218738246) (lf 2072701) (lf 2072701))) (node (node (lf 981886983818403978) (lf 981880387217866798) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548465) (lf 11007172644) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 9529769998) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 137453047595130) (lf 3473695) (lf 3473695))) (node (node (lf 89464347826477860678565896) (lf 1135019267223158860) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7969930299079227113608) (lf 7231763262812585050120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 9224434964440348983310) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3539291) (lf 1098986069003108394) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110510650499207) (lf 1134996725959720976) (lf 9076897092324469669996) (lf 110510650499207)) (node (lf 483383) (lf 8855401009271242670104) (lf 483383) (lf 483383)) (node (lf 16174948557) (lf 1098993766927073288) (lf 16174948557) (lf 16174948557)) (node (lf 65428660084791) (lf 1261610) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1187857) (lf 837761900606865448) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 7822347338732888768584) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1098955282677284876) (lf 14564384921) (lf 14564384921)) (node (lf 16577716415) (lf 135256305746036) (lf 16577716415) (lf 16577716415))) (node (node (lf 1288063580436160526) (lf 963869287243235380) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 117111747322053) (lf 16375881844) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777873) (lf 909811796654243854) (lf 1777873) (lf 1777873)) (node (lf 3162411) (lf 1062939679260983332) (lf 3162411) (lf 3162411))) (node (node (lf 1342130966965354539) (lf 1080981569252753494) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8634058123378647646346) (lf 115458654142472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454793089226) (lf 16778428538) (lf 137454793089226) (lf 137454793089226)) (node (lf 3228009) (lf 134154512400426) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10403045515) (lf 900827138058944536) (lf 10403045515) (lf 10403045515)) (node (lf 134702322458773) (lf 7600959364060951412764) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262711230532) (lf 945833996468731916) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445145505848) (lf 134151425392676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850316) (lf 783720904101576748) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 9127862280) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 945864782794768396) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 14094123046) (lf 3514795) (lf 3514795))) (node (node (lf 1319071) (lf 1116992774085738550) (lf 1319071) (lf 1319071)) (node (lf 118211393151111) (lf 127550328455201) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 909805195020779534) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 1044950573277577252) (lf 3506497) (lf 3506497))) (node (node (lf 103915460010125) (lf 7526956208386795044880) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 135249057988616) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 115459727982628) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342709) (lf 1044950575425060932) (lf 3342709) (lf 3342709)))) (node (node (node (lf 95118293082253) (lf 837759151358033948) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 7822320294045380313118) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (node (lf 1121530463204868280) (lf 1720362) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119307280490633) (lf 981891932693938220) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 88521021964302) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 9224434963340837355532) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 1044942876025094212) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 927851487487967304) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 1099005863232700520) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 7453376396575170412558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 1044942872669356070) (lf 3539273) (lf 3539273))) (node (node (lf 104465417232526) (lf 7379481334988652527632) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104534031) (lf 945846090828382216) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057856689) (lf 134150351650858) (lf 132507057856689) (lf 132507057856689)) (node (lf 3391869) (lf 1108000970342580294) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 1062977069502005352) (lf 13355786375)) (node (lf 11879686313) (lf 7600842268271616311320) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 9002893888271801679880) (lf 5436465169) (lf 5436465169)) (node (lf 13724936101522781667380) (lf 134154512662644) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 113810124972175) (lf 963859941058854942) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 8855337970971087274030) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401673) (lf 7305649320498383061004) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 129755928952906) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1279072873855819788) (lf 1116988376039227438) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1450145) (lf 344097) (lf 1450145) (lf 1450145)) (node (lf 1827023) (lf 111060204470286) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 1126027460527210600) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160357) (lf 1080977171206242382) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 8559928836122088685576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8255283307) (lf 1261716) (lf 8255283307) (lf 8255283307)) (node (lf 3440993) (lf 115462009045034) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378164162030911540) (lf 8855148809891132719132) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 16174948497) (lf 9003056017858387312648) (lf 16174948497) (lf 16174948497)) (node (lf 13798700558169410289718) (lf 1720474) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 82209907429036952849055752) (lf 918826693899681832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 9298113886230101524552) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 891789696731267084) (lf 16711885001) (lf 16711885001)) (node (lf 16779034814) (lf 90170288586788) (lf 16779034814) (lf 16779034814))) (node (node (lf 10551960982613844549646) (lf 1135006073083625524) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 116561924366530) (lf 10805788714) (lf 116561924366530) (lf 116561924366530)) (node (lf 942183) (lf 1107970180258906126) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 909817289648717860) (lf 3326251) (lf 3326251))) (node (node (lf 26941055131661) (lf 1080983768276009050) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132458688581) (lf 1125981279830884360) (lf 51132458688581) (lf 51132458688581)) (node (lf 59930564993069) (lf 107762475499588) (lf 59930564993069) (lf 59930564993069)) (node (lf 3244397) (lf 1099005860212703274) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 1098979476296204436) (lf 9298059818845317169180) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470319301) (lf 9933258764) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 13153894438) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525703317) (lf 878301994438541356) (lf 117108525703317) (lf 117108525703317)) (node (lf 9298010295745849426076) (lf 891801246032773128) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 120410684874907) (lf 945866981818056716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 135250265948198) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 918836589504331834) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 111061479538730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843847) (lf 1098956382188912654) (lf 843847) (lf 843847)) (node (lf 3195205) (lf 8707908128071660404772) (lf 3195205) (lf 3195205))) (node (node (lf 846773498580074636) (lf 9297843639466133225488) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323533) (lf 882790198487318536) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 1125990076729212964) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3375481) (lf 8707908145663846449220) (lf 3375481) (lf 3375481)))) (node (node (node (lf 774704907479523466) (lf 954852741669879836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639465) (lf 7600842277067709333544) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822150) (lf 127552744914956) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13946297033705831350330) (lf 16509747242) (lf 13946297033705831350330) (lf 13946297033705831350330))) (node (node (lf 972865490711117960) (lf 810743601377476654) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564847) (lf 891801246435426318) (lf 1564847) (lf 1564847)) (node (lf 6241755165) (lf 81373390258190) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 1126007669317910596) (lf 3473689) (lf 3473689))) (node (node (lf 1324114368627277863) (lf 981894680869027912) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 114912455614601) (lf 76974940848136) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757367775272) (lf 945866981952274446) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3293515) (lf 1044943972181000230) (lf 3293515) (lf 3293515))) (node (node (lf 12752117902) (lf 7600959357463881646096) (lf 12752117902) (lf 12752117902)) (node (lf 114912858300559) (lf 882780298319020040) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506990739632) (lf 115461875466308) (lf 132506990739632) (lf 132506990739632)) (node (lf 3506557) (lf 9003074066341757288518) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 22541666230281) (lf 927848735286345744) (lf 1099008065544290412) (lf 22541666230281)) (node (lf 16174686377) (lf 7896107267041817853976) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9002902895471056437256) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 1108013061615042664) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198697607) (lf 1134996726899245086) (lf 113811198697607) (lf 113811198697607)) (node (lf 138001394393243) (lf 9298086850338686091310) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 8707601870102859120652) (lf 8120901717) (lf 8120901717)) (node (lf 139105067180221) (lf 15570976872) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 837768497676632116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 13288874054) (lf 1663171) (lf 1663171)) (node (lf 778329) (lf 134149948997646) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 1108019659087462516) (lf 3162407) (lf 3162407))) (node (node (lf 828759099802157192) (lf 1135020368882270286) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486246157188956235) (lf 9933225992) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 876619) (lf 13154549828) (lf 876619) (lf 876619)) (node (lf 3162467) (lf 1126008766681628714) (lf 3162467) (lf 3162467)))) (node (node (node (lf 756688309946753158) (lf 878297595049787416) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7852171301) (lf 9297933718055750565916) (lf 7852171301) (lf 7852171301)) (node (lf 117661972979906) (lf 9224470989938833129480) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905775440087) (lf 16778477690) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 97316511015049) (lf 954855490918711336) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107757) (lf 9298239990318203011150) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1062926485121482764) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 1044925283839049764) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 918834390481076278) (lf 122608365592719) (lf 122608365592719)) (node (lf 1468229558850879559) (lf 129753177866348) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1892547) (lf 7453223274187839537166) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 945863684893736996) (lf 3391797) (lf 3391797))) (node (node (lf 59926403964965) (lf 1117024659922944112) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 9127149576) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 129752708055148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309935) (lf 1126029657402867754) (lf 3309935) (lf 3309935)))) (node (node (node (lf 42334217805837) (lf 1116982327987077144) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309031) (lf 8855364982673246896156) (lf 4228309031) (lf 4228309031)) (node (lf 119311307415701) (lf 81373256040460) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641238745) (lf 15570108454) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 116558702772373) (lf 918828892922937388) (lf 116558702772373) (lf 116558702772373)) (node (lf 4228341791) (lf 1107974028146950152) (lf 4228341791) (lf 4228341791)) (node (lf 999919527894007962) (lf 1062964970176479244) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 14094123050) (lf 3326221) (lf 3326221))) (node (node (lf 160532187643941) (lf 981886984287633466) (lf 160532187643941) (lf 160532187643941)) (node (lf 40136939708425) (lf 135250735710250) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 115458250719246) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 9224480012531250675748) (lf 3342661) (lf 3342661))) (node (node (lf 1062952877763625100) (lf 8855139796094808195088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062963875027697804) (lf 1062934183582466056) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7583948847) (lf 127553281785894) (lf 7583948847) (lf 7583948847)) (node (lf 3473785) (lf 945866985710370886) (lf 3473785) (lf 3473785)))) (node (node (node (lf 918828892453732493) (lf 1116982328255512604) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639529) (lf 8043681228427855724584) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 738675010679635980) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 14094467140) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008792731) (lf 900827139535339566) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 1319060) (lf 401441) (lf 401441)) (node (lf 6376087631) (lf 115458654191630) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 1098987171065266246) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174565) (lf 1135017068199903304) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 945832896688652296) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 9224281842053018107918) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391829) (lf 134154512400422) (lf 3391829) (lf 3391829))) (node (node (lf 3288719377) (lf 9298086833846011674640) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 1044909887320277000) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986913395) (lf 115462009684038) (lf 7986913395) (lf 7986913395)) (node (lf 878285499884830736) (lf 1062964974337228874) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 1188989886728896521) (lf 981874338628845584) (lf 1126034061355073652) (lf 1188989886728896521)) (node (lf 450613) (lf 8855364980474223640600) (lf 450613) (lf 450613)) (node (lf 14027448521) (lf 9002920909869565952008) (lf 14027448521) (lf 14027448521)) (node (lf 136355885252788) (lf 1126034057194324084) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 7600842263877932630150) (lf 810740302842593320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004373065261210) (lf 9298086854736732602422) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 891789696731234316) (lf 8120901657) (lf 8120901657)) (node (lf 139104597409980) (lf 16778936442) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 846764701413228692) (lf 918841538447507508) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1459212463857270853) (lf 1720481) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 84671925108750) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 882795691481808932) (lf 3326247) (lf 3326247))) (node (node (lf 1044936280432255112) (lf 1080980471888609364) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 120410282221707) (lf 81372987605000) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 15570468968) (lf 7181262891) (lf 7181262891)) (node (lf 3309923) (lf 1098989367538040874) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900812294652559497) (lf 878301993096364056) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702591025301) (lf 8855256896282189807644) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 6051171644292049518604) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117028512710705334) (lf 108862657576996) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 114908697043081) (lf 1080956280485314600) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107357) (lf 725156514947497992) (lf 12685107357) (lf 12685107357)) (node (lf 12765696389844770185290) (lf 945863683283124236) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3318163) (lf 1125990077131866148) (lf 3318163) (lf 3318163))) (node (node (lf 270367) (lf 963870386754863158) (lf 270367) (lf 270367)) (node (lf 127008023060679) (lf 90170758316068) (lf 127008023060679) (lf 127008023060679)) (node (lf 1597603) (lf 9002749776382260445198) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 8560181053094384680996) (lf 3375425) (lf 3375425))) (node (node (lf 90673421238059478307651596) (lf 5756068777307456864272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 14093975560) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 90169885900836) (lf 139104396091627) (lf 139104396091627)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95117487743115) (lf 774708756574732316) (lf 95117487743115) (lf 95117487743115)) (node (lf 16510288055) (lf 9298239962830412316700) (lf 16510288055) (lf 16510288055)) (node (lf 972894631594852500) (lf 1098959682335047692) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1121531563521933528) (lf 16778215462) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1261056277933719577) (lf 954870334929666092) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325111) (lf 88520081588236) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 8707908114877520871436) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 135250265948202) (lf 3408145) (lf 3408145))) (node (node (lf 810742502202319010) (lf 1135009371618508858) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 48933166948361) (lf 115461875572804) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255501365446) (lf 1107963581577904142) (lf 135255501365446) (lf 135255501365446)) (node (lf 3293511) (lf 129749620178982) (lf 3293511) (lf 3293511))) (node (node (lf 25841409253391) (lf 6420223621556246741008) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 738665108498317320) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 111060607123498) (lf 1974385) (lf 1974385)) (node (lf 3219847) (lf 9224281872839343685702) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43433863553039) (lf 783715955963707422) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9150566937645734903848) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 891797398010511372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 14094483526) (lf 16846250171) (lf 16846250171))) (node (node (lf 120409073901723) (lf 954858789453594670) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 107762945261636) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1107966881724022798) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 127557442945128) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241161) (lf 963882481382768716) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 693632417067548680) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 1108000966584483854) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424599) (lf 909834881834975274) (lf 3424599) (lf 3424599))) (node (node (lf 7583703085) (lf 6862891440528599253016) (lf 7583703085) (lf 7583703085)) (node (lf 936862535504150670) (lf 909801896485928968) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974963) (lf 1107994369917370438) (lf 974963) (lf 974963)) (node (lf 878294295977984016) (lf 8707908148962381332554) (lf 878294295977984016) (lf 878294295977984016)))))))
set_option maxRecDepth 524288 in
private def p37988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469e29b832aa163167c85851a583c606928d1c1e30351411e1aa8320954b0a4c0d34aa38a66411c19b4a85954a2a142d98aa2a343298c4f740e3828209d4071476781c60d8c379c7670de5467e00c81fd00a2448a8cec6b7040615a42f1519b8422031a8ccc5970bb60e543dbc76f0f6d465e28286b0a32b142c23f40e581ca0362079c02901e50e2e217821901910e261c485270715464e166869ca1af107486b5191884a14b28c7c42d018d463630b869a82470524091518b842207528c4c2b90d1d461e38086e8a30b144c17886b10d5e156485c51838a460f5a8c0c4a30a1245fe20f852ca2fb15e42bd803aa28704fc204808102591c2e09584bd22861c2a197c5cb065d45ee24980dea2f3051402984ef022545de0a082b500a2044a8bac6b309d2182c34851738632114c21c46e384f2127c28f86e301bd45c602283a2a2df129c078516d83d2027a8b5c3690b0144ae8958322a2d309dc0c35167878e011403847678e961d9a8b2c4eb2279458e3e086e58f261b928b0c205083602aa8afc5590a81457618a836b0655456e0a18279093e037c8a58648a28313c415c9140a2b31fbc37ec7930df91b26364870aa147428c2f141118282044224bc497028209e4088c0e30dee04423a6c74d0649455e15c84f10d1a443c32251558092002a8a9c14102211c8e3df8722a27b050c89e46ed8faa1bb28a8c74305f5448e0a19122a29f1bb43ea86e08de3127c363c1430fb21b1c37880dea29b09e432280e322971f648a4c7930de1451e0a7800aa28b0ae408951138c0e444a096c51f025a1c043c546e38dda1f543c746c58d8a1b8a8a1c6c90f0d450634887ef0d8e1bf408847018fe61c0289fc313065d1de63f586c38d861de4222513d81c61bdc08947c98fbe1f2202fc05f001544ee022800aa20b44141914163829e058a89cc0d30c3144de001824701aa00a40b15135a2620c82899c37f065544c688281568dcf1b24373512fa08e14ca39cc1410e7141ae299906b072944b6190912ba20a055237bc6f70fd21baa3dec6c50f7944a63eb87638f7e1d8a893c025001544860a191210f751c963648724a24b012c0055123815e1b84890c6c30dda038288fc065001544762ab911b867244661919117a0ae1d6288ac2050836178a889c2b30d21444615c84f10c921a44887c7d10fcf1fa43f3510da07a069a885c3250eae442638a8158a20f1cbc0b851058e261d563c48754a2071b243795101864243fe299874d21fb1f743cb50fb808e042287cc29d0211421e021800a93c70ecc0da80a913c51b2e3ee86ca8e3f1c7c8438338a1ef011c00550f58a1e14b2879c20f02ba065a519ca33055a0aa451b4a3394660adc52250f185f6191c3e9874286a30c541a850e1884a4382877d0b7022543b60218072a19f147c8678446a1d70c6424050e985be0c42873c2e704b5439618590e385fe079a501c07f00fa280a870c327070d437e254846094cb0c4c20f850314ca14b41cd84a9065d437621585f4a1b70c9c1ea50d787360ff2502ca0500f6283a3a0c74105f540ee299903b03492a2e2f085450bb5299620f90d70a59298e532807f00fa298a532ca6500f62a2a196c313065943660a78196a1af0d9c1fe50d5808601ba869c6c90f291f4e36187d2a16f147c37b87e90f19110e26f8442821b42dc086444389ea110a868c14900da0482221c48d0a3e110c867c78d0eef1fa43bb47758f261dd2866c39b09ad1cde3f48736a19712bc33250c98b42174a863c57f0ccd43162d085d0a187083c161815d039d1ce608982390df21f5439c50c182ba42fe161824aa17b0b0c107831081db052c07650bb884a0c9c1c750b98b42150285bc6fd05f61b1c3a34b45968a0c42859c0d52166036a850c313214142d614490b3895a42b2858c39520c7418c0d350af829612c407950ad829603ca38cc5330e3205ba855d0330ed542a604290a78e361b6e3e586da86930c541a450a58fd21bda851c2fb0f7a1efc3a250a188a210e23f0c7cb0fc1427e28f87810fe61e2a84ec31306d20d223bec7f30ef91eb639386b98fba1eb22dcc6b90f5a16e284dc24702c91d7e84283368e571e243af46bd8d7a1caa84cc1df0351425e0ab872fa0de1c5a360c6c10e5d425639783210d821d5a849c59f0732424683181a8a11f417c19b508d82e6422e360871ea1131c7c19d90878d821d8236cc7df0db142163af87890e39419683285328edb1f2c3b650838b1a14ca38ac6c10e29420618b83c7065d41fe0db907d82b241ee8378726a0f307840d250778a661c6638c87df0f3141d60bd8156a0e707940b9507186aa0cda837c7dd0e191b463ee86d0a0db1afc1cb506ba0721db2399c7b50e6541a6058800d20cf010404f50658f3e1dbc1cc50638e5a1dbe3c4876e8d7f1dbc29986bf0f3d40c62a881e10d7640c2830c0410022002a82fc75b0ed541761d8905b872e0c9482cc76920af1f743a65055808202c404f505382ea05ba35dc7290d761c640b750518a7a14ec827c041001a002a826c0410015412e1d88324a09314cc19d90478f321d6e3ef875a8e571cac0d350458a6640ec0d450438f961caa820c1a9206f155c81b503f8f3614ca816d02d207b14cc81dc72b20731f2c3cd503782e640d639490338fbe1c62818c1e1205f16640d4502d83c206a2815c1e102e5) (ReplayFast.packedGroup 6 0x98c17f825ea29b453419b528187624a02946c5330eaa4a02945c2c903a14a261d89287a07e14cc3b68755250b0e5c941c4b72501130e2619190a50310e421e8324a4ff113c196527d86da0dc493dd26f087611dc296470b89f21c2a93cc4d1087149de228843708720ca4238836524dd455e1a99156a3e31cb482187550ede40fc19083950a8647c293ac4670875498e2339262a4e70a2c3314f71a27e113c7b852718d0a10e4227869f05fa1ac4285843aa4df130c296523da3d248f2936c4a3086d487e1ee921ea4d70da419552698d0a1a7c17e86b0a4cf113c21b52658732498e25b843aa4c302cc037525f847e187a92ec353069946c629983e52361496e1f1906aa4b3160492bc4210be142de2f0856c86bf0d7c85b525582060524296525386fe0cb23a4c2a70e9149462f087990f621762927c6c1034949361b5832ca49709e43a4524986ca0d32923c55b06d20d32922c42307f5490e0bc8154a48344bc91d503b9a0e15340f1903aa47f1074195522f8ab648ba91ecca323f62dca91dc3e306750cd61f18334a4730e542eb85baa46f06dc6a592370bc245741d585baa46f352c8fd8b82a46b004468247098e120bea919d03503491cee384873aa463077c0b9522f86d20d3a916d12f06713dc690d8f70a4570ec48355229a1fe476a913c32d244b128429652238b0a16041459221894a198a90fd1410729487683d81a4a43708dc0ac5059a0b20e5290cd03f03be485e82181a4a42b05e438c521383be0692908c3590671483e1a6835323b5482e0d5920b241b05d40b0520b875616d419583530ad948261b08bd0a40b0a5c902520788520322902c2990621480e25980d8a4030b3409151ff8522069a3e8c7d10fce1a328fec0a900b547ee0db91f8a2af455c1a651f9830205528fbc17502a947d6118871102b147ce165869ea3e30d4c1ee834ca3df06948f6d07b02a9472e3a8879f0b79467e02191898626002a8bdc3130a8118b632187990f9218b28b2c2bd03a9450e16e9142a2b706ec1db85bca2af0f741ca514d872a45161a9914187560caa889c14f0a8144460218115020d43be1f2833aa1cf045406d50bd8f7a1e3a502c45b227d1d9e24e87668e1704fc3854a03828243ba086c14102191fce20c919e8fd31acc8ab46e382861b8a39cc2b10e711f7e35991108fbb1ad48a647d584fa439a3e5c49922c9125e27584968f8b05048a047bf940628123dac04b23951d7e2ab875e81c7126407140f3851203ca3d7c6b522b50cbe189832e8f4b050c8bd47938d6646223c4c6b522251e160a091448e970a0c85e46498d6a1922323c6b50c8d043e0a0810e8227050408946458d6a1912057c145015d02ae0a280aa8bc71adc2f140df8286037a070c14301c11a36359868c8d231acc348468b8d661a2a347c6b30d1d1bfe3a586fe8ecb1e4c3c2473d8f261d92384c7930e111cd639e87348daf1cf436b46cf8e7a1b3a36ac7890da91dce3df87728e631efc398477f8faa1dfa3c1c7e90f051e063f987808f471ed43e2479f8f961eba369c7cb0da51e563ef87a48d9b1f7c36647918fba1e8a299c79f0a65147e3ca851e8f1f1e4428f478d8f1e147a3c5c78d0a3d1d1e3c5851e85f71d1c17d47458e8a0bea8f5c5950a9a17728f4c313209904a609f8128825704fc0954127827e049a056c145015904be09f812ea073165481c519d882e467286bc50321ad479e2ab8172a33705348cd518f829a463a8b7c14b22dd45c618b9170a2eb0acc8ba5161828a458288ac6b72229438625490e0a1e70a0c87950db884a436a860c2832181032e0a680ca818b053406240c3829a030a064c14d0191047e0a4811e86570c4c19540c7829a031a08ec149023904860a48120874b0c5c1d2413d828e04f209cc147027110de18c8436886b0c6421a51338b3e0e5a194c31306510d3e18a834e86970c541a5434d862a0d3221cc31908710e8618b83a087530c5c1d440f5829603d2077c14b01dd03c60a580f087470c5c1d143a7862e0e9a0b0c14f02c141ce2a8907282bf053c0af4165829e059209dc14702750e2e0a6838aa1a70c4c89950d1859243423a1c2fb0e861c863ea87208e930bec28f90d30e9147960db870c8e7f1cfc17d51e385f61d2c3a451e180220d428efc041016201ca8eec59b0b3a163c7ce50398b3216347db47b38bfe180481044058a6640e43d943ff9ab207846a541ef880a148c1ff41eb83d60c040f751db87620c828ecc597072947568ea843aa0931d6c387470d8e1a05523cbc7970a651afe35f8399096e412421dc3190875475e2cb9064a3ab12dc83251b78a9e46da824c4672091417e82f83988e9b1d643ee874ca3a70d548e8d119066d473e88b8320a15342a40b951a98aae46a28e6c17f02e1472e26783a8a393165c1cc47cd8f6a1f323f1c7b50fc5471e007800a94ff40f484c4a7794fe159453b51c58676470e3ad8728a1fb06dc0d3508382b21c3629990fd0e191f862c6879c8f3746f43ae46718bf2165434490830ce21f843cd51c18bc2176a3afc75f02e546fe8da875ca37b1f2c3d951bba0661d3a8dcd0ff064946de2ca904882b705ec0ad51b58f961ecc2ee51b38b3241128d8c72b067546be26784808f3b1e7429951ada0ee05c28d5c76b0bba1ec63ef87b0a35342240b947a18f4214ca3ccc7990a65)) (q (ReplayFast.packedGroup 6 0xd5c19053698a1e1ac29b3d1bd23d54d96281850908754d8e28286ac8e87133421d41838e86060a9b0c4a323214d7e1f48398a6bb0f542e8535b86ce14b29acc2e302794d5e10782bd06214d5614e8100a6a70b1c34d5351884208342f9534f866e4d3639587a8a69712849a4c5090a594d1e26683a6a68b0ec41ca53438592047a9a0c4a50cc94b8625092e0a18f0a2c863533f89e2015c2db811322b21a3a99ec2730c0e1912087c053021d4cee28582eb0c7a1ab299cc59303494ad61e292b4a66f0b2c2e5869ca66b08640655333896603c2998c11b01a94cbe2598666a65b14e42c1532b899a10e2994c3d106550a8e03a807104220322150c0db01ae0a14856425185420bf4151424f84a20c1412751c3a3860cda993c3ab07ba0e92202c54d080944262ee91bd25e11af635e81588f8f183c88487c6a26344c419153238bc24c8a992c3dd066d4c8e2b6920d0b754c861e390d2a63f231445f85b311314c763418100a5cb15149728798a637134408153198866135a98bc0fd05354c560588038946b16c451a531382264c468b086fb8d8a1bea987c17f02dd4c360698122a6170ec42ec53098aa205ba983c55702dd4c161499044a60717f429953018a961c6297fc6b90ed14bf63cb92fba0de055a97cc3b320d54bde3e9878c880b47ac2fe8404a5eb010c08a8074a5e7152419b4aa386aa2a8a978c551207d4bbe83b9072a5db003490f52eb8096133c1d352e9808a0f1c1d252e78032448a972c795216d1f262c887c8a11f0f9484752e382460402970c43309054b7e37a870102554b7614981a8a12342441ca52db8d8a1c1a96cc17b02dd17662cf85d88f57422c3d545d98bb20e5296bc547207d4b560da92d38b320692968c72b066d4b3e0f2816ea59b003c1a751eda3da069a965c7e70f15458e88a916322c14b2687f83228c5718ac3e6879ca58f0e6c26a52c58b3e41aa961d10702a9423e8478394a5831bb407052bf8b4245ea95ec5a122254aee2d1804507920e92386c1b50e1948ce919816ea5730d548e75117a22e0cda8e7d1cf066d2a8e2a48aa2a56f003401d52b58b460e923c7c2810cc90bce0a2878f0f1a1b1437680ad05e60382959c11d02420b1406c52b185920752957c4a909420d22956c36706594aae3cf903e8f930fa40f187c8a5530d4c2c247c9a07e410c3b691bd0f914a9e10580caa3ff07848ff52a587c60e52951c50f07f54a860f08718a53f46f43b6904307d2078c3e4c7c903494a160ef91fea50315fc30f527b88ce49de21e8436a4e344fc21e860ea4a3134421d520d83564832927c2bb053548f61d89284a47317d4183869ea46f0c64843521f863243da907c2c3040e0c420b6c25902d947fe81f8799208640cc829c1a50356414c0b051e9884e17d28edc4ad01e1466e10985f0a29b40fc299876d0e564a3a84fd09f097945061f28394a0ab0d5c5ea503d86c2476a7b8c1ab23fd3cde141819e9a73063c645c23d02c52cfe085805c95f710a48cd44c383220dd42c2426384c6130c2a6903f0a66410c3b691bd0e56390c57d8b3f034a1f241f492351c7d2cfe0f081e31e42004469845d9a49e1dc2131c5d90a9a14cc3aa903f0eda098c69c84c3167e0e5489983e3096e4a0479a4b3f8bb21534299872b207e1db41318d3909860ec457d8f348f930e542da85da8bb3153481f91bd0eda410c1318d39098616a431185d9034a06a40dd82910f920e5489983e307d212dc69a8c8f23d214f493847c98a9a16d42ed83e31c7d17662a685330e5640fc3b682631a72130c0f08afb1e41098e69c84c30a9a40fc29987990eda1d543e482630bb20e5489983dd096e2cfc9288c8b0876119c12c862e99173c7c7b88f24967f153481f876d226612dc299875503c24a0478f45d984c6130c1d88e3c84c715343cc9033207e1db426182630bb20e5492883dd248e3c9412c81728bb3153481f904304c606948de85b50bb1098e2a6903f0f3e1db469c84c303b207840f18d31167e098c1ca913324720f7425b81bb0872322c2249067016a49ea131cb3f04c6450422492a09a73130c69c8f371e791ee636087b89e6f15341f1922b1e6e40fc299876d0e56453269cc4c31e460784261854d0a661d5469c8f37245649441ee8f471ee3156c9074d39898607842a6903d034a06ec6498799206633b469c8f7123d140ee2ad834c9ee3078481f876d0a72487c9288f4699db096483944c38a9a06dc81f853320861db439581a503c2130c72a8ced15f63942676c0112075130e261854d207e1db40db879f2086069491c83b103c2393a261d29f0986153481f876d036e1e7c82181a50f2e41bc299872b036e48e41d581e11ee22bee1f18399096e10ec233923a89874a7c2a6903f0eda06dc3cf9043034a48e41db83ab03c607840ec879720de130c29c855b246e457491e44c3a43e49dc8fd84c308a2112462a8ced173a2bec93d83f120a9130e21b84c3065211c456592a186ca49ea93bcb4924ee375a94fc54d207e06dc82181a503c2395294ec43d20954a6e21c843708e249ba94cc50b0d614a5e34282eb232d4a56163869ea5174a2c0385291a5220e62949c36d06994a4625b8438a43f0da490f834ca25b0d4c0ba912ca51f0f948a646bd8d7a1c42261c36b069a0f741ca83ab0651098e196913f087210dc25184c284bf) (q (ReplayFast.packedGroup 6 0x35caa4fc701025d5276176813ca937163429954998296052406a549784160322a4ac41d0699524e232843683db082c0f6549185de1abaa47c1cd038a0c42a46c357171d522e687859f1a115226253803ca90f415ca2b548583c24b628eac46723a90e662cf8398a8fb51f41d3548386aa5162a3fc43728fe10e2a40c4a701b144761ab911ca8ff14042435347899a4d1ca3ed34b075151ee2558436a8f3152ca3bc17b28eb1e8438a9473a116055c10f8170a8e3003c1ba834ea47b11ec21b47c782f616be11b81568b5b164491e45ab846e51c42d583250eae1d4c38a87a30b5a05622d5c5af0b561f1aa38c79d0f4246e43d187150c1e16dc0ac546f8b224a226b0c59b0b3e3582a36c54906aa4b2287ec3b11a2941f614981b720fa43f2a35c2530c7d51a611b8d5ca8cf4d841d44d87a8ce16742c98d86a8cf35842c78d5aa8cb08340f354638b3e4a12925c143249550260a194088e77163439d44478932111a85ec6b72179428e0a290a2a1e3050c8784b478a922d1a972c58d25c948ae2c8922aa4ab010c92a476782861d9aa21c2d328854bde0a192f6a7ff102c9ff535b86ca4d6a8bfd17f07494a7e2c8929ea16f151485b42638b22098a8adc59122b51fce24e87f28dc71ad437147dd82861f72341c2bd0d054f461e293d0a7bf053c9ef410f89de043aa30c2710f494cfe15b933ea68b16449a252d98a964b620b6c55502d90cd62a78334a477153c91d47c58d661f123bbc49f0eed50762ac941ca8371564a0d53b389e24eca9f9c5a327e5067622d832c83370674185819aa7ab0dec9ea53a1893e4e829ebc04527ad4e460229390a8bf09fc07852e18a024b829a3c5a5268d4ce60dd9338a59f1544967545d8b3e0e52a2dc2ef0d6151662ab83388987156c26147b586321ed2079c14b01e51e4e27887928f0b13c43c2543b85ca50ea9fdc2c927f54ef602493bca753143c9d441d78ab6075a9eec2f127b94e7e178939ea18f12bc863532f851a4cba99ac42f26694cce1469332a70f0b949c3509b829e426aa2bc3610645515614480f0a8a70b2c34e5451846e33f2a27c3eb03ca46a2a26c3010616096a317c5fd0c5d512e8de871aa893126c2b28646a88f081c0f34741828609c43a0544583960582a21c2a704ce1d126b8cd6b07c635c2a20c2e703cd50fe1858307049150f629a83bf0656107c1d2543b8d0250e628286ae8d071a0c14e54378a4a0c0c2ac86b08eef09e4323444781c2111c3bb86eaa86b13c434850a3840a106c851543389c61a2a85ec41b217a4452a18c045074d4f6e1d583250eaa4f6a90bc59903c2485c978542f88f610eaa16c7b90bb950ae187830303d950a68ac8112a497127c925462f8a9a18baa13c5a3008a0f241d35425889e10e2a11c52b062e0c4c1e94105828e05240828b04a5af17fc96b46fb8df602baa10c4e30cd612faa0fc19102c150763258580a837192c2c1541984e21f2a9dbc58f276d505e0ec809aa82b0fa40f185d8a1e309e424f90f0a827004404d47d18fa21922a08c6330d61503e3c6877f08d94bde35a8279093e4bdc323540d8d8a1d12a05d08b23cd502613587098e1204baa03c55702e150160da8154a45b14e429b800d21ed2d1e1aa922c95a30a1406884ad01e92b265a38ad102f62b225a3c17903022d1aa01c1e30b32176aa00c50d02714ffe24784fb0a3d4ff601e80c8a7f701b409153f98422032a9fbc4ad08b94fd622a852ca7e70f141d350fd8b2643f29f8c34f083e0d4235ec5310d7916b62d6860ea7df0b0c12453ed8596081c0e753eb874e10741d453e98b421a4c34251f986c206048fc856d27cf1e5438753e5884217ca9f1c31922254b361b592cca7c310f406d53df83a6235a9eec5130d594f6e2cc8532a7b3133c21d53d7878e0e8a9a5c41d08764d2c21c53d588920cb29e9c5450b1a1e5a9e8d2b5279f140c1d351c18ab245ea39dc545207e46f48e0429585ae0a5439d812ea79b156c1b48584a79714ac1e993c6a79307a404d53c7829a052403853c58b2a1c629e1c14d028e0c3c18193c183d202829dfc353066d4ef60a6814700220fd404e53bb8e5e05529dcc64b0c354ede34485f925574aac2de5063a266167c83152dfa5be454a9dac0df22a31bb48a853b385721a329d8c64b0b0d4ebe3e986e0957f05340a58175002e00fc55f53ad87ba0272567c36106aa2b3a9c4c42327114c660e581648147140498c40a18142000405141d786ea003c1a641d383a60c1c0eb53ab807a00dc251842d0a5941c62a283eb20e14a962cb92a4a7530c5418b93a788420fea244c0e1229e02b2242c4890a4212129d2c07b27470b7409753a184f219129cfc5130279469e1e391a6a73b12a4250834e838707240e18310838307040e38310a7370bac28593998c7a1ac28c6c2c723191ea63aa87a8a72f01241fa83a4a72b4dcc2f9842f00750cbe197861c8d971b2c00f53938846140c20153918792072c039538f8eba0cda9c6c2f10a2604ea9c5c42301954e261058091018d4e1e28286810d594e161779368a70708342fa517fa27e0e9c19584a90a0645fa9b0c50126c14e062f085baa6ff0ecc190537d84fe096a82cc3b320b20c929bdc165050605829bcc18d02c54dde1b08320a6eb02a400f5373885617ca9b8c1610586058a9b7c41d08014db628786aea6d7) (ReplayFast.packedGroup 6 0x542e04d950b013d583e30387deac1b10bc2f9560b8a2604e2b04c219018d577eaef8436ac0f12bc32f56058c42186425782870cc9580e038842301160a8ab00c5d10b9a0b2c34d547d8a6a51f2affc4a1269157f625085010a5957ee8618584abf318641638248abbf577c19655f7930e4f7c2d98982abeb480c30f55f387660e5aaf8c42b0b9957be171829cabdb161caf5c581042e436212ec2e904b957a69f590f50751579e30d86190c7e0b1413d80d30491579612895e3853a0b8c0815495894a142c319852d292a11faaf0c5490671577e89f936108715776282843aabb709f40cb55d98a0614b2aebc53905060a1c2c355d5923224841998926aba704042838106aba30f1c19555cf9216231c2d98910a11b078484694b4ab9b091c0b152c38a964b0aae5c115240d57262ae8f50ab8f156c2ae8fb0ab8b461c097540985b650228a1c4ff2285554e20f9552a9970114a6552b98a924ae2ae1c4eb088d42f60a290bca1471adc8514a8b8aaa2a2aab8c5972ae13bf61c88efcaa830c5caa053478b4a4d1a8e6c54b239955b62c9956caa5b0044a96551f8aba547a9e8c5a327a14c560069314aa4b012ca9254ff809653faa38c55b28e14ade05892b6ab83012c76055bfa15a0362adec31700224552ad7c31700220124ad755bb822a0402adcc2850495049604284b70522049408455b78b2652eaadac4c90751418618a9060ab67083c16581d4ab630af414d54b58a8a52d2ad7d3970a72002a961c17b258556b6215919aab5708c406e80d8a38f0c548e355a98322058aaabc55903ae0dd4aab546b88ce51aa9cbc04907ea00449cb55a784f6551a8f0c3f523c155eeabd92a8a1931a4c8644a8b84b248c23cdca8b0f360cdaad2c6930b9d4aa62ab875b20660cdc9549306ab4706ac9dd55258b4a5492a7fc5a529fd5686250863eab3f109cacd466f8d6619baacec5872b37085c2f855998c9618627b9c54d0aa23dcaacbc5a30be15656aca8fdf0b3e3e5aacac59d0b363e32ac9ce630b3a3a227b5c5511ed5564634985ccab1f05ec895558da0e63482ac5c423042a0322ac4c50b0d51561e1809196ab0b10b41c755838b3e166c73852a982ea4aa2ac0c54d296955fe17886b0aafb00f401c8215033118be2a685950c5d55ee2ef85daaaf306ac2e85577aa8a4fa2abac6930c4155ce6768d20aae316647ce556f8b2a3e82804c5970b2a4022ab6c59d0b3e4022ab5c1050a5955a624f87dc9dfb165c2ca8efcaacf0fb41f9852caacb0ecc0da9062a9ef08c4a7b861e88df1df42375563876631c2ab0c5950b2e3a52aafc5ff1cb952e6a5c8154aabb142c3574f618aa215347b0555b8aa21534767555988f63a7a9cbc34d272e0d4283ec23720f953f611894fcaaaf192ca0e8587042e495a991c58d264518be3ce87cd0c5d55561498becaaa7148c21284d90745521ea4393d2aaa315fc865554f8a8a3c92a33c64b0c3d4e5e9de83f528ce4e5a919c2472136058c0d581752465414e0f09052aa9b192c0b29453a8a6186aaa5c6011f55552622f861eaa8f0bac12d554585ca1ac2aa1c287268153462d294d086970d4c1a555418b4a1502710c5ff0c0238826f4c5ff1bd141762c8905caa7f0bbc9b6553d85760932a9dc647225344a41b147ad8f5a16eaa9cc58d151554de1e7852caa6b06dc0d255138b1a1544a895533973a477c62a54d78a8a535aa98c30501e14f9e9f390b68ef72bf417d46ff8dfe1deaa97c3f907e214b2a96c47d07f20d428abc7130eaa1dbc8ab8320aa57134ca13552986020742a93c5970a8a14caa92c4d3074d10162ca8404aa470fa48cc5521816201c2a68d4cb098e5342a65c3a929960e9aa8fc47506e60d3aa8ec63f05d64db2a8dc475069d546610c82170075545e1718138aa2b0f9482f90eeaa271784a7055118a4204f28a5c77722960382a81c5492a054c969929068aa1f40cc8f3550d83765412a85c511027154260bd9404a77705ec9dd92d8aa07540c3cb5103806e463c01e47658eca1fba3e1d1030fe106160c287250f853d7e1dc904699373d7c0de8c9aaa0f1e0425f55058b26069a0afc19f02bd540e82b9046aa0317ec300901ea9ff134c1d4511786ae445aa7ec687297553ee770858f1db553e63009014a9ef19042b754f58aae15247b354f3816200daa78c0b100dd53be15587caa9db05eca0354eb82f642da88bd11726d553a61aa8be89eaf17fc3008f56a9cf0d5c19b512d807244b401b54b9a97216eaa72c6011b0148462a49210a8ab515401d54e3a9ba00daa70c5db28964b62a6fc58d0b323e4aa6ec0ed01e212c401d54db823e01baa6cc50309b5535e2cb87a0a9ab05ec0bc8b8ea9a7045406b54d1808a52bc29683ed0749533e20e83d2a99b084c10c8072a9970fcca57520780de481c03a54c985860742a63c5511a9153162a88d30a987092c16280d6a483165c9205131850a129c8564d7786c244c26b0cd611aee16746aa5131830244c2a60c149029a01baa46c355291952fe2508464a97b0aec12551d38a92474aa5dc1590b7a52e63cf8710a96f119c31f54b58b321e82a59c381007552c61e98074a95f0f0c29654ad857e047aa55c13d26a948a62c88357245152a62c683b124b54d261d493eb2691529e29384649a4f349c1f18d24a94b0f8c8e854a380e20b2403954a187c6)))) (q (q (ReplayFast.packedGroup 6 0xc34184830f060629e219ec1ab061a05340a483090a560c3c18181d1039e0cfc0d08313265201c40038043008227842d085412856170c0cb8a6106d2157419e85f315aa29e4294830d0cca29ec5398a9314de2a542b38ad294f70fa458d4a618b420c4c2a085290a560e348af85712c6a1a4c5304a7983c607945a24a73829a052c50789e9002e29ba530cb2f16762ce453c8b2c8b8705340a4807100024ca4186830f02960dfc2e14a098b3246920d0ca09067e0c3c18481cf03a206ac186814d0292052c0388001000e0024021804113c216842a08acd0342170e0cc8036834350ac2948525061a14ac18781a1071e298456783fd0b862ba45608af115ea2bbc0c083e314e52986a1585250a560c3c2ae85f3080258d43498ad50b86298456b836114f62b2a56bcb4916d229e45b34ad595da2ba4a45921c959b0c3c18481cf067e05340a480710012074402189e10b42001ca1b854094fb0f8c1f48aee94f72b3456b8ad514f317dc90b4a77832e1612530cb5106c22b32518c1df2775282619f830f0612073c9e380431661278629284db053d0cfe19f830f0612073c0e883d1061a0524184814b16be2bfca4c80d708a6092a1cfc3eb06750d0e1ab8557239d0cfe19f8309061e0194295831b07aa073c18b814f06120c0c0058783073e598219fcb43067e0d0c5628b2302fe2c2a2e1c14d028e46821a1c309061e01940ea830d16860cfc295831b07aa170c2e585c9068614a433385a914120c34187819f063614a4295838f06064ef456781e913c12826184830f00ca07541868b43067e067c295831b07aa170c2e585c9068614a4333838f0b520c0ca2389e1158a0d8459149e1829a051c0a4814b14f228245308a3114fa29ec4f08a6b0d6e081413c84f10572106c16e924b214613e427f8a77073629ca5a1c06506120c3c0ea85c3039e0c6c29583d5062e50dc88946378b32069a1a1c317061e0c240e7831b0a5214ac31b8b43070e0d0c8894b538aee186a5a1d41d060614943584b37a9fe0a6a31bc001061e0c240e781d5063614a40a3814906062cdc0b182470c6e117c5a184cd263659825a1c001028e0524184830316a518de123830d06122d545a193e32c7a10dc31b964a96ab0c5c294830d257a18643188664968700042948525028e0524184852b06060a74ab5810109b12cde186830f033d0cfe295831b00ca0f54184830f03aa073c59b8317029e170c294814d0a56052c5aa8039006e002c5a18191073e117c1c293e3067e10ea5aac14f167a170c292852b001e2c0420187b515f12d4e14e810115f12d0e18b814f00160e7c21c8b00967b0c5c8aa4b37861e0c240e78b37048e526259bc1ab16222c2c593831f8bf6485a032c31b03560eac0a68149029601945a181cb2796508c896814f167a2d5cb3384cf099a2bdc005949901ae44dc860843d007e15041a98543063e1d448218b3716a62d649db8b5496af0c6c14f8b5716c60a7c5808b57820a051c0a483090606521a59ecb4300ca051c0a483090606599c5ab8b3d020a0a7ca43d31b05350a7e08285290a4a051c184852b06060a7a59ec1cb06364f2c2678af8966f2cdc59e859315492d5e1d580651686072ca11831b279644b40a781490296002c06b9255087a0e6c2a093c30a8606ac009855d0ab659a45ab8b5116a62b342ff9486acd32c942c983250ea21d548218533045a069ab33c31b16022d8e29481490296526406b824708b92b3e5678ad306ae2d8a896c5290a4a051c184852b06060e742d2912ca343298c8d089e7010227728d0c14d028e46825a1cb4306120c3c0e883c916355996588941515c949562948525028e0c242958303020a495414d512d820a0a7e92a829e968714ac18d839107aa01941e981cb07560e44292814d028e14ac187830303d22d0c04d80a100220fea5a1c1ab061a0c3c5a1912d032e59925a1cb43282a2ba2b32c5250a560e44200830f060607a418683092cca2b345a28aed07d207940bc8a6eaccb167ca0a921d95822bac0f0921d248544b60d5912d001e00345a5d66515de50545a556659622598ea0a8aeb0bb307841f185d8a25b05340a5912cacc30a6c082565facba4ab4296565d88ae14b2b2dc28b2cb3083c0cf5155801a4552b2bc28922dd595628986b0a40712ac901565386aa446ab28c3b320b5593e2808438ac9b0124052564b8cca4d04a3d5649894e12b421b5615895a5852b23d13f0709591610a80caac87351c1f18d44ac830574310563f85fe0bf4124563d8c320932b1dc285019a03c2b1cc32b08bd4496067916e8f070c5c89244bf872613843c58783097d0d8e1998362ac6f09ec12d4837ac6620ce4198837001558d629a85cc8e4b1c943ed48379062068c41a48339066068c41b56339082210c00556318592073ab17c20f039d0b7e16f825aac5b10a41ea562b8422073a3b2c7650d1903ee07d800aac530b7c130562780d20482887d10f0c9158262179608ac470b24188820f2c45589610792b0ac47084401b5621858a048aa39c27f21591cc60bd854b06aa0cdc3ac876120de51ca0dfc1ff0e6207840df50e984f643a2984c1e12611587e9f4961d8a0a135a3d6c7ad0349586e2ad8540ac330ddc2c256178a0a14b2397c17902ae1cbc983561581a203c2b09c5c923355846281936e8907121424184a30699) (ReplayFast.packedGroup 6 0xd3c2578373096223ac0cd889916be569c31f88cd16b218942b385631cf62f1c8fc8e4896bf053c0cd889911d62374465861f01b218245928dcd030238525acc4af11d6238429c863f119a18947514b57829e066c44c856b003a2d565fb8b5184b230c25a7c401284e495a088c27102212d2e10280ac96930c1c185824c968b0a140764b4388a22b9259dc50308922b4c29689d3247d2ce60da921a966306d40ac4b2f82060afc14e4b2d8a92594a595c5950aa24bba594d005046e3d12593c2cd023d2c965cd823717552c8e617823717d12c7e28584869637107458bc37706552c4e284832b083a2992588d4d908752c2e18c90b880bf003c18a814f283e064402f8b04960f0f345324b0586ea003c01d4b01aada477480485911f412bfe1498f06906720ccb1987af12b920ce57f883303461ebc4754aff906a1ebc4874af995d60e9c03480d695ef155c844930692c725844b1854095eb153ca4d4af385760c42032c06529292bc6032965c95df01949124aed80ca597a575c0652bfd2ba603295e895cf01949a44ae580ca577a571c06528f92b86032961695bf0194afe4add80ca43a256cc0652c452b5e032953695ab0194ab34ad380ca54ba567c06529a12b3603294ca959701949a34ac580ca52ba560c065291d2afe03293f4838301940e041c380ca070a54ac06527552a4e0329360951301949a54a7d80ca4d5a53dc06526b529e6032917e94e701949074a6b80ca49f2532c065244d2986032929a947301949374a3780ca4812516c06523212796032918093a7019453249c780ca43d23a5c0650e9514b6032852c86230194188467f80ca1d4c9238303000219fa3a9c3650dc70efc195467fabfa0ea2306c06b27f1151e8de904307d6078c2cc9403034a177cabc452b80924f42294c547237114962989058861b01942ae845f08f64fc4aec83508613131421d43038ab64272130c47b24a106862c69570829b20240b3880282971dbc95241498b3e42420a3c3b32265041621e905a80cb04140328b2714e6113c0a54105828e2c6c08283ab029a052458983b307622b74592807703960682082c1051636051e5448b04820b04141c88261029a052486a8b04820b04142949664820b14a41c885250a560c34588814d028e0c0c08284b722661dc43608b05053e011ca0b4303829a051c184830305220a6c8588047275914a656e8b11072209840328b27036a2c1c84d8af68297116c580406582962b740328043160901960a6814900ca530451b8b12861b00441fd93c2829718345728b050a5212dc0238a610c060c340a381490612052c1268b1f01ae29ac4f2931b087a2c6c5898a791655183653e8a7b0cfe28b40278a61046205340a4852b0296035c2fd8b1f160a114451c8b1316360f541f383e10766274c4e383250ea61e8c307860d09e21b8a53ec43d152629ee57c8b010cfe28e453d467f94c2180c1868309049a19fc5824a798766166c82d467f951229cc21e8a2d00f2098453c876920ae19fc1928a7d162519fe292852b0cfd29e658d82610a4a14ac53c867f880219fa539c149029629ca549c1490296035a539c0d715ed28b60a4814b14e6035c5828a2d151328e458f4a2d94e628b453ec451163d28b658d843d009e14ac58983d507660c943a890430eda051c0a48a7900fa01fc5168051053e2c4253cd45d162129ce5308603061a0c241264a39828e052451c4a6b899e14a2530d49915ed28e6267804b020528de8b38260824f461c093479b8b1a1e6a0b8c55502e11c7e8f385570e3d14a60a381490a5127a605489e8940f06d496149df94d6277c00c8a06946b06dc955433d867a4262507c1b50d7901960a681492982019403849e58292052c22880d693c30f1419540838106429c0b749d582fe4b924b9c369065918b62a3862c92cf28d451b467f829a05244f2805713a9170e4b388f70bae25ca294c04702050c3e0f18404853f167c0d2426196160a7c13081ab0a4a14ac1818b1b16222c5c2cf8557061e511c1fe8ae503be0f94294430f84c214940a681470a560c3c18183fb278114a6000814d0296069450789e90e521d6c19b8353003200e4562433fa4260cf681a9230853f098419e81ab0a4a0c340a68149061214ac187830307f607a49e185c303960cfc5a78b4515da2b8453e81e5147227a4029829e867f0cf42e181cb0a4a14ac13083fb278606ac58d85290b3e0c3c18181e9029a052453e833f15d62b640f08a3900a627a219fc30f060607a40a6814902960cfc0d28a39141e27a439480530eb640cc56f8ae3260e15449df8abe8b871494295826107f64f0c18781ab029a052418481d500e20eac14f8b1b0a53598ca0a8aee853f2d2c5a7426186061494130855d0d6109861308529053e19fc0238ae4853f0a7c184830f03aa14a413083150b86011c57945c3867a14940a3814902064af426a429f8a520c5419e814f008619fc14f85c300150a7e29284d5053d19fe0a3814906120c0c98d93548a530984187830303d20c5419e8525029a051c184829b020a136c95e81d515ce0104a0942618a4a0c0c357852904c1170e19e814f0a820004292814702920c2418785a103aa495498e84d68a53157418a833d222619fc33e810484c30c0c292833f0a5601e4200830f03d20c341308a7b15122ca412c8b0a867f)) (q (ReplayFast.packedGroup 6 0x395407086eb0dda1f9c20984ed09e222bc4358167024623e405890e488271acc3c686910b5243742098979081a260a209c4090826263a541c14f107a24dc4a4893f1272050c27684090d660acc249878b0fce1a442d485b10b6e43740e88a828e73000c01e8037085a14b428580030a721ce23a0c21d114d0bee001803d006e10b4296853904ca227c49782fb070a142c39cc50f06a10fe617f81e885f71acc41c8143122a13cc00a832706d6113c48e848509da249c24980e10dda39543c681670812104c477892126a224aa0c1c65b051a000c1458037002a193c32c828705020994182830b05fe188406c873907f202c487281830e820bea3e5c82d02ce20d23a0c04f0006001c0a7810b00ea0744349829d0e820ac43e5883d0ef70874b194741907253bc48b42fb800600dc30182fb122a23bc44f886302ce019c72688cb0346245c33b829c85f7000c01b80150e82228c416889b10b6050c24c82d900ce038444c9149055e07cc17d8afd04b22c0a3a0c14f0e8220f4414883502ce019c41881531b7d1d060a781430932038437591490e6e1d04157877b1502059c11a8dbe8e8308e40a9877b03ea1d04540c8cd00ce21923bdc8c700ce21823a0c16705b21dea0c1c04f01b2000c01b8015029e24f449188b7109a25ec47f814303ea059c16c874110de019c46e8153055e2d040c14741856213bc0898afd214a1d021fcc659051a000c145803d006e10b432d8281050e1ce489f83850a5a14e4185918f07f2255e285835090cf2504494821d12ad1ce606c8003007a00dc216852d27820054301814f04ca0c141858739231e073c09188670636504c5408923159a2372540c14f1502570c42f8863159b054c6c84a81829e20e441881531b8d219e29e8539070a4e5c1ea47398c42000c01e8037002a180c132830505fe013c035806901624394a0b8acd0d260a7439c88b7105a227c44c885b055e1f2a39cd4290e722194431821d10cd1ce62758a810f961ce2540c2ab056a0ac45405429927a248c10e8952a82f036400a831b2826505c47f94231279505ea0b886110ca508e0b38d92a82f13acae18739907220c40a98738a82722dc41695c310b54fd635b82030e7d4f2e0a780cd04910c262858e3506123a729e3c2e103d14f0e003825105c22cba9dfc44d086d1c5e9678717206641bc9d6c157044a1e629b0cb63029e58fc0f4526d894244ae93c8138a14f24fc19989329abf3934001800711f602940f28d5e98eb12a49364b619d3a4eb49b0912b0a5a4f049df8e6f0b3e4d849d6912b0a5a4f0421e8e5d1d0e155c0a78e4904be0d4c18d8387064647445b0875507ca06ac0da85331a3231d411590a71b4a034c1128914a783593c21b4b6186462d843a890430446069a895ce5d029e39241a98523085a10942438437087a4ef48958bc706f20e0473d958f1d4544ae2168425277a10f472e814f1c920d4c0bc912b277f39ec2288da4a77b39bc0a78e49000e06ac0da807318e94eb673793611cba053c7248003000e14e474e93ab0a5a107c924842d084a0dbc1b68e7b178e3a8c0cd8179115e0ecc63a81e12b4601ca9d5c0030a7211dc1a8850308754d8625484a3086e3a729adc14f002a006400b8919113e44162bf819a882b105427680ab0d1e1f9c36f4b61a20a0562221cb6108854d5e0a785c900d6074a1e1c0070a7a0f0c1d2842300e14d564de89a30c1224ba9a5c14f049e0a14afc4acd884a0e1456683d2a69314e421284270b014d1e0a78d90a63b039c06b52e5829e066c29c84b1051257aa956c14f1b7e370c5cd8dc906c205fc455529b829e0e24937929b17c22f8c1aa927ca537053c937817f1e3e0d8493ec9750ace25c2937c8bf118615944555255841e4362566c4250a5a000c29e853907e62b345498350a49f000c01c814f2992074406a83050596065c41389770c3624bc462801b1649492e4c9833312e948fe00180070266040c052810109960b84160829ca44f372c0dd8c52a43b001c0a781d3057a4872912c5a9037a0edc9ef521d80e208440e8520f80ae32da3efc49904f218143ef51f9829e083c8fc5205829e47e615e81cea3bb0a24003807500e2083c01790d8a39f17240e94e15846e38528d2c27101c146860299428a21f126c3c4c2730f12181c88751918596053c2e3821303a1460611b8e1aa2ff07844885159840e07a28aac1b5194944de0d3912d8e4e41bc90d50f5918a16cc45f50e98e0213f409550b185e21aba853c00729e1339e8ac93b2995b001c15d95e4991b053c64681b7195a0ec46584c8d991a0ec46484b67829e339c5b38f54a13b16dc3e250918fde1bf48a94ce799ce0a4c65b4f119e2206dc76e508990de0c74435505991ba015c4bd500980a2014c46b4fb7807642b27d0c56918593e7648889b90bae26527c2c85b0ff221d4001853906a6006c2b4803b0b0a2fdca39816710c93d1629e814f1e8a074a361c4f5091a1b0c3c64f458b9a084c0e744bf89ee102425f4c9399263cee0db8cb29863053c61781b51f3a0ecc7c24c2f9e760ecc7a24b6999ae3d240da8fa496cf06d47db4b63829e50fa5abc2e3249d158e001814f0a7214849ce88dd0ac6129425184a708ea23ac469883104be23345ab8a95007208540cc828301ca232c30f8b598c12368a2b1c53900064e74956814f11c2) (q (ReplayFast.packedGroup 6 0x4c5e40a88090006053c29c830506160bfc212852d071e0e341e8835121ba0744506850d1042200487287fb0d6e080c1578803255b0204a0450db900e053c0e7880102a60874405829b053a53fc9568811084a436caba83d6a55b20040a783ab2192437441085b51e9e05fc7934a8388be060c32786590cb6000c29c8287051a2a0c06c845308b60e3c1c4852309064fc2811c939124208744a84bad82f62f925a8c39328412a0e0c1864f0cb20a2c1408a8288bf1ce40c1864f0cb20a2c140845f065a116c5a888ab0e6e2a0a5a8ca83003a00643fe4a83973a053c5cd8bad114605ec5d4445f8a72000c1a687390306193c32c828b05022a0c22f8b5111461ff400c8fa1973a2eb612c8bac982b05ec5f7835517e12d460a787370eca2ea44ccc17b17391d965f194e917c1117e1438281126624644cc828712320a2c45581830cb2196c0a7830506160bfc14d829d08be1a4c0e8941688bf19a448c86030c4225dc22f82b309a225bc271876509792a0e39c818305160a1c140828d04ca0c1417f80d901aa114c3088a830e6e2efa541c1431146227c45988ab118a1ff424e840b0d66006407086ed0f1a087427188a7262e22f2375c0d908a6035429c8003069a180c0a784070a4611fc37581cf022a4b7c5d887370ecf22cc455833311751cde00b801d10191bae29c8003069a2a0c37589192baa1d9a375c53900060d340a7823911a620340a98017176508e624e801d01c21bac39b87672852054c15782388ecf00740a78be317e205ec3b34a838a72000c1a68c148e73060c32786590cb6000c29e814f0a720a2c1438281051a0c1418582ff0e72036406a845308b61844ac2834d16a2408c291842f085211fc2e681d11506305644f88ab28264e5a541c14f0a7a17340e88a83182a4ab449b8933119a250ca1585b51f41305629c8003069a2464465891d2baa24ac00e85b518294ab629c8003069a14f49d5868505364bd407b92aca75714f400383a50a72000c1a684d725ea03e4956c0c325be01e4a0988d312ee221c15781fb0d665022811d5850a7a032c08a806705362a0c5fccae10d092d4606a883d107220b40018007108a408c10e80cb2c66045414d47398306193c32c865b0006001c145828705020a3418282ff0e724eac93f8b51108a20f441c882d17f21844811852d043a58cc14d829d0a164942811c8590a7a10bc2148855109217342d88569204609647bc4bf9a75621140a793c1109a14b4217842910aa21242b4831d1ece30340bc8f3896a314e4001865b0cb2060c39c93ab069a193c0a7830506162d440e881cf00d62fe4308947e97f314f4b0685cc96a31ce432d865903064eac29c8003069a193c145828705020c1417f8a8316a20a6c58f925096a30bfc1828281050e0a2c32c864f0306196c39c93ab150614f495684d124f218443424a83853a2a0c48a889f122e246400e947d17d605ec5a84beb9c9a0a4c5fc4a839506053ca4388d11262252c0a9801d17bb2fac12c8bdca90f521c10e942aa90f51f40a9821d119951f60a7955517bd4ab632d865903061ce49d5828b050e0a0495653ab885a0e349d5852ca55b49fc956947d113e246400e8b98a8fb2a0c0a9943f919a08744684a838e82228a4bfc89b02a6231a39cc1830c9e196432d80030a720a2c1438281051a0c2c17f87390852183429680c912fe28341a8838d150604cc7638b99285650de12c8da4a857228c00e89329507060c39c842900060bfc18580c9000e0bea506c52d0006001c209497f8a5a20e4416883102a6142c4258003029e14e41a88851071a21141998e3e8e73060c32786590cb6180c001853905160a1c140828d04ca0c1417f873906560d34b1c8621141a50ac4bf8a82a857143423f497f8a72000c1a6832b12fe4e5c581497f86565754581897f150e048c0339412a853236c19988e0941b14e4001834d06561214506812300ce2d0496f95d5282622aca0bc8d302a64ab2a09c14f282e0ccc459941311b5505e0a788bb11c2504e00e815317652d060018539069a0cac541c84510922134428884b063a0ccc7394a0d8a72000c1a6848515062d04506867b05392d0629c8003069a0cac5a092dfa5be4e5e7398e8106c22eea96fc14f1156395471f817917752d0629c8003069a12141958a8712fe2c0e95688ab1caa2bf60bc8b969507001c081829b141a2a0caea8a8712fe24cc4ccc21d129525fe4bf8333116625e457e898892ff22ec4cc897f15fb007418e95c2950f21a4439833310d92a0e29c8003069a37da506c003000e20f4424884d105658cc41484e705b60aac96f47398306196432d8003000e14e418582ff085a14b4064838d06a2104e28682fb83d202920c1c64f0cb2196c301800305160a1c140828d04ca0c141858015006e00f4216852d09e6060c30882fb0e720e1418d8327089e116c242850f1506104c4d68859118a124c72a80e102ce1ba4488870121ca023403c889705b604ba209c003007a00dc182830b05662a1c2098849109613b42048acd141a1a441de87730fd928360a785a90b6216dc86e81d114192b360a7804f039e048c418805710512a1e0a783050616262c4bf84ed08122a1c34887ed0ee60ef402781cf0246238402b8872950f053c182830b0b5216c42db90dd03a22a1a209c143002a0994182830b0926) (ReplayFast.packedGroup 6 0xa041468655094a12bc255865d24060cb421b83bd003a2c0a1dec14f107a0ef46ea42fb86161bac00a80c9082608e40a782fb0266141c21d90daa1bb175c48350db9d8e05e475a42fb8006001c18582ff05f5257e15382b312bd28362eb88ee8827000c003830b05fe104a375c239050e0a343758a0d10724d6c00e8807085a2462375c28d05163e8437550bb900e2484001800711de027c0b3807f17053e860018037085a00f26e4c01d0e6e23d421785d712e13396425801d12c92f7641a801710052836146828b04720a0410f8a0c96ab01fcb214a0d907a50ac00b842d10111bae291823905fe145432986b084730bfc5aa823905162834375828d105a0a0445182650a5a13cc28588bb0926038437487010a2621ec16d812a941b1bac143828b113e060c001828d095e00f45064b558caa0a1c145889f0502228c001828d060a0bfc5aa8bdd007a10b429686a1053a1d025f2ce91046e39025eec6eb050e0a2c44f818314192d5614586eb050e227c0c18003051a00dc5064adb8ffa000c01b88b3000e21ec04e8acd80fa2df2506c14f0ef72ecc11b8bc48dd70a2c146882d02860a1c44f828111460c1417f86eb0cb222cc3bd8acd084a10ac45788bf0d6e18cc45d849314192b3641686591166050c45188ab093a00643fe842f085222fc45786b7141b08744538957853a19a425f868111791dee375852305fe1ac2375c77b050e0a2c44f82811146060c0a7852d12ae2834375850508762a0e12c8e54941b1dec4b7c50b0a59255e146828b0ef6271c2968015105a000c003830506160bfc329885308fa14341c688ab00321ff417d80c890a722cc2968003000e14e41a888bb071a1a84282851311560a7421d833302123bc23bdc0150516000c29c84a5095e12ac32e88ab069e0cb439cd39706ae0d6473c46eb9c9208dc75346598846107c28ec7fd0a3700644554519915e22fc3fe80070a7a01cc44c85d100aa16d45bd45178e6e053c40489331286080424e856917d2054c4669123009e073a28ac14f0a2a2f0222fc14f08be2d5428acbb302f62ed222fc14f077a38e41f3c1811cad0ef60bc873885a709645e3418385fe193c9b481828473148c35841838c9e0a2c14382ff077a13cc0c188b309f613dc45d88bd0d5a19d497086208307196c1de84f30a5a147428d85150c9e180c0018539050e0a0413282ff0306245449084fb09ee249c49486ad270e19d433489170c4224bc16982ad08661a3423f87f1069a478c2168201100d060e17f828d05020a1c145864f03060ef422f865b09e614b41828853047224e410e8fa112a2035414d80fd01ee263427c888a8473060c140828b0c9e0ef432d84f30a5a0994146828708be214c28c8517000e14f40a78305061613dc11c842d084a1dec1d282012246038402786ef039e1b14056807907ce01fc872897f17c908e61de84f709f60a0414586590c9e196c279852d05fe099414682870306117c42980030a720c14185834d0472255c7d080d908b61baa4abc941127e1ab423f86750866188211cc65903060a04145864f077a196c279852d051a0a1c22f8853085e08e47d08933128615a45d442398cb60ef4279852d085210bc29c8003069a09941468281050e180c327818308be146429e814f060a0c2c06c861108a6173423f81d1047225b2429c01d002e1d2427b877b085a50ac4b7821d270e252a3bdc809103e08749c3880a8e93259421688148e7305fc12c8f5088bf000c003883d1072212c27b8853270e1dea1dec1830c9e196432d814f05160a1c140828d060a0c2c39c83bd107a20b43fa884b081e117c4248749106207440e7806d07a20f3c06a838f1f421dce00d88448e930a341de873910961fd4207845f10920a2c416828710720a0441e81830c9e196432d814f02a61d2431090bb108a006c5ee474985160a341de882d050e20e40a981830cb2184406c814f17361a466df817f1b91117e146828b105a0a1c41c8281107a180c003814f060a0c2c17f83ab08be184406c8acd0d2220c4039815318a51a460018007029e0744349829d0ef5117e3fa8201028a053c13283050616216435982b309da102441881d1039e16a402786910fda1fc436291e301560b6403c90e5106910261d580070a7a053c0d5815300aa16dc03985d3192d0ef639c81830c9e196432d8603029e0a2c1438281051a0c14185845f0812228c44f88b30ffa103c3a481cf11320abc3b988af00aa255c30888c5077a16dc652825919c9255e06c88b702461264273885b15b6280a3b9c0030a721094296895707191d26145840911661ce43fe840f050e227c14088a308be060c32c865b0006053c29c830506160bfc3a488af084a14b41c7838d07a20d4486e81d1141a143445f889921ca21ec35b81ff055e4ab444d4749809e0a2c3fe8287113e0a0445181430306196432d8603000e053c132830506160bfc1d5807303a20ef43088693232222dc14e88bf0932139c45386b7040a1d221dec5a9075614f42e683bd11891026541845f0e72060c32c865b0c06001c29e814f050e0a04132830506160bfc00b8809100e205486d804f262e2044039840903a216a49d58611104e17341dec2b309da10ac348838f0fda0c6c3b983bca757201c0a1862110321a4c8c8849909ce0a74410880b0d6e080c3a4c2d30e91))))) (q (q (q (ReplayFast.packedGroup 6 0x153c50483eb238559de1dc936aa92f0244a4b50e38412438c0cb55a7836a0a7a969c1e125a50e561f4859707660e520b7d5a702dd59d612c91ccace717fc2fd901cace30a240cf566f86b2549ab36c1cb25e959ae1d9966987c64ae2a3bc3c51ced4b667338e550b3207846ce854525b2390c9198e9b0bf64114113908ca5b305ec84bd47725b2089484b566784560894883566586560cb420e8af0a75b1c743959070a60b1c3c9d652098c024c1278bc5ff0bf63c5a82ad20906aa4152904d2091de5598e1c08038acc300f401b842d0709597e26690a0a987530c06c565d82f60964883d10702ad52ee1dc81bd29753a9e2ff85fb1d4d594e1f18524aac70ec4ab1564f82064d64083564580860454888906126b2040ab1fcd9908f63692b1ec43d24f10ce619c8532ac6b06d4552500d8c0217ec806527787ca1afa814c6010bf640a219cc72b0eaa0ce4191c46724ee0c8ab19c59303764432082c437096e0412b13c3070616092a89ac35702f244d2847c3b1211d588e1f183b12571549e1f195272c2f1cac97953278e561d5419b93270641581e1aa96069e7b3cf411b8fe4ac0f0d84608560383c641127eac6010bf63f52affc0b500e157f63ad923aa47b114491e55f988a249e2af5ce9308f639f2af4cda52bcb114c93c55dfa566035aaecc4a701ad569e03f801eab470454b01558f86a24fc44e3558588762bac21c557983463ccaab8c2f12c154d4e34d9353059a036a37dd17700a21beaab6c1d5257a073a3e6c42d004e0322314c54d0bfe18a43e687e0aad718241395567811e4e7a0c2d19d003615a40c255558512065aa9bc2db09fe04baa97c01904d6127407054f18a061002a77d4371b2553a617786aca7db17349f685d0a9b3128c29654d186320c5ca65c50509a94d6e35b86b313750be620c849d26b50bd60298b6c85e70bcc17a82f9091153062298436a86b0ae4a1a54b9ab2e0e6c2e954af828213c496587928afb085c2be50cf892a0c74867549b8af2432aa4cc37b065944a62b29129289109ce1398648a6231844333517980a64c448bc5495886658e2a47c6510a59521e32b852c8a53167c294457d8afa4dcaa3fc2d7025d51f62e285f0a84309ac0705417827e103c03e9416a81f13d4a07541789fe04b2a09c2310c8210f4304861d063a37c29f3c28d096642b2015c02b215d3e4e214860c9e8312cc14686629e5b18cc9104b4b88362d2a647cc8f27ce3e4c0de8cae991f3d0464781bb1e594f9e0db81b519914eae253852ca6d310649adc27125cd0ca61d585b7063a17541948cc0a18f188486353178cc64ab623c843a9a9335240f18f5ca447165c0de83b723f71784a5c45bb8bc2163485b85bb0f3e1e9a85dd13101ad2e4e95a93f313a62782581c4490a592b9629a9222941b19ac0d3477b83024f9c8fd477387c60784849473782e640d414f4721889e2b920c1c4232c8905360a6850f03050bee17d86ef85a62ed217dc14f0ef624520c1c14d05160a0414682fb107a145ca1581828a2f12bc11cc41f0a59060e143828105f62454146883d029a08e40c18003029e14e41458265060a0c2c01e8b25240614b420384230842161428b42fb829a08e429c828b051a0bec2968423083e10847d085850dd7197428a465f829e20e442a88450ad22c8a32ec7370ee61fd217dc23900060a2c1468655095e197401e845e829b0bec0a682390a2a1bbc0a686eb0472060c001828b050e0a341858037007a12bcb03852d0be60c1418582ff0cbe07a406387210e472484506892a8e4307a4390872302ce39340f182371a9d1c8e29e814f12fe074403585cd0d421a6a390c007029e1a8428585050a260a7421d81091d691bbe1408939029a1bac18582ff030e2c0a32fc30b05fe07a400180070a2602920c3c30b0be5053617d86eb0472060c001814f05160a1c140828d04ca0c2c2b08653029a197c3908579007a032c169883d122a24cc592849d01aa038408586ef15021c8c0a981fb030d1c860a6828d05020a1c145818304720bec329865f0ac20994182830b05fe1c823e5c20303f623a2390c14f03d22b343e581671216080c2068b93030e1c843dd85e30b521a7c0e895ce9727059c477814f12fe073c03380d5286d1f2e3e589429607250c2eb81e911e1197e0a686eb0cba14b432982fb0306000c1458287051a0c1418582ff176a00f41bf85790a1607a42968b931c9a000c003853d014a2c0c32f8a390982524c262869b01aa589c2e6955f1cba341c7298e590a9a1f2241bc003000e20da5c9c50d0a0e2c0e21d865f88ba03646ea414d85f6000c145828d006e2ed498b8239050243940a6828104724394566828d05160ef400180370dd61974296856105f6060c0a7828704ca0c14185840f0cbe15e4581891511e201fc5c9823717012c0e100814f2176059c47a849d01c2448c377804f0e46073c4bf81868cbf2b3432f890b02ce250a566c93902ce23ea32fc65f0f97175c478465f82ce144c566887e877b1f2c41e42fb8dd608e40c180030a720a3400a83bd0a5a0bec581884b0fea006c422865f0af2215495693178006001c18582ff22d94ab687285d717b92c0e37583bd0a5a0bec11c8281051a142c00b88090006001c28285130876027472a90e502ce2f7232fc65f071a104e23e8350877b005411c828b050e) (ReplayFast.packedGroup 6 0x110e06c80050076059448d88d5115a203cb698017108d061eb6381870ccd0a06221852d08865b442df8005062a0c4c1c2881b08860a0430185bf062e0c4c56d8319119222a4b6885c70a76184c0b283151f8e20ec4278764907713cc18c831318160c4c18a818106b222e44588b5b16ba433a140c5bf062e0c4c56d83190886232445496d1062a0e1430985c702ca001499786672cc20364140883f10762284b488c0c9193184422e48a988865b4429d85bf062a0c4c1c286130b8e0594002885310e217cc10c803b2da9171e10985c70be921c6429887102a6249418e891e90e3237c18e88d890a722e418e88b0909f0c4c18a835906c23cd241dc4430a5a14ec2df80091076213c2898108909f16fc221852d29a2210e35081870cc920ee18c8313062a3b941aa8ef09037198401d453b8b7e0c541898443070a184c48d894d000a14ec0b188ad0be6084c106821911aa23dc01d8153034655e478e817f17bd198610c960c8a77184c10b85f50b8e5b32221c5bf095e14ec41d8443129a097c10e8934888720ec330853b0c2616fc90184af096612ac25285210632001418983172da2058c01e825f109e214c2fa85c50b8e1a4c42184d510362b240a988e311b2110c4734853909e084c106881b02a6233ca1188c8909f0c4c18a96d50eca213c417484386260c5446f96d9117120eeb6885bf0966184c41d84af12360014189831502c600f4450801d0eca20ec450801d06260c5460a8bc08cc314ec30985bf240612bc25984ab06320014189866124720a2c14085c50b8e058401e883f1236249448f88a1063a5a445dc483f800a00f45928853109e20fc10e884290a70c6466888ac909f007440dc8a9043a229229dc6130b7e480c25784b309560c4c004853b0c9a195491c85c5109e206c48d8925123e0c746cb484f8b8e17149008b27299a583240dc0052752002491c85c702ca17142908319062e01d440d869b2da21a8c33a803d0622041c99a8b25041a04e404d969114d9206e18c83170d2e135442942f5800a00f4438896b109e25f445c881b003a0bd2429c009020e363a309c2c7050e184c94a85c72da2058412545bf8b7e053c4298b41858e329a429c5bf029a03749018665262214b442980da95b717141e94853859a001c35085050a261a9c8c9829d0be6171408494cd024103762df814f029a5b2c8c880030a72037442984a5095612cc2578839106220b41a7832d108a00f4b6c4853829a000c29c86652622271c31983510bda17149999647168103760a7814d2d96000c00380dd15b61994988852d138e18cc21b86a10a0a144c35385f3060e086414e80370212214c86d8bb095b7053c0a696cb094a12ac25796d715b55b660a996d4adaf037400184af007a12ac25284370a2a053cb484adb865a10dc8c8814f113222dc4558dc71bc206dc6738e0d0b8a22ba28ec0dd0a3a2b6ab65c217033116feb6585beadab3c7c3b2836106ae3cfa8d2c49923493c7e5f08f3902fe3c7ab69c153173526665d4899917352dc65b88b7902f62dca505c495093a282ab68c2170be55b2e31896cb0be55b3e259828d0cc95b36145816503315b2e180830b0cca148435850cf8822139c8674d4986aa2ee2538c17902f63002536ca6d14df5b246a44a6d807e277c5378a7114da0e4c5de56c983c2079468456c78d2617b2673c31d1bdd33466e38e1502f63752655cdc7046e383a648ccb119a206dc64845bf8a8216fc2f6444388220c7422145c18b821a72653c2870c26092a3c2cce70f0908a66538ca118aa32acaf28c788443088411486bcad8b0e942638516960f2a4c2808b06ad87148c2938480ad83109c29656bf8b4a0e82afed5fd0ed55af61df852cacff169497495d12102107cb3f56bb97fa0c6c5ef8e4d1802066c1c4817b2d730d5445556b78a9605ec88356b58c9614d4a0e8587042e065ab59c04b0982148c3da83a30b460f6a981c553260514ae2958049157e0fbc95a565b848e426cae6965b0c3d557631f82e52ab95ac608a80d495cb0c2c910853515ca085c2c356af80922b2ab56c43b2d5711dc29656a988ce48ea37dc1fd0df54d0e038934300e5520e0e583cf21914a66172863b2531446e297911aa2330d5488c94828827157420956a785fe0c1414e56a5883e10b404e505f87c6417c91d56a3869e0d3458d9686a6b314349ac5497898a4ab28b4c423292d1c962b5849b04e61c948b452b1a56242ca9a6d34d25e5018e84d824708a6018c06d56a18c961172b4fc50109b55a761aa879aa11f1644847479b8a920fac3cd4b2780ee174c8768b26ad370e2c064969988521742930c04124c1513e0c58160a03f0964a27501da03e17f480e51ab8b2e46ac9afc59726bd5a5e2ae847b2d2b10ec21b969386a24fc4281939d0a59524e23d9492ad2337540bc8dc6a5b702ac96d947ead1f0cb41ea568d84d6037aa30c1fd09e21bea567d55d232e100ca788475008a2b3a56ec2bb15b91bde15894610dee454ab45c5032d13107429656878a122992b42d47124a6075c2508509163614b259dc3690ab611ec1a48973167610eab41c3152c355a060228acaab4312acad0567f8b4a2afc19384c7074d59f61e890d2a4bf17dc131524787ca0cda32dc65b08b2497a917d22f248e0da42849664acf714349ec56798212040c15f8122a387)) (q (ReplayFast.packedGroup 6 0x173403285a90c0619a438186850a0a5a2c318863307aa28b42a08349080e000c01d88050f8a001c001809f102d22d643a88610bae21b240bd39f110e14ec4454805827e1f1427e88b50ef2262429d89688ef312343c547039086081c0e283010d26186432685a10b9a0194aba82c30e061de42a0800305360f5493c8523083a10941a684810f8b269c48185d713151de634986310c311c0e4218211041e081c34986190c9a16842e680650b52180c3348467100a1a0431886a10c6a1504001958f0a5a205c203841d00761c0c7ce87c51202123427487789203223407b886e8e0704fc27e88b50d66240416d812b0e061f9ca19868b133524064a0893d09be1b0a45ac9770a762652345c4e90d151e2e35984e90f152016480884280cb1a4c18b831900ca201445a4901860256c2460c52707a922d62d0961d0d09208e10985f2902f249421295f0900b55d4421806505860b9414d478b8f161f9c34545bf828a123c2df474b8e96430c3528ad680cb55d442182c30d26186414385a1129a173403282c30e96057440245c385de29ca032c6930c3255d41438843058616844a685cd00ca205c1898317100a170a40bc0092b9a070ca22812305ca0bc4080480580120c0417282f1039e01b408045c395820f52032c6930c3255d4143884305862534301806485ab00ec9f340658b42173421283cf08521074293840726b60c64002853705860a1c2d4806512d6070c3a58a730622161401d81f10cca18d448985c305aa24ec47e88b5102e26440c2c26902ce061216ac2d50d02208c2eb89051202242446088049047267c41189a91362230627481450d850b5616a88c10bae227216ac313062a5b5456482d5120a2404402890d091e13ec274856921790b562eb895b128a267c4d482ad05aa09a427491e327fd244e4dd89970bae244a4b5c2870d4657ec332494d84260c4435286a3129a149c2f28664929b521c2f949358a0214b2492c4af0709246e9f486a515e51efe3df89c9138202044e147739b2a364c6cc87731b35210e86485a10d26173c21386192aea0a1c48d93e905ca0aec18885e7108614b4326957690871484421491b8b42432434985cf084e1864282852d0cae193448d491f9cfe39dc89a8bbe9237561c2f948f78a064332473ce871d260f9468c48e389f6102c35994ae8ef31de434548df83fe105c2f14777803a3c7c606817b17dd1bc6378877691ab0fac18748cf87d646da45cc55d08f60d22458d6ad115b131429648a98b1a4e02450c37f24a656a40c880d1007d21c61ab94588f7342ec21b43a18b4a13341d0473b987e06ec69e4673878a2784254913e8b730f1495a93d100c50ebe62f823718a50eb6339917a86fb109cb0940778b1a4f4c2f085b880c744fc195841f15e101860a7885d209e341c0318e4f00c239441d68e530f72395c39d80431c9a01dc1f28549075e396203bd32907a24c640e5944506f20df4b23803300ee0b14069811e8e77018c727814f10ba002c39d8e59265200b4a22473b80c6393c3dc873b1c991ee6869925306fe507cad4819100d600fc3d3c2852c291cee1d68e5310ba053c0318e4f00c239448278d0707ca395c2a483af83c64a7c2f087b90f4e482c8cc43ad829e21748278d0700c6393c0308e51008a2e4c1e395d11cb2434c1a98e571c9a078c3cd4063829e21748278d0700c639341d68e53008a22940058e59001e164c728887107d6078c3d0873b0d82395c50481ab283d018642e924d22ba0dac007814f0016447c030816526f6585401c43ad875a22a472843ad829e21748278d0700c62c2458683e5115a0eb44508e56875b167ca8183550a922d1c1d783ad23a24194246940e915b053c42e904f1a0e018c2cf83e50aa648ac2998e590e56072c19b941f06aa395a454c14f10ba003c8438e24914b01140a79445224e4e42450c87100c6507c02f81cb1ca252a472c48718a8a153c72b805f1ca1018e6c9887110ba17ec72a8e5b08a6018c0b195f501b203cc8a34871848e17ec72d485d86323952429c24701b5213e00680410162542a35dc1df0d76484a423c64b0ab220fe31f86a304b520ee26493d6905f045486a481b899e012c1d183f307da10e4577843a90274c2481a92d282e309640b8480f8ab60da42c084ab12e5176e1f592cf03ca1c6c8de85da8fff0fcc53d96648fef0da4b51454787d6153c2d189e1078a0d4c2a3938e8f73078c50487b92a711e3e368905700ba0c9408593e08cc306dc14f461382f206046eb42f589ce0bd22e3c521258d16fe20c878a8a770ccc9cb4411a34a1f0c8ba41118562044217ac41105e9110e30587c487770eec22184e909d6294a221c3bb14a213c455943bb89ce13b42778a5a85eb0c741dd4281820e04e20c3c6130b8e061c10b96cc830f19840c384b3095e16fc309920309560c5c1898adb0b8e0024039853b24020bd42218005007a059418c83130fee339c458418785020b042df831706262b6c30985c702ca0c64002831500120e14b6888c9030e1a6c3018661007601cc40793e701b2480417a84430ffe18d43c747ff8fee22843ff88a5105e217413380192b851fde18983152daa1fdc60a8c0c8fef006c00e87f6901f001401d8313063223249f3853b801201cc002803b02ca0c4c18a80d924020bd4221885310e20c743b2801b1025) (q (ReplayFast.packedGroup 6 0x44e412547f19c4a160e12c8e348557223c3f6895505ae04fc001814f0a720bfc185830504ca05344d587f110a2210c493827b050624fc31f88bb120a238c15582a9055a21cc47089ad039e019c8c880370b06117a482c1f503d2240a471c49f0d6a4ed2421c7f110a205344d586b506160bfc44787ed12aa0b5c153884304be09f431188bb03d2240c0fa90f10ac2159c2b589a726e625b2421c7ed12aa087449f47f18fda255413f8285127e087449347ed8d0210ec733888f0fe21fb449f47f18d02269433b89ad09c60b9409f866904be513412d863515ba07a413289ab124e186c481860705660b743f88e5a8fdb0b6c34089a50cee19a43f647f18d661a343f881e123c6240c0f881e88fdb26b4271870a8fd703646ce47e5886e36723e1cdc5046e37f2322c2370c891ef651c843a8f4b124cb46478b9bc207846ea4765863a080a036c5cb00da074a3a5c14f220911be2478333081611bc3a345b78b6a16dc4dc473d829e46046e54409881223e2376c14f117e25c447496d912551a2e211803a8813226c47788c71006102448845e3900601f447d45c3829e52f22bac3a509ad126627684ef10f112360a7801503364f9c32e865910590bde4c388d728c221aa179c6b70d6a26da101c14f2daa080c0c081791ecd080e0a780e318190616003853d08064f3c0f740658d2655d430c828710860b0c4a68064826f17cc293866481c730543b240658d2618642d080e32b32195c37696830f161de424386932aea168430c828701c6566403286ed0a821f0c2e686570f161de42968685080e465c18082d110860b0c48285c3026e2b5c8c285752d061d2c17b85610b5219a40c29333048e073a0c2c0a10c0600fc00985e3091a050c13a818504061fac3f2849912261cf400e89fd05e62af2101c6b305721e4c3f687f10f7a478c10181f5040227aa246c7bf091a1e922f1c0fb21a1123624682010bc61fb4345943514011e963f58a290bae2842246c8e3139a12344e545e38d8a1ef40568203003628620c2c5e30f4a293c4ec8a5f147a061452049098a16551240bc50b2aed126624c849514351f965578abb154227ec0c28a988f4b1a2c52c8a550bae28ea2f1c7e50fda1c043de87a50407080c2f147a594ae28fc51789d700fa54da3c5c69301c656643c585230d0255da3c5c6930c32038c32b852d0a0a1a4c2d085cd0c32038c32b80652aea0a1c42186ed0a5a15042ba891b0d4a0714b4786930b42173430c80e30cae2414aba884305862cda306cd9315fa364209bc4290422183403580c70a5a0c4492983d5026e0034b26473d84061e942f187c10e7a1e2a3f5caab153e2a5c4fb8185156d1e962eb89ec8f17175c54c8a9b1522123400d83628ddb1a4c2d085cd0c32038c32b89052aea210c3a582f70ac20b0c14385a90c0614e440b8585084a14b427987790f161e943768f9c8f4b053c035962a8ef3141434246ed8cd224243f687bd0dda205488a898e8ddb19a448487ed0f7a1fac37687a50ef2080c486477990ea269c410899d0282103c3bc47a5858643449e58a3703e2243442a89a704ea1e92486c40d0bc52426a19868b286a266c381886e8e97195c34985a10e961732482c41d138d0bde349861901c6195cacc85a105ee205cb418b1e902f1a4c2d085cd0a721614318c42512dd0bde071856100ca1a4c30c85a10b52180c33486310aea150445988bb118a22dc45f840d09f61de434582f70fda1ef42f14805827e05144ed47c3ac524a5a3c5c2e114e518c621b95750d261864143884301c6195c2d085cd058618c418886a515ae073c1238d9c8c631a4c0719599108618c42d085cd0602071435885232d1d18c607186930c32195c2d085cd2aea210c16183c129fe14b426393e90d4a0a6a071c6930b421734aba88430586186414385a90c0619a431886652d9e550cb0285270a42122c2e18805102e0f243a194ff128a038c861803f2afe1ac40508301039e091c5d889df1a06078c6ca40e3a1a205d401f8909120a050c00e890d12b61f0c07184fb08161e2c17989fc81c7295c0718ab685e7050c27d878b14be2a74275807f05e51f0e52e8abd01c7038c3e1879292b727e452c8abb15722ad420c86b312b5243600e890c920b05d401f88e3083224145008a23144a288450e86b712b713eca574905883205144ad8a29144e241450f495b803624362b48c229213434448688e3142a286c50b8a19142605144844945842218340638311001a012449dc2f1014924360a190d1121a55c44898aad13e22a9c5578a8d14ce1adc278893a922713ac48989f515622aa45478a690d6624ee16e941692271adc48989e713de277420682dd010227cc0a184fb0259244e1018275002e298c20d8488921b27445268a471496293c52489098836241627d877892032e0c5c7817b1701238e4e689bf1392271447189ce900b1a4c31896052aea1864b6782870cca16842e688050d0a0e6c40bd57510860b0c3498619050e0cb446081cb00da035c12448058d261864aba82870c62199429095448e0703f486846318d2616842e6957510860b0c30c82870c9a1c0c31887c58d460c420c2c20503091c0e1e087028c631a4c30c864d0b42173431883cb0e071a84296469197060fac5f846139332184c34846319086081c108820f038a1a4c30c864d0b42) (ReplayFast.packedGroup 6 0xcc29c82e509c604a427a890f0a3e18fc12d827d04fe24344618fa107cd147e7378e5d03be346227ac1eb09c700cc1728523025604b629c86b103d2513431f412b8006001c04d8423014904a60f582ab025213d4019853d000e1a049f582e50cee020c29c800327e2148c203812b025a1074212842726923e7435884e30c7e096c13e827f1f420f9c416926f25ed04b624886b509ea261c44488f909c604fc16e81ef025a02044bc412b8556124435a8129006614f4003868127d610ec17280830a72000c9f884e11d3a18fc0f7825b04fa09fc4868fa107ce21ec4599143113504a634082e50cee020c01984070556001c44889b3136a04fc27e86b509221c144c084ed0a3e1e3436487d3267a24a415d829b020604ac094884305ba0b6c03c827b21ca23c2382c68100660b9420e842704161c12439c0550eff006c5b844e589ca13844354705931a43744d745658aca1e220f3c4fd09f6222a041c0330556020c928843b0d02188c0f382591c4911ae29e841d084217320f3c25f0006001c441893103ce24e49c2842311e2202404d81ed80f6340a0f3c88305ae07b4681808103cd07b644184fd0006001c03c96a5025e24cc382848f06661dfc23540838c4614e4001803327e20aac72a82590105079e03e88f110120bbc0f640839caa097c00180071cce39fc0418933066624e49c2842311e2026c0ef8d108107220c00180072d4a10b420f8d11101201f449c4033800614e448d803301060d3c0f387cf8efa592472a8259126612b41968e7f1cee0d5c5df80e71b391df629c84b30c7e592474e46e98c3e039c9a541e78a5a141421d8e550a5a1a84184891b04b2249a041c0330006246c003853d0a7212c44ad958f0a5a271c35085050d4a2ba410580a50106220c49c88f10102249cb2140839caa09644b54033800614e40198083069e0dc4ac740838dd2246c01980df0ac20aac29c891f0b0e1df40f384910105079e3be86e90066247c48d80df0556079c72a8e5124961d0c95141e784b221cc743924b270a0784487408382ea18941368e6f1cba3a1c32382570aae1f3c38086f11056211427e8333025e079c0ef80828efb1ba401985611236053c41e89470efa10ec21b86751472252422593bf049e245430387ae8efb246c41e86e9128e09e41558493110613f448f8933006614e42c38581042e037c0a78e55124e14843be8939270a23c4358840305ba0bfc03c8197025e00549608704924f14b44e38926923f1ba448d803301be1584334895b123e19d434085050a5a122c2548941107a251c49e8949126209e415684e9129b18143e8494192aa395248fc91b0066037c4ad80070a7a250457483a7095252641c183ab1caa053c3f58231123e390a4a0ce5512d609644a092a3129925ae5b08e9292ab096474e494d9caa053c49c89270a5a12a4a4c83830fd608c47218e8b1cfe39dc5df83932269249e00180070d4a082c47880a52d91082e001800704151ba648d803301be0aac00180070a720534374958f0a5a271c28286a508763954184825912721df4499949b1286175c478820b83d207ac105809c8efb0ccc73f46e9829a053c25586570dd1037e29c86a1291e18fa019c91b029e14e4019814d01be1a84296864d2b421ba621b8645a986367206fc14d000614e4865964b0cca0d3c2558e55065a037c236c003029e55f206fc14f03360f9c45188ab05a6096496f83571cf500ce155891b029e249c019819b114621ec461882d05b6124413690e90dd2037a019c0331caa49447124033802a249c29c891b0c7e0aac001814f129a00cc7518955069e00f401c8e87042a066413282830efa124c07091490fb211b444a864511011df6422833306aa212c73d8da50a1e5992236c4fd09260384374877d08d9255629c891b0c7e00cc4ad8e9c83cf04bc9d2807d106a4e144254033802a249c29c891b0c7e0aac4aa8259110620f44a388a309fa124c13c80e10066461c0f3495b887631d451c49559236249c4a68003029e00f401c821503320a0c12c883d128e24cc48a82370f5e1594b068942929b005429c863f0556053c7248e4504b2220c41e8947114613f4249827901c2190c3748e470e02079c10a81990506186c72186750875079e4418003000e20249d288f105de4e14104809d03cd249e29c891b0c7e0aac001814f02ea0f9c01b803d124e25347248e4504b2251c2b3894304324e524a6c17500060f9c01e80150a7218fc0a7817b02ee3a8c12c883d128e124c07091490fb219243018237122a093c4a68c751d2d25361f38175000614e4ac7966116863a5a493c9270a5a577472a492798ea395248dc0030a72551c1858265029a09f413d827f04be188c350852d124e31d401e85870be60f9c48d49278a7225344938586929b000c2f9891b07ce00f4493c4a90fd50f9e493851502f20f9a4a2c14f10ae215441a85671e6607847924927829e145471c817f1c89246e416889f11861bc493784a901b2187c5ac88b69227053c309490d8a72161c215932c91c7053c471817f030234c2482c003000e02ec04d48e3829e34ec0bc8d4a911f000c003888e8fdb1fb40f4488f8172026a3f6c0c10006001c0f582092d4a00ea155c7ed12aa238c15586a304b6223a471c7ed12aa097c447c227127d21ce72682591cdd210e0a782c50492)))) (q (q (ReplayFast.packedGroup 6 0x53c8ac81d3116a013c3c28f9c8d1b0bc400180070a7a1a322dfc88f00660bc400180070a7a16fc346c46b0b9a173c21491590e0916fe003868d0d0214e4379863f111e00cc178800327e219a443a841d084a10a42df4897829e074c44b899490eb10ec0a68007243a01d449388751022260c4c3886b27be16cc8048cd690eb05340038075124e14f49f5853900064fc443a897d03de01e404c898d10be21e40fe85b700aa0adc20a498da012263447488ed040a16c415c8414931b07f42db82b5196e329420a917e92fb05340038075124e14f49f5814f086225f4459885b113222f41c99009192125f60a68003000e053c2bf819904121c12493c42d0846249a346c5390de618fc447803305e2000c9f880070a7a19a4342868d085a107c21296c50b9a01c44b384990ffa123c41344998a7a17340a781d30932217c4368929991e015449444998a7a17340a781d3201212644adc8ed12b6265224cc53d0b9a053c0e9849900f207ac99f88db00fe231a4b3c53d0b9a053c003807103a620444bc886b27be40244adcc8f12530f8c6484499829e074c80484990572263448dc1fd0b6e1052413c14f03a62084401882710161fe440081a30b62483a346c033123614e400193f10de614f4342892900f211ac0a780070846107403881d30c7e223c17884070cd2212c4ad897d002a0bdc3468875904e1fe499f88008d1b126400a814d0a4e101c0a788750332199c0f88603015a1b7c3f390a5021e28cc346887890eb126400a856103260c441528967131a015437d916310e92636474898b10bd259e24c85b712ce23a44c5d00926250bde17b881092fb19a40a7800700e2074c29c863f029a066c9f38197108e589c0f390b30e7a2c944b585b7048925ae40080191061256e211841d000614e42c2803b091a1462494d38d09a607ba48dc5390de618fc0a6888f006614f448d84290b9a249e493939e805f053c10a802f032d249e29c800327e2053c05d80b9016a43640e987be923700cc00380030a724fc4178888f0b7f246c38244fb91a613ec2df491f829e217c5438c8e923714f40f481eb22b2082493085cf0f7d225e0a789ad11da0ccc4bb488f80660bc40018007084210bc1068704909714f429c88d312c621a499f8976903b053c00d82032daa30545b896bb182630b45fb8c1d037a0ee42ec47fb829e15acb6a87ed985a06dc60047bf829e22ec44c88b3066622aa3c6c8b7118a216c221889e841b08340f4470f85e2000c003830b03d21c1604f939e8de700cc291957e8d934e7c019468f8006053c34746c381ee1a12347c2890072066a2f1c8e90b6223b228fc14f103a200440a880d06670ccc64744fd87ce1ff227ac7f90f0a209a155c809100e087440541ed83da2382122c937129e087448e41ed91d2239446b88dd0d6e138436141e7925e2474465933f10c504a612b940c81074ecc27890908067000c29c80330a4e4fc40418129029a079c3328e8703da04ac68c851f10fe0914210842f0bc5091672e814f1c9214e412283dd083a107c21192a9277a161438791f6848b0fac47d41ed8a46516a0f3c129029a14e4001803327e20aac35186350d92079c12281ed091f08240f441ed8846107c20e8407000e14f4334812b03de4faca9286750d0217340f688931112225c2d88e3283db1a3c0f6848f0de623ca247c4fd027e340c03d88f511f2244424782ad09e907b60f6890a8d1f13f409f8811101a209c405848f055a208427ac4ed0d6e16c4965868e848b082c0958245111623ec4c786b703f213d440a86f380f614ee68481e11a0d13d649c88fb05b204fc0a780a7042a1d240cb8311091e005401782a5109650841359150848b082c0958407029e0914237842d042a065c0cc8015005e158427a808111e223d441a848f06c61bcca1044f590fe175c449446f8f1a21fc03f87fa848b001c29e8d0d1a0e0ccc1f196c91a1e23d421283a483cf00cc29c800327e204a435186350d920aac003853d029e14ec3f6888f03ce00ec20f84250702246c1d284f50e0a0914237878d1a0a05ec689478d810201f4401446f9ca60f946834245902a23ec566807b1a0d079e0948033055614e400193f10c6a1a8c364853b1f424ccc3f6814d0106149c29e814f085a10a421180c1017e16140f383110cce1a5412286030b9a18840e980cf116a050423787052baa1e341999429159a054c71c478d8a7a14e44bb8963213a234a382c14f1ca238fc0bd8e8088df22ac45f88b3115e1adc24c846e8a7714e49f38705085a10a4211858506560f9c455853b11651c1600180070a7a1e34b52841f084a07ac1d2891b0f7e1c1400b8bdd102a175c41047bf877a1efc683491b83d6224645f88b30bae226a3c6c5390b0a1bac41687fd1156147400c841d17822eec1958d488d93001c29e8421084e10bc215820b074a1b249f3857b0a3a1974382cbb517762ef41f18acc8a3b1474416457b829a053c2bd46c9885e0534001814f09c645f4b65457b8af65b2a27ac0070a7a220c43f816709ea10b420f84250ff6222c1d28b5489eb224c7268539110e16142b481e31a95138e001842f085600ea094c0330a4604a409582ef025904a60f581290106138c12f851f11e2089c47944e3825200cc29c86a30c7e096c13e827b04fe24347d083e7114e088c44f41298106) (q (ReplayFast.packedGroup 6 0x1c03788cb10c6227c495892f100e01442d987ee8e1f256c13d80d5124e053c182830b03a2053417f812d006619a4a7f870f273e23240f485f1268e4cb430d814f12ce0f5c05887231c2a2c944be8181113125f639e815321e9259e996861b03ce1cf470a85b7130a260c2b388ae92b700cc28982ff029a14e44a2c63f0d61249e493803292532a0c48a49278a72053413e863f05fe5952470c1b7076217622edc5510bb5223e0a795b890eb0c1c0f4477f829e0bf4a9446fd8efe1bf446b486d8a7a5642428c86d102a014c4bc41ed8006107c01c853d0ba2001c039814f0336196432e81ed17d22de49128c2c8cb3000c20f84230076196441647fb82f61bc2379c9930ace263a378c1b51025123e176848e8c6b18d44db856912e918d62b3856b12e104b6019812d2ae10cce13c86f08503053c32e81ed07c62fc4609817b17c507b60a78c1d175a2fca096c2810de607b431a888f00660bc429c800327e2148c003853d0cd2494407c85bf27d60b34364807904b604b4a26827d04f609fc996833310a21fec4168831128a054c41c485184fe09f47d08635265a16fc166814f2c6207440278067022a16a4387841f12261ff445f926f22c51fee13f827d1f4218d499682cd0c46001c29e80a70e1e107420f80730ba20cac34f86030cb219743fd956912e9196620e86590a311fee32e881d2ad22092053d32d0a7a029c216842908461d2419585d1132622cc46d87f9803a1fea199c27f04fa18d413d82f30c4614e400193f10a4e14f40a783dd0e1e10b421480b50656048c0e780d90ba211743df86030666050c6e487f88667053c4288845066620c2246c8c30ffa20b445788bd093e1232419c425033a0f623fcd5691356264c4c289b3092612fa24cc003000e20ca140c6f303da18d4129888f0a72000c9f88033000e14f4334828110ea1fe49a4890d0b020e0413e87d5083e0ddc92a83a5013e17440d0938d1192259c24c85b70dfa0a444138ca5196e33242ab833c9193001c49347f98ff20a040f6803305e2238420e88c8924f19d433b810691c30bc4470832a923722fc2da88988ff30a040f6803305e21fe4470c41f11931c3c12d46fd8efe1bf442f48279ae635941d98c4a893314f400383a512ce126441347f980661fe492895708ff30a040f6803305e2149c3fc845d2c6e000c0a780db28be00e40cd89130ffa22ac44f882d00322c923fcc6f303da18d401982f1000e1fe430d86750cee041cb0547f983da1fe40194875850200cc17880030a46001c037807122b21074833813c89f7181c3c2428180660bc42918281016a04f2140c6f303da18d427d86750066223c3fc84290a7a173429c842d0b020cac21182f1029e074c14092512c151fe6178963689f7223c37981ed0c6a14e4216858108520cac211800327e2001c29e814f0cd210ec27d85cd0d0a487403a891f112e0ae41408add2c4e020e3018082850314e400193f10a4e186c22e80db28be0a047d0827d08d90a060a7819b050113ee01980070cee041cab8428192261efa0f6c03305e2148c00384fb0cea19dc0f682808eff1fe4028877e8ff31fe402a886a908f489c0da81b718b90e4e27b80af048a1b741c984e12a0d12360a284be80db053c03641ed83da1b221c4c94312b2087449541ed8a721bcc31f814d00660bc427d82cd062207c433a843b029e2d0433b888f0006101c0038079017621d40f681232666013c3f3869f108e0e2420e8425013e00e410484fd028a02ac362861311690e2605d807903e2053429c800327e2101c0038073227e45641078ad90712027c27e848d028a02b436283e7116b22fc45188a7113e1adca2147e78a7a0f3c5608b2683db223c29c86f30c7e13ec33a843b059a053401982f1062202ec43a814f1682149c06c90ad03da180c3f34875829a149c308931111921a7c58d8377079610c20f6c5390de618fc0a6803305e213ec16683110176223cab881150a4e42b406781ed0fcf199c1c081930b0907b60a785390de618fc27d8b410cee0aac0a2853d000e19d49f5888f080e01940e987e7065a0f640f6824500aa21ce6468c708fcf053c0e981450a7a001c9f5853900064fc4203841f084a408c0f6892904891d9689f8811101a1d9440c46c386ae05e47b744fb80660bc429184fb0d1b04e42dfc53d01f21b0a28fcfeb06ae30b227dc5390de618fc4478033000e053c33485bf0d1a13ec28f81d300e202d49cf451f8cd200cc379888f0a7218fc2df84fb0d1a05d400380750a3e107c21185850fce178c804877f8dfa20422f1c00302ea00ec29c8585029e1fbc2db8a850efe20422dbc5b70bc51fbe0a78ca5192e05e45bd47e7800605d401d800700ea053c3fc885f10d621cc434451f8cd200cc379888f0a7218fc2df84fb000e01d4346800327e214f40a783a50a3e10b44b387e70ff2217c4368879191e015415b8c9107ca246a3f3c53d000e0e944b38075029e1bf44ad853d000e0e944b38669267e14f400383a512ce01d4334849910011bf680480571001147e33480330a721bcc31f814d111e16fc27d800327e21a340038075112e247c29381750b0a199c30182b9010513ee3468175029a14e400193f10a4e001c20e842508521614333860310ea01bc28f891f112e1acc27893b30fde1f9c37e917711c213ec46d487585e2) (ReplayFast.packedGroup 6 0x1f5c29684b5000614e41a780830066246c098808f04b600e492a849101be193423188392dae227a248c003006614e41a784908d93000c29c812d0fae14b4258834f0d91118e06b814f164a184c3e5885b09d6118a06ec0dd24a204b43eb852d06c6000c0a785390f1a0d3c9ce837106e612c425780d703361f3c30f8cab092d1f3e0a7883e8f1b037409687d70a5a1e3425787ce907f093c12486950c311f3e3df80330923246c09884908f1b0d8c01980dd123604c412d80070106023c037812d0fae14b4001814f0a721f3c41f8039116a1efc06f95a107f61934464819b065a549412783db0b52110cb6b878c9237020c3eb812d000e0ff4269964e918320a441880510fe922d63eb957f006520fe06e812d0fae14b41b18007029e035406b84ab08b21efc12585c305fa465c08347cf825a1f5c29686c989661b243dfc3630a7220fa364c12d0fae14b41b1803304ba1f3a06ec12d0fae14b41b180330a720bc406e84b30d91037609687d70a5a0374257803305e21bb61b185390d93096c4a244fd828a1bb206ec03305e20d8c44b85bf010604b43eb852d029e1b2412d84fd096a2d0406e44fd85e214e4ad086b081bb00cc178836304b604b43eb852d0a7e12d406c8123262a13f43df80dc89fb00cc178836304b60c4409687d7029e13f40cd87bf81be1ac2376c1430fe913f604780990435020e09687d70a5a0d8c0198003029e14e41a894ff0d9201e4098825b123612cc25784ab065a020c18881f1124e1ac406f864d08da530c127819b0f7e03dc2df8123030e013c05986ed204613f48b08281028a1b1445a47bf825a1f5c296891b09660d8c25580330d9204c404183110d6212bc12d80df08da249c19694ff0a7a232493087bf1182174a041c12d0fae14b448d84af09560cb425980330d9204c41b194ff0a72053c18388971192035c04193ef123e0f4c0e983bb262a43644ad85850c26118a4adc30706c61b2409687d70a5a246c04194ff006604c444b88c92336247e25784ab065a12cc00180070a7a2b0446085cd0af600f4065916c810704b43eb852d123612ac2598033112e035c4648297029e020c1678065049d225e16685be810753fc09687d70a5a246c25784ab065a0f4c14b82a5096614e40018351000e053c33488c901ae01d41678897123e020c12749278006001c1088207013d1efe0a7819b01ae14e4001835124c2184c3df491b8a7200cc364813106c6096c31f8490920726f43c2887691cf1164032485583ca078c726460983d621544c988fb0c12379c0f18cfc90ab053c3e18725829e0fac1f194511a6d1bde0f586f70e49206644f931f0e791f5e289803286c704b401983630fae12c44b347d786c604b401987d7103203ac4b34819829a0a2429c85870a2614b407489128faf000c29c834f0fae05341b1827f0c7e0a2409680331146230c45d8625103214b4288813329fe239c4594819851222ec13f88a3029a230c312877c8fd71fac28dc65d0ffa146c41647eb8a72161c0a78b25125a227c48c856b17a90d8e1b187d780660bfcb0547d1925a20e449789230fbe218a1b1c36304f6256a3e5c84d116e005c40c449781b2053c4968839113e232c49188632d220ad424b478b829e184c46188b70ffa216c304805118bd0d8e1b1812d0066144c29684a924a21faa392c78b11dd1bde996814f1b8e37846ea8e1528a205ec0ef889a888720e4426882908862162231c82d1176227c37b885a86c7053449385390b0e000c01e925106c60c2c09680330a2614b425a895b04f617cc38787251192118cb5880cb07ce1d8e29c8587000600f40a7882d113e22ac93787fd00322c8a231c46326524802392c14d0e1e0c14185853f0a7a14e42df85cf0b9a0354ab683d108c51c3e349861a892359540194363861604b42f88362881b50dc72a43638e1e0c1401983630d3e16fcab843638e1e0d8c0a682830c3e0c140968033029e14e4289939f0a5a196c25481230b024c540cd4363829a0bfc019853906c609ec31f965486c705349968603029e0c1418581d10006187c3e8897d007a246c31a87cb029a09943928491081a19244d38971131e21543eb801d08161d8c1b144918922126c4b647258a72000c1a889ab12ea215c925801d1825103620689651242236c67281530e49103613286490fae1d8c18582ff081a175c0f488f5120620d400e8362923722cc48d88be92fb04b401984a912cf144c296491b86160bfc2eb81e911351f460a6861f265a1c3c0a78305061607440968033000614e4288852d157e122c32d844b273a12a4091803d12ce013c37687d1105a226444f88ab0ffa07fc9b447d1800600f4996865d18464cb494d8c1524f91c3e387895b04f6249c185812d006619a448d92570a2214b44be84a9060a1a7c24580d5029e0c2c0e8814d04ca2644465892d10c6227c497892312560ad42b387d09323053499683050d3e053c18581d100061cf498f86132ace00da2d9c855106216cc42c497d860a1a7c288852d091603540a7830b03a205340018539007a161c2fa894d12ce1c8c32e8b2492cf023c9fe494d829a0994461889f10b62314937931f2c1d246e019870f0a22256c13d814d05fe186c464813890df246c457470f85fe00cc387960a8fa313ac4a644f1829a099443789a3134213c430387d08e47))) (q (ReplayFast.packedGroup 6 0xbc437b4129905a04b4461411d80a6005c019850d0b7e04a408e81770c3504ee171836329590476019850d094214b42df853d023a04ec34282f106c504ee25086e2823b00cc250853d023a52b42328685160e0caa094c003007200cc0a780d90c42047c1838305032e3cb43f540538006005c01c84b500661434003814f0a72014c027807100de04a406a813b093e188412282130b92109c0e891e90a5a0c1425292550b0d091606a86eb03e2083c122449f806614e4250852d079a109ca53861b082f053492a86330b0a199209dc129000e014c0378071009e005c25a80330a1a053c8c882cb0b961dfc0e881f1041e0914577841d124e232409d42458a72161406a80030072053c309882d114622fc45587fd141609ac20b92e68253001c029806f00e2005c0a781290d0e2d042e5924f23e609145b14129806614344148129103e1284296880d273d04b624f812c903f053c40f48298066143429e814f16ae1a149c6880d0a5a2b7c252881f81ae1864127480d829e0f3c20e892729911b8e21980a30dc611723fac1b517d11fce00180070842083404f47d78842109c1d246eb800600e40a785390f76160437587cb83360a3a3ddc14f0a7205342528a770ccd1e4e319934080a70bc402986f7a80200ca375c0030072053c29c80dd0b0e1b22246c0d50a5a1074235876310da123217cc0330a7a1a4c03290c90b9e1284b60405385f2014a246c14d000600e429c8667091a464492a8584891b000c01c814f11a6232c4b58b2485f300cc15cc50d02ef0bc4a08412980660534286814f091a092417e941080a7000c00b8039096a14fc0a785390cd205dc375812901ba066c10b830505061584ab680d50572014c4ba8845126621a440680510f5e3152029c4b5002e19a40bb86eb0252000c01c80dd0506053c0cd85610a7e085c29c83052ada0ae437b8857104a014c49681fd05f11bde25a8003002e00e433481770dd604a406e82650506053c0cd85610a7e085c29c83052ada0ae43c980d50f76230441c88c90dee181c42c47bb829e1ebc7268c55036a36fa3d7c25906651e4e41e88090fe6219227ec25922950ae606a80030072053c47588d3119620c44b58b9b046e1eba094c003007213f40a788c3114622ac41687fd10b61ad413c8019083204a444c82b903a504a615a81fd00a202bc0948b72857316a48c885c9118a22bc27682b923421e4a029c14f104a21dc0298051130a473c47546eb8006005c01c853902ea161c37541778006005c01c84b5029e14e42c0878d0b521efc32e86350f0a2fdc6008be902ee06d43fa87d7233a1f2c3dd8857107a1f4c12c94488faf2fdc25a893311a6059c3eb88f48feb2fdc25a894311d2059c48587d785e245623e5c49d224246723dfc0030072053c29c85810336228c455882d0ffa49bc45f91150f824524a97478d800600e40a785390b02066c0e9878d115620b444c87fd24de216c00c805116f11e360a781d30a72160400180390cba1e1431a8bf7180230b40dd88cd17d206ec3c5c221242d1e160a78b708ec7000c01c814f0a7216040cd853f0a7a173443685d10d2e55b4b1380d50d93184c3b144f5a566036444b8122897f07e41028802891b053401987851e59091630b80d68273053c6258c97194a337c6608cc907d61cc200bc0330a1a128c29684250856101c4f28003000e14f40a785390cd21b2418081f1060e0c2c09c813d00f2027c493848f0ba20914124824b0c065794b61848306ca0dbc31190ad0f0a0bcc00b80f90cea1bf427a86f7120602ac9d793a0802f13f400380730a7a0e94246878b002e125c41287f5103e205424f84be802f23ac418801710011e2e4c288491022005e00b95688f0b053c30a8b410b7e035a122c0330a1a1b241809411000e00cc28684a30a5a109436489e5060204f44938073085614f42e88003013e123c09c830b060e101c1228015152a0dbc8b7848124f2114c892869f061b1bf417b85b718e10916019850d094614b421582f3000e109436489e5060204f449380730a7a1744001809f091e04e41858307074a12d433490ad0f0a091418680f90b7e048c246869f01b20aac22d8497287e232a24bc055191a1fba186c033094642b4296890d000e109403989e5000614e408390b309a25b0c2418365061a55245af878b092d1e1601984a30d920c2c85689e50a1a0c0409e80070006027c247852d121a10ac17984250272053c33480ff01ee1234859861289f7261443584fb130d123624688b28def21643c288288ddb033c07746c98066279400180070e0a1b1e17681e8896b4e6c0194491800e10a403783d888c7000c29c83f106990dce29c8587094211d4239861f122601b444f436385360afc15d80d4825b09e436393a081bf053c591823706ae3fb206ec14f0a7243640cd82170b01020e00a801d0032227c403821521b101b60a7819b164a1f0c0a78dc72d2238541ac88aa806700ccab8812d0fae14b401980030a72020c06e80df0b7e01b4178952507f61ac41a784af0f7d037e231812d0fae14b406f84a9095e0d8c06e814f0d92035c9f7861f01064944201840106e20dcca92819b2c261bda231c12d0fae14b406f84af006604c437640df825a1f5c2968033000614e41a780df09561efc48d81310d61037e1b180dd029e1b2406b93ef025a) (q (ReplayFast.packedGroup 6 0x146c5cc40bb8066142c29f8539029e074c29e85cd059655b418580bb10da00cc09d852d15de129425384a30ec605dea6181228277053c0e9886d0a7e14e429e85cd059655b4b13820f06160c0400b800327da001c05d809b0356149c09d95b1024205dc1358281051e09bc42a880284df005c23785a900660a9c16b807b10c223bc48588fb056209bc4f290a30ad223d2153c0170066220444589e5091a0874a398882851f2214405807b11e50a060a78d1f16fe05e468e426b90f61ff444d88af117e227c453885b00f60a9c8bc41778a4e005c0018007013600cc29e803b06de27941c083a50cce05dc43d87fd116601f46934177800e005c001809b02ee079e237885511f505de29e8007074a349c3798851189104ee0a781d30a7a037c2e6412991c62e3a088c52706de120206fc017000e19dc33a8108811b074c05d85cc80a714b42538052802f005c9cf4053818e031410a8a94802f00cc029808d002e19dc33a80df222255c2053c3bd014d005e04680330a1a014c178926d094e128400b808f000e14f408880d70b7e04ec03485750d090446019805301bf1434178926d1b390236019850d00a6128c25384a50942122c29380170006053c29c808d0c32037c9fc962b03a60844b188015152a0c1416185a901ae06642b085810fa24d5c1dd8443022221e443b86071b45037e01980530942129404686190a1a0bc493684a30a4e29942538017011e001c29e814f01be0c14a61824f09ea0b3c6f08681075258b42e9884727be234c46e88eb2826232a06fc03300a61284252808d0a1a0bc493684a7091612d433480df01ae207c0948831119a23b4475885f119609ac3038dd504b21fa2094c03300a61284251850d0a4e2994178926d011a129c06f80d71bc2005c047853d029e211c2e9962d29fe55c206fc5bf024102ee0a782cb2c55023605d80170066014c251850d011e0bc493684a7094a1284001814f0a7202343e782c729860c443018215016e120c2c3862307ce04a2046c03300a6129c250808c8177005c01980530a1a149c25384a100060c2c0658a950506023627a88c92ae1014e00b80330a1a14b4216808d08c602e405a80bb00a5029e41b8e4c80a7053c00b80330a1a14b4216842f0a720bc4a088581033612d4240957124f2134402980a70dda0a0414740a7829e0c14b15842d085e14e42c0819b08520cac01986691192212c053913103ce186c0bb86350406037cb6a41779186126c4a640a7885e10a429e85d1029e10b429c858103360cac0bb80a7048a216c45780571131091629c85810c6a147c10140a7829e10b421785390b02066c21485b30b6e573c05385d7130505de0a785390b02066c08e85b3263e00743c2411d829e14e42c0819b0fde49bc66f4053800e0c4451b8897020d005e019850d0006001c29e814f0cd2005c02984a70a5a101c08e8177273e01e4231848105e255c493c87a70fe6091404f841d05720a24b2b819b03324494af28015041e01c446482f70ba21bf40f385b709f7325c11b8ce285731e9c01984a70a7e000c003853d0a7219a401d90ad0dda0c2c1828071119255b42e984090e461bf44258f8509f6178c4c687fc848b000c363848f06163eda0bbc11d0066143402984a70a5a005c00180070a7216044868421091e1c1208ec03300a6129c00b850d05e217d4319848680a700cc2868053023a0a040bb824485030b140a780d3023e093c30b85be848b0bc4019850d2256005c19680030072053c08e865f0336146c019850d000e14f4122852d09fa17d415c8427084217a41d2828112c917d6286852d08c604f22f4c0330a1a14b400b80030072053c0cd851b096a001c29e8539084e10841d2834d01c62fdc140820d159913f619680330a1a14b40a7819b096a000c003853d0a7222ac45b8a0b09fa109c21083a5115e0d34459831d18120f8c6034245802e0cb40018039029e047432f819b0a3609142f486190d0e17d232fc5392bae57b22fac5e90916149c029811d058a08c40018017007212d40a785f5049219742f6863509f919760a78c0117d23034616859329762de408a8bd489fb053c0cd882d1146230c937827909f917d60018039029e066c24585270616099432d85f5122620b445188c324de13f627e8bf68bd3014c08e80330a1a4a543464245802e014c08e82c5000600e425a814f0b520194b13824b2bae09143df865d057318d461142458a4e17ca096c00723221714039411d80a6005c25a80330a1a0474166812d05e2091406c84f50572187c34f952b0bd2197c29645e9800600e429c87e70bd20a3c37bc5810d1d197e286957f05e2000c01c852706e611d4247813d2546419a122c05305e204741668017096a00cc2868aef048a1a7c32f86eb829a3cb232fc5a9000600e40a785390bd216043df865d0c6a2c8c32f892c8bd3053c2f485e50f960c4232fc0030072053c29c85810f7e197432f8b2317ee1ebc48a42458066001c29e8053025a03e4575850d023a2bbc25080f7059a000c00b84b5029e14e43498611048a048c0e995e51066127c21086e3869a120224fc0030072053c29c85810862066c32c863503d9091616680030072001c0a78539022a127c039841d26920d340cd90230502091224fc0030072053c29c919103a216041078613048b228c3a0889e825b) (ReplayFast.packedGroup 6 0x844001814f0a720e2c064842307860d3413b88f511f6590c156889b0b0a04a40bf80e2855b053c29c819b24aa05342c042778a72000c1a682b304ee0ab41ab8d4303c23542156cd4503c2354a13bc9710bae259203dc0a3002e00cc00180070a7201ec29385210942129425384a3007209dc0ec809b055a161c2c0865f041e49541be85f101b20c14038811f2a5610040f3853a85672e140f08b82855b000c00381d90136053c0cd8823051e21541ff4277800600cc03d84a3094e00e429384a50942122c051804f029e14e413b820f03364954879858105fe46442f8820d122216a440188f511fe20d44778019082109de13b82ab85de4562147c63524dd09de28d880311ea243c41a889b0402106413b9122822323d4487856b113502ee69981e11a6101ee01980bb232201ec29c811113ca16040a782cb0b0a083c0e886930dd504de6ae81e11a9d044603d80bb232200cc29c850b0a5a044421885810b961dfca084111800e00cc05d850b0a5a19dc00b8003013a07ac0f3807b05964644051804f0702109409b82ff2732044209bc0330a1649549968f2d282221b43bf4111870215840a7830b029a074448685a921e60e248b182aa80f702ec16591910146013c00b80330006001c0a7866900f6083c0cd819904fa074400a82ff0d1e0a0c2e589e5013a511c28586770cea14b420383890556219c25f8393204501ee05d82cb2322028c019814f00f604dc17f877f0d2642fc08889e505de000c01d82ff0cce005c003809b04d619dc1758855051e23c410e88ee826f456405d919100f604dc05182cb0223005c1538003007600dc01980070a1619d406f852d084a01c408f8111019e10e209bc0030066279401d8136850304a46008bf70b321544137c33f0456485a09bc0330a1214b420389e5002e000c003809b0a7a19d4358941115ce188c13581ef10aa0cc4485880311ea243c00d8277093644a203dc0bb05964644051804f029e1ff403d8207026e074203dc8bf0836081400b887b113601ec05586dd0e0219d445e84f9274504de05d9191117e1ff400b887b0146013c0198003000e16a40e28693026e226c8ac81eb05fe01e404e866722c627949374137917e1ff4001807b22c6175c45989e500761eec93740bb8146013c00b8003000e053c334813b0a5a02ec21394cd084210ac038809d059207442d485e503d604dc13782ff0d1e4e541538805118a22bc46188ab11660a04359849b12ad0a9e0038003013a07ac0a781e711c604a45c0817b17050a0643d87fd1136231445788a703ee01ec156841484df02ec0518007027614b42138071059204dc00b8003084202740a794cd03a207ac2f285a9085614e41a6804f006614f43348ac1108606649ca82e50d461a148ca84d104de21ec3fe889b118a22bc44f81f700f60acc20a426f800e000c04e81eb03ce0a0209bc13b0a5a053c0518007084e53340e885e5006605343198136817704ec29680a3002e00cc001800701761dfc153826f083a0274a239411083a053c9a48417041e1a3c0cc42a7814604ec05d877f0a5a101c02780170066001c0a7866900e20b240e881f10616083c103941110860ae4001800701364cb430d848d096a13b41538985123a159c26b44ed85e6224c4db8821125626e409f82dd04ee02ac159940c854f186c153892f125a16c42b38d82854f135c2b38825054e26f226bc14f1a7608dc6c244b591de242c4888803054e23e2246c1e710aa2794477890b122223e448788f50c6a13b42d8910e857321ec3fe889b118a22bc45f889f00f60a9e15985b1082902ee29e8ad70b99028e05d826f0066000c05182b91f26522415342b9814602ec0a781d30b9609bc09d80170066000c003853d091a107415c839b0d0a0b9435891590136120a051c14f03a602ec2e5853d23f2430c0518684891b001c00b8003013a07ac05d814f03a609bc2e480330a72161420b814d0f2509be01984a304dd120e20e846f8806110e23a852c882f000c01d932d000e026c0f3826b11210bde45f85d711650ae653283d4814700cc0a781d3017604ec051963106021ac431e9411002e000c164962b000e081c04d90d1041e172438184d315265844001803b265a001c04d9023071211bc2eb889b04d718d4094413b8a1600ca051c13b04d6000c05d814f03a6172c13782a7057200ec00b80070a5a0f040519205060256c434081028147005c01980070a7a1a1408080a301b603ba15cc14f03a602ec2e585c9006614f429c828923f2083c3bc81cf03320bf4a088580854f053c0e980bb0b9614f41088429240a2fe2135c0bb029e074c2e5813b04de000c29e80d504d600e401e842923f22fe2135c0bb029e074c13785c9006614e47c984170e1e09aa137c631006509ae0a785390b0209aa09dc14f03a602ec2e480330a72149c25084a5094e128c03280db0b0204ec9fc826b83361b2209dc003029e11b401c83052c5502ee0a781d30b5206ac01980030a7a02ec8c882131e8a4814b1882fd060a0b0c3bc868522b204ec21793350a5a2b7ca08931d094e128c0328a9508da1ac40ba856108e61f449a382371bc2204c6ec413b8a7a1a143bc80170066000c003809b02760e94235852d080611d4358413b802e001c080803309ae028c0328f2d0d62036c00184730a5a45bc215803901ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc284841d0a5a129425089e500f6001c29e814f0a7201bc10a816b05fe0c1414d81850162066c2c085f128fa0f2434283fb14c223da0c2c0330a12120c358416b842a10740a7853901ba0664058858126de2d3c2f8947d297104de25084a7029e035c12784a5000614e454a858706e6184ca7788a28147005c051812f85de082a061c42f2d31028e03d80170006001c05280a3018604dc463887f11f623c440182db09fe103c0fe812f0e0e1b14055821f036a342209bc0a3002e0ada089c2c5111d030e051818529fe001c00b8003014a01ec019866901860424080813b096e04dc08980ba826f1044001814f11e223cc10e88ef049e589c162824b0506575c066814d152a226cb06826a822714e40018411069a522c09b81fb0bf6044c0b596431a8e35142a7906482d7522c0b5816725f9044e44188cd127224c427f82a903460a52061c007002e000c052818501460a5c0618265029a07fc089888f0a7607c215bc0070006029429d41f1800e005c00180a5043e01ec463887f11f623c40f8890f106a13fc35a94090366342210fc14f1a0907fe1488007002e000c052818529fe028ca45814f03fe34cc69f94c5017617ec82241ff818605340518185000e005c00180a500f607ec463887f11f623c40f8890f12fe0abc27f86b50512502441a41fb846e04da089c01700f623bc4908881122a232c496813f05b613fc0f986b527461c0439f82b70cee24ba061c0a3030a001c00b8003014a01ec2e18a37042a08640618137017608dc49585d7124102ee0a780ba8187231c43f88fb11e223bc44d890b027e0b6c27f8267055e527c9fa40a3802e044c0f38185000e000c052814f03f60a4410e81010146093cb1382c5111e092c08a82832206030a0fdc18510aa087a0f8c07b118e07c40fd81ff146e226c485838b032a583210fc01711f6079ca7f8033000614e41f583e9027610441a68fdd1f1a3dac2fd91b2830b001c00b8003014a00cc0a78539030a04ec10f839303ce044c217838b0432104429685f3094212942538587032a530c3e784168727001c00b8003014a340a10fc185043e0e4c00380170006029403d841b091a236c47d81a31a411236179848d112626dc4748943121604fc27f82db04da0aa40f98708891b175c463887f121e23c415481ff027e13fc16d826d0e11106e4ac88f30bae25421c9c6eb0065087e01986eb083614e401981850276005c0f38411022601ec0a78581072608540cc8283043e028a1c9c53900060d3408981e7000e029429e814f0726028c447824f2c4e00f49fe96c32d3621545a1929511ea226cae78244883714e40018033030a04ec00b81e708220d3400380a500f614f40a782fd060e0c1420d82c7058a173c34294110b0206642468429126a129c9fe448d800e053c03a8855118e23ec1f58c8e8837061400b8113082f0e4c0514411894610b4296439390aa0ae610e88f2830b001c00b8003014a01ec019853d029e14e40c2813b05721744172867728220a6c183830505760afc03a8393231e16040cc828f0786028c42a95cf12fe3d3a1e1c4d707fe23ba1c9c00700ea000c05283928573001c00180a5057201d4b04839383ce1bf461e42b9800e0afca56829b02420bfc03985c3085e14b42509480830b00cc2858185000e005c00180a500660ae429684a109460cb41e985a90a72000c01984a3069a128425384a500f614f417289090cee0a6c1b184730b9e0c1c15d82bf0be615846fb87d10e4a18244c442b9829e10a4212842705ca504414d9349082e0c1c1828198830b001c29e86810751028e47789210102220203dc03300f6028c251842d12dd044e4418939010223c2051c0a300f6019c03582110066000c0a7832b057202fc0898185072611b401e8305050607441e180d50e1e52fa1e1c00305720e4c01e811308da09f4051807b00ce01ac05f803301ae0a0c0d5801504ca142c296848b078653bc2398d9c8787013c5408937107a245427782b122790e4e051807b057202fc0198389894e25ba0c2c3930065044e051807b057202fc019853902261604252896e82271584051807b057202c405f806b00ce08440d580330a72464409d852d09421294253931d0b0e06540f585f10b522b04089818508ea097ca778388822700cc051807b057202fc09d852d094e12842528067103e1f4498e848b002a01ac027801705ca044a1ddc4b70ee50e264a38a81127a20f43ef89488227207c30f83bb12be0cac0a783890226370c11b8df087132114434941912d1044e84481130dea1be438087d30712223447f898912a6020427f947e87130c741c44393894a0cfe09d852c85730aac051807b00d60cac10881ab0006053c29c833f0716032415c82ad0b0a108c1a6885511ea242c44d96d50ad2080c3618280867f028c03d806700d6084402780170066000c003814f0a7219a409580a50a1214b425084a5094e035c19f83930b0e184c06b832b116e22ac457831d06f90e4e25384a101ae1294245832b029e066c92a90f3055a15848c885f1077616a43e8837d072625d43c4897686fb0df46e8439387764224158811309e21be418e87d3071355ac4c2437d83c2376a19fc06701ae01ac19581ab029e23e447a88ff121e20d418e8dc31ba22e8400e889b277649543d7827d11e10ae6035832b00ce) (ReplayFast.packedGroup 6 0x4ac0ba8007112623a44c1829713ca108c195807303fe208214bc003029e14e44c78081017609ac1a6836d06de066a14ac1d90256000c29c936f084e1094214898f11d20d340f3826584d602ea0d6c07b0a5a04e400b80330006001c29e853915962b9c0d6968b052906b60ec812b000e14f41d28423084201cc4748821130601540bb413980ae01ec00b8033000e14f40d6826515962b9c263852d05f204e43eb890a827314b409580070a7a2b9c46385df052e23ec4f2968b08460fb419588f9100601cc23f85b500aa507409c42978a5a000c003853d0a720f741d28295884a1b8a132c0330a1601ec0d688c700ae005c00185390a5a0be40958265085a10a4217842311f2242c47d834d0b6a0a0614083eb07d23f6a140c14f04d634f2132c12b118e000c0a7853904ca4dbc21288fb03ce0d341358d3707c634d2135c26b1aa606dc6b6426ba94206dc1f18d5484cb200c0d088c702ea001c0a7807311f207fc195837906ee066a0ffc055029e32346258c97194a154438b41ad841207fa0a1c5ff04c504fe09f81431055037e06f93550c0a24b20d1c4a12bb105ae33b88a6826f053c2db873d168604dc6178b29046e0ecc7e94137829e13ea06fc60b26a9015e019939b00ad029e0da831e81470f3c039405780f600cc00180070a7a053c05189e50a1205ac02b807300ea108c29684a1094e029c2009525074e037c06c94c32c4e0a0c9fe40df8066142408f82fd159d029e01980a30a1201ec003816b00ae01cc211852d094e129403a89e5262a029c17e8305058a4cc406e83730d61029e02b803301462794284807b000e05ac03984230a5a129c98a80b301ca129403a814f01be0c4409b824f0cbe0a0c08a93e506c60a3c05386b10c460f9c19988c2830700746114137814601ec003816b00ae01cc0198509084614b425384a100ea03640d1811e81bf015c01980a313ca142403d800702d601cc211852d094e4c5405984a5094201d429e814f0a720bfc12594c301ba047c2c393e50ba2037c08ec3e71031039604881ea80af053c02b80e52c4e07fa072c669006601ec051816b01ca015c08e89e50656142400b80070a7a035406d84a708ba14b4219931b0842174409b86850d3e0bbc43a413785c221d414d411d83d601e49c489e5029e093c37e832b18aa315c62f8c5318b215442cc83af0bf61e7446588071232218c48e87a3056a06dc0d6831d082a183a02bc0e50066028c4f2816b0a1201ec00b8003023a00540c1852d094212942538137263a00e40ba805304ca0cac135837d0502416414a831d00ae234a14ac14f049e24745ac898485034224434426b918e218402b88f884cb54cc62b8c5f0aa216640f085fb0e31060e203842302561bf40bb88c710c2200c47c84ef0df505de42a8c4103c2310a08ec0e502d600cc051850913ca01ec0bb811d026e14b421184210435047628489e50a72047421093e50a5a12942c3411d93ca142429e814f0a7217442c287bb03060a3c21186fd192a32d46708ca3023a17ec0f6c1b7242d060e29680cb094e1e320bbc0e502d600cc051850913ca01ec00b8003000e053c29c818303361bf404d81772aaa065c0a682830b02035421084012a4a31420bbc0a300662794185826481cb05ac01980a313ca005c0018007029e05dc07281830336044c04d81ed04cb3cb406e41ed806614244f28539060a053409085812a4a10842004113829e08241fc819681cb00cc0bb80030146279429c814f0a7a01ec0b580e5084600e4144842102263cb42c0411382ee000c01980a313ca14e40a7853d00f605ac072842300720a240898527080e005428480170cce066418083070412048409189052a4a033c0f792790d620cc431192d903d907c6463880300aa23e20f6c3c310aa23c447a88ff121e1254136953a81cb14244f2852d094212942538039042a07b40cc83050506039409141ed8b0206542f894c32402174a0bbc033014614244f2800302ee061601d8a9508464eaa0bbc033014614244f2853903e205dc25286670a5a10842c24177829e00cc05181f102ee05ac4f2807b002e000c003853d0a72161c0f681ff0136061416282cd0812174c92b828f10aa0f0a0c2c16b0066028c28489e500f6005c0909525030907fe17781e883db00cc05189e50a72161c0a781f102ee05ac195850900f6005c29e83070242048ca92818503d64d442e8828f0d3e4e140fd846303da033c0ff85e30eca20744b0805511a507fe4558899116e1ff445788c500aa0ca20fdc5090a5a11d41fd41778a12108c29680cb0942129c183817683e305ac01980a30a12279403d801705fe0c2c182814d03d20484a92938b030b14e42c38003000e14f404d84010842127c2e8828f02261a7c1e18855081105ae01980a30a12279400b8003000e053c20e96870a5a128425284a702d6061495983d507b60e6c2d481092cf20a64a6180d906160a0caeb81e90be62a5414780cb0a36026c3df828116f21fd4600418582d6000c01980a30a12107429684a7094a12844f2814f0a7201a401c818529861f3c06e851b0b0e0dcc592891508be227a0c2c0170006001c17f830b279206120b5c0330146142420e852d094e128406b816b034749e46ce416b8066028c4f28509083a14b425381370942035cb43800702d60f545658d9c82d7)) (q (ReplayFast.packedGroup 6 0x149c53284a70916001c29e814f002e231c487883511ea09e409488f907a60f6c1cd804f027e092457c8803083207f4973413f91ea20d4001814f0506575c54a889b022200740c1412980660154251801711ea129c41a84a111fe129402b861f0a42149c5328003029e0c7409487cf0506575c54a8777113504a601980550942005c47f84e7094623d418e84a7106a1294487827900ae180c32d8447002a007406e889a802f020402b803300aa129425084a70c3e01ec29082f90946000c29c80170506037401c846d042a496200bc01700660154253813f09461294245852100ae180c03d8003029e14e42c38a950252158c0f9816b05e60a3c1f3887b118620b416e82790c921f6c7348e450366478a0c1c7ed17d105ae02a803300f6129425185390b0e148402b82f90a4e17b2094c03300aa129425185390b0e005c253813f00ae128430c807b0a420be424585270c0617b4179828f025221ec44c88c3105a0b740f982790c921f6c8f182a902d504a600380550a4e148404083fb159600cc25284a30a72161c02b807b05f217b41478003094e2a5409488d3030620c2094c1f50066015425284a3051e000c2538521152a14e42c3805700f60be42938a65029e06c412282032daa04a40db96ba836300cc02a84a505e6005c253813f00ae128430c84a30916180c4438975108a0b7413c86490fb619dc8f182a9129504a60a782030d865b52040c05700660154252807b0a420be4251852714ca129c0018539069a04a40d88081152a215429c8587118e243c41a88f50ff2226a040c033002e01ec02a80570a420be425284a10c3e186434386950102128c293814f0a720a0c10a81992b3616020d8c12900f207aa094c033002e01ec02a80570a420be425284a10c3e186434386950102128c29c8527094e04a409dd59d0b0104a61188a6508ce000c0948a95050611b2094c53900060d34003814f033604a405281d927060bcc147813b1fd630b47bc872f1e9d04ee0a7819b0a72000c1a6813b1132234c46e883104065b5418e801d2b6e5aea09dc14f0a72000c1a6813b1e7e2fa47928f331e7206e40d88357110e2594422871f09fe502209dc1b71c9a3e443978c008253053c0cd838b02ee0a3c6ac8d83036e34ea040c4a30a72000c1a685210a4e299425384a5000e053c04e80390cbe066c28d808103ce05dc5c88b85036e2e02040c14f0946129432f819b046214842938a652706439414782490cba068a02ac017025201e402a8081067e10bc0f581e680fb25e4444807d102104be43e88db00fa200205dd25306fe18442c34081806625bc02a8523025d015609480790176020402b807b0066000c00389e50a1214b417c842308421074039803b03d6226c46388f91216200c2da80550fdd04a605d808100ae01ec019813b13ca142429682f90a7210842c28003084600ec13281eb1136242c47a85690251099620e832b0a7210842c28003084600ec003807307de2b4c132889911a6207440042658a721614001803b000e01cc0a78c8f04d6099445f88ab0ffa22bc28c835900aa458a132c32b0fde30c4132426b865614e42c280030076001c039886f04ca125c2da882084cb0cac29e853912c62074408413b806604ec285812e83ff0b84105412f8176020402b807b002e00cc00180070a7214b417c812f084a10a401d8585013a0a9c0f5889a825f000c00381ff025e02920ffc53d000e0e94001853903d6231c47d88f9121616d41409249069a0dbc2088138827702ec040805700f6005c00180070a7a04ec29682f9085e138c2158427013a0cac1d281eb027107e61709464835b1cec0da81b7189505de0a7889911a604a447180e28273001c039889b118e23e424b8802817700cc4b78007002e076400181ad014a2154040805700f614e429182f90176109c21284290b0a00ec15382f68177001c29e83a5017601cc05f842d085e0cac13b40bb817605dc09c832b06f20ddc15981e106a60ffc3bd8d4c835b21540ec808100ae01ec00b8033000e14e44f285090a5a0be4095842308421074039858506560ffc0bb828f15960fb4319847e8273053c6998d551ab6489462140818066142c09c81d9002e001c296812b01022b2c5374081802e04e40ec852d0256015c03d82f90066001c04089e508461074039832b10aa05de05d81770236235c41383b70772358a08dc1b5037a356a040c1ad002e04e40ec852d025601ec019800701020d4c208842500e605dc2eb88db0e9201544bc4081835a005c09c81d90a5a04ac02b807b05f2000c29c834d03fe046c14085b504ca07640f380810852222208dc13910aa005c03d8057027214b417c81ad03fe0764095811b085225e42da8d4d03c2356a08dc01702720764296812b017614e4001834d0066015c03d82f9035a119c0ff826b03f2177c203814f0862205424883d9009e02ac37287c109020a5c0cd868f052a00e40cc95e5019a046c180829b289a408a14bc9650bbe076429c85610b02507446f8641036e18a46af42958006053c0cd9657007109ae29c8003069a49fc24041ff8bae236a0d6c01702720764296812b00ae01ec17c81750066000c0038539035a0a5414b857d084210bc195834d03ce01cc05d81ff11ae236c413964302ee07849128d5483ff0684135897903fe205214bc1a103b2) (q (ReplayFast.packedGroup 6 0x39447980910f190396284852d09421f442428439094e1294b438251029e03f40d180e503361f5c04882e10f711f5e9cb88f481cb053c32f80e50c3e1f0c47747d18a1214b425287cb0f82005c29c953f2aba23ca3e7c30504b51ee628d820d0f711f2e00b933a8f830a443bc87928f730a3c6094793802e398c1498e888f1b000c0a780391776146c347865f01ca23bc06c861f0f851de62848251002e14f4ad78ad307e211c422184d5094e097c87d8099011e1b8c47a883511e2200c00c82d28c1f06d430742518ef20942384c003000e108438442518f26005c35482510f1a1e4c00b8003000e144c35582ef01491e4e128878d0006001c3c985130d4e082c05247ad802e000c00386af292224ea128c7ad0f1a005c29c87b904a25474a9f850f26da0bc4095852d096612ac21b878484a31ee400b82510fe224c23ddc50f0d511ee600b87ad0a720bac12f951d029a096a3d7c003000e0294173820a8f5b142c3c9c01704a21e4ca4888f28f4f000c00380a50256142429647939c4a0784713478d8ef207ac00b825111e614ee42a853a8ad718042b54789829e053425586448f0b053c29c95a10c7e0534322c64d0c891de600b8e270eef0a4c71b4773a89a51023b2c51b0ec7053c3098ba917465ae45d0474986021aba3a3d0a71271044ea3d852c81cb000c29c858701ca044a3a2c8f911fe0c7447a47418f86245a39fc35900aa4214979473b8a1e55da397ce6320c2342222ac45521011c965fa8c2302f62f9a391c04526851c7e17286ae8e2f168cb00447f87de11fa384c42f013d0d26b5587bd11622c441a4470783a2528c0e9470397162fcc0ef8bfe8e03141c95646ed8c3e1bb430c44c18892130237dc5e103c20dba37cd3370d3a0b1c0b246f59b021a246be46f39daa0a4c77d46ed858e1a72375cb490dcb0b0c0ea46e3811e025401c46c982ca4deca9e4385884a0e12361c47708e25af4361836506551b0e23896aa8d6b1ad466b81b51e911ad60dd8c928d67083c8b246b193ca574234fc36d0a591a561e6832a8d1f053c0cd468d836e1aea340c365065911f64849268888711f42214239ad7a0e8411c832a8cef005cb0d43c180960f042d1804b15aa0e921e0c5a3078224d4573465d802e156c585465b889e019232cd5fd254914663b88518820b11ec082942e89c3153c57a83eb25a10b5e2cf81df24620cf4854871d05ae1dbc1cc945d09c21c2a1b8c55b27e20dc41a746498096133c571464386d6067231ec17f260118ae1dc862a837b06f479d46358b1e406c2ce8fa48b1f163c2c98faa8c6346ec9bb44c1898214b2317c3c10a5918b6a3b8e988c57425499c456d82fe152c2b641ada89e0c4208dc1ad1886046c699437186e214b2314c1df00a9183e0f0903725a514ae121831082ab0f14339913f0a56118200dc1b50766006cad3405ba8ce53f4acc401b8e5a1c9c36a875520de016c190801b02a9182e1e690ec8c1306d4a3446058d2a186a2fac5510b2e44222f4c5f72039178e2a8854d1951175e0bd91ac8bab41dc8f345c78b2606dc8f645bf98ce558c63545b58bfa166c3d045b389822c0c21b437d82f6152c0ef871885b3166438c427186fa412490841fd8bf216743cb41bf8a960d840c087190f421e64367871521161e5400f8021248647342b681fd04e20abc0df82d90e8916c62ce859b196116ae2c8904b0762472a2bec46703e515d61f591c504f115ae2ce8a7e8acf012c5654563899a50ba29fc3b322ae501228fc55729cd14663ab85ac89fb12b437644fb894e24d227cc89d1136002a27ac31521d501ae0358afa892712742498a7489e3011c05244ef8bfa5602251c4a30901117e180845e89db155483b923089cf010cadd44d7862e44ea25ac36126e9127e1f481e32125126e050951701ee01c21b7c1bb06dd125e32185f70c55124622d80d8891b4f74a658108890712a423fc3f70a5911d622584730869118e0bf930888bf0854a85436786ce546a223c4a72629106e2fd8e0e882f0f1ca9244158bf617fc7f8441188f64b32207c59d0b3e3f121d3c2590aaa0e9a204cad1168a08ec857832c8803161cacf858087ff1ee406d43f98c9618fc1759438878708dc1be43af83ca548a1d3c179220d0e7e2548ae0828305042758746873710ac2bc818687271144196437d8302055a1b9c5552cb90dbe2c987ac86c71164afa433f8bee18b2194c4210cb10c7e022967e85f3165c82f42f789ee2d42179c0432b450b761f491aa856f167490442a98bf616aa0b5c16b02c9037e21e80de8537164ca9a40e18926038214bc5512a9d0a5618b88a48503171cb4542798b32468a13bc5ff205109ae2ae952c84cb003ca8f42458b32414a101c545264507d62a594e083e717f431741b98c96186416394668367142c31f41b1a6520f440e59445263215f4862816a8307074c107928a82d7058489f832b231a15f42ea413f836e1c4c90d41298ab61fda040d6c315bd01ee2a7839e80af129429640558a964c3a019c429065a0f4a00bc03300ae015425084a50c3e005c9b080170102015c0198055094a128430c86870c3e01ec29082f90946149c53284a70cb6068c09f916901ba146c094413f800603960728038825308c432f80dd27060a3c32e40178102015c0198055094a128430c86950c3e01ec29082f90946) (ReplayFast.packedGroup 6 0x4dc07082b91282044e9b2811281c32eec5da80e1077904de32889c681c32ed45db86ef178e228c478893f110611a413a81dd2b8a038208ec0530006094400b80070f720446244809a80a7000c01e80530a3614e400e834f002e2eec5db8bc9176a2df42ab80ef852615aa057cb251229014e29c8003003a0d3c00b842301920c04183829d080600be12880070a061444084401d84a2005c00180070a7a14e4284801d005e02bc29684a5094e12842c3803d01de014c064838b29a60c04183821116c604f414e861f02121a6c13685cd023903be00e802f00061424057852d094e00f429c84a50b0e146c0779351178204445db8bb503be2df2077c51b000600f429c8587083102be017801d1626142412880170006001c0a785390a4e108420e8423055e161401d80ef0a3602bc038813703a611ac16581cf060252aa057c02f08461424589801d0a4e108420e82af01de146c001803b0a7216142038251002e001c0a781fb009e0454a5190ed03560804057846b0efe074409e9447053a0c2c5b18109292a18843a28667164a1c0c147891d076230b2057c017015e1a6a100c14f170e30345f78bfb14622f82057c51b000600ec29c85850a2a180c28d8017115620b445f88af0ffa1274102831d015e22dc370918d0c221f4c44f828f04e6230a0fdc02f08461424589801d0a4e108420e82af01de146c001803b0a7216141288017000e053c09b81d32c620b242d4846b06025134091813d053a042426a843301b22d041f387be826f145419440ef800600ec29c858504a2005c003853d029e42b49f3913101de0bfc18583050f1a0a3c09e810109ce13f40e7861f0ba21a6c17a8c71185a360c7ff8fad1e9e278c7e7402f803a2c4c2848251002e001c29e814f0a7207ec10084a7051200bc2968421083a0ab415782330b0206641808307041e04f414e80730ba20424080919309aa58ec30e82f518e204dc4b1891d12f6261c4c28983092a13a42b24137986204dc4654233851242b400a841d084203c4128814f05b658ec08b81152c5e0a2401780170a7a053c2e891930c424cbc2b0819306220b4417a8c7104ce30c461788e91196200411a823321450abe284852d04a2001c29e83ed235e2b9a133c937123a4f7c4c1881104ce0abc85142f58a7a17442db95f685b710742108407051200bc0a791dd01b62d04861846b06190ab628484a70a5a094400b8007224a593c219848107da1352100c01d1626142412880170006001c0a78539040214b4210841d084600e434782ad0b0201cc0a6819706020c1c09e829d0212040409182db08665a8497042db8a7216040a68017029e530c32586ac8403007428482510006149c25284a10402534c06c8053050600e406e426da1ae11c41404201803a0802134c8f5106a006440142018a4e142420184711b3907ee00e8509029e14e412f944d0c7209f40cc8581084211ba00ec017267600720c2c5390b0e000c01e842108460a3c28d8bc0803b142400182db030a0b6c00a82690c46080400e81d900f2142412880170006001c0a7853909ca1c242bd95192d9614b42b0848b094e1284239936d0dc64c540fd955d0be20bf41c890fb020216a414081232986180c2b48845107a215c426826d0c8e1f64424877505e915a63ee8895024e251a272c2db0402142429c84e50a5a1294253858108d9139600e81d904a2005c095848982624db216dc2690c66080400e81d90a7203742c382db05be10661478bc085bf005c38485f306024db216dc539040203742c3877904d22c4c28d842308860f9c39c88aa857350ac41e42698a12005c35440e5829e184c45388a3286e0392100c2ff021f005c9b640e59c9a005c1498e5e803b1ee447a80e5021e1de441a826911e2007416d82830f1a0ae4477401d91ea142400180070a7213e4100801d094a14b4210890b0b0a15a45fb42db802e053c0cb8301060e085414e880311e600645f54269829e097ca2686392bb6080647a8003000e14e427c8587022200745fb41458f1a0b7a087c7b911ea01e400a810f0dc620d443f849d024e1f2c478412785b6049ca10410f802a1ee403c85090006129c272852d11e61f2c210841d084623c448588f9100600ec35b820516960514b2b86df0d8a4294a21810f11de033443040e581ca142423383dd00062bdc0ba818508ce0f740728af702ea46a43dc88f50a1214e43bc88350402108c29684a50b0e0f9a100c01d093a09a403c88030832080424447b9802e54fa3d3c47115a5068e04c8251034643ea072c0e5002e39441f884430f751de62848017094e42b4169c2ff0d5d0396284801701ca1c7c3bc40e581ca1f04284801705a61c7c479478d802e5a9a272c0790a12094400b8003094e14b43d38421083a108c09880ff01ee242c01d8803053a241c43084e5051229f4152898a85a7142412880170006001c29e814f0132024401c803b094e0a24b2b8209033214b423f8481090e07a4210841d05fa0b84a0e894f0202139c125869b2c624fb409b891681cb1f0428480170f96039429383f10846121ca9f80170a7223cc47a88032aba2eec9f38019106903963e58509002e14f429684a70fa20394ad784710ef213540d188f5106a23c4169801d0032226c40182152d4e43620d1c01701324f0a072c5090a5a128425384a50f82)))) (q (q (ReplayFast.packedGroup 6 0x53c5a080cb0c22036c00b869d00ce014c1cd814d003a09440038031053a0c44080812304162b04034821a8063019c01884af0a5a043c0658611278204b205dc067029a00c4865814f1682032c30880db002e1a7402984af0a5a043c1cd82510006001c29c83750176038c06c803701e202f4180812700d2039205ec251002e001c14e8311017a0402078c251002e001c2838135053a0c4408380bd817a048a071c4af0a5a043c00b8185023a049a018c14f1682032c30880db002e1a740338053095e14b41cd814d003a000c209864b071a591c49285cb07a2038c018811301e1038e00e8251002e000c00380d9006e048c91f918f06020a74ae94053895e14b40a6801d04a2005c0018007029e014c3a5857f0332104c01a89250602591c06c83d1053a048cae94067802e036c34e80cb0c22053c5a0814d04a214f41968067096614b408780e30c96061c0d18199041e174409b83d4834712cc296810f065a000c29e814f030a0f542e8962b05a906161288137a1ce4cca071c067096614b408780cb0c224f0429c800301b60534b6780e3026e00ec2c28219062204b61288017000e04b209bd6cf096614b408793c1029a094400b800703260c44096c2e50919049e29e814f039e4d72087c01d04a2001c29e95b481c74f9c03340df87c64be2033c539000600741a6801701b61a740658611029e2d040a682510a7a036406f8123021e038c32b852d2782049c03380690af6086401e83112d3604d43d784850256103415c412b8a72000c00e834d0dde1d1c5dd41278a72000c00b869d007204b42c290d9023b0c0435540e3821e053c5a080cb0c2205340718664821f053c5a080cb0c22036406d80df0246005c34e814d0c9a192c296846d030e01a4089810f0d4e2b02089c01d04a2000c00381330139043e34780f183d6086c353831080d314f403480670ba1037e0a78b410196184406c832d0a72000c00e834d029a094406f864d0c9614b4236868f030e184c279923f0ec622cc416885b116e227c45588bf0a36102c24e84eb05621adc062804f1405037e0a78b410196184406c8539000600741a6801701b61a740a68251000e038c2968665247e037c01e80390326031c18892bb026a0396080810305220eea06fc251003a053c5a080cb0c22038c296923f029a199406c832d002e036c34e80070a7a037c86c82150af6495418090d50ba20a741ea84c9020d037e00385390b0a0e2c8c885c500e21bf406f40e381b205340a784a50cae10dc236868f0c26097c20688a281b7032c308814f168205341288007059a0b0406d8101020e141c29684af0966193432b825d08da1a3c07240cb829e2d040a6801d04a2005c003869b0d320bf418382cd0582040408385070a5a12bc25284b30956480c21b832d09aa4aec06586510d55032e29c8003003a0d34236868f01961d9206fc51b16d900be06f802f1245038613e80dc815f2cbc084409986020c1c14e4091802e01b615d829c805f037c9aa86071341007600b8539003a2794036825f028a00bc28b951c811f05e45e3406d803a279400b85390a1e145c0474053829a554200ec053003a143c04182eb00da12cc28780170a72023a036c0530a1e01b404182ff000614b434590ac80db143c029801d002e01b44e384b30d5e143c00b853905d6023e31f86a880db023c0298289002e007412880070a7a053c2938421083a03c4087830105e2040427380cf2c6210dc036405380a6023e28782e5010501b62e8919305ea3a62029c053084600bc296806d003a005c04182eb0f0a1aa2041c0170d5d014e04180530006005c01c90d906020c1c14e802f0d5d020e029801d002e14e417f814d04fa1e3431f802f0d5900660018039122a246441c880700321bba036c0530a72020c047806d0842108c37b406d810614e400e8053011e09f431f828300da10ec12884cf086e4d94001834f029e0ff429693bf0896024437780ae81231e341828251000e4c5437192e2811f020c00e843b04a2133c9b280530a72000c1a780dd248a00e2041c06d00a6000c00e8017000e14f40a6857b02261074211803921b2495418385d100e61a7417a8bc280db4d940298017002a01b40a6874921b101b602980150d1e007421d8251099e4d9429c8003069e4e9c2c040538a72000c00e834f04a202440a2802f00da10ec2678053248a146a029c06d0122014c00e8083011e0534089825b05ce04aa047c01d0122097c00b85392a39020e00e806d086e10ec0488145005e014c001803d04a2005c0a785390262026407c825b029a09ec2c3818501aa14b416f844b051e2c946198c010526245a036c091028a513412f8053000600f429c801d04a201b404190fb034604c412d814d0b0e0b7c1478c2281070074029809104be51340a2806d005e000c01e8539069e005c0a784d5050211fc195951d029a1944255864d1782530c1278b25113e038c48c406d805e000c01e8539069e094400b8007029e146c211808f019614b408084e7023254740a686510c9a09240368919010620e2048c05300f2000c01e8539003a0474211808f01220f9c41688a310f6124c09380e10c7e044c3c289c681c3007445d88ab0a72000c1a780e10c4a230c0898a8281c33a8c1ac8e8681230074029811d011e02442118079000600f429c834f0b0e) (q (ReplayFast.packedGroup 6 0xce02b80330032007412880170006001c05282e3026614b403393dc80af01bc00e82e10d8e082a019c019096604742964019806214f40a78019029a033406d80570af601bc0cb81990afe00cc98a811d240a14b42e784ab0cae526432880cf0b86530c1ed962905ea1cf449490268067015c00c814d029e036c03781990afe038c06d806f0006053c00c814d00ae065c01c80c7003a15ec29e803104a2005c003829d012229f415f93310b9e01d403f80ff07520f4c01980bb0a262afa03fc251000e50ec081406f802e026202bc0db019a00640a68031003a000c003814f016e015c29684a50956033c03f80cb014a191403740cb80fe000c01e8251002e0b849e1809101fa035a03fc003007a094400b80f701fe32b406b406f8006006402b852d094a036c0a696290956033c05b803d04a204ac28d82b9018a534c2064057800602dc01e8539003a036c00c814d0a4201bcb1486650b0a015c0fc838b0a361bbc49c880911e201fc159405781b600640a6806f2c52000c05b803d003a094400b813309e24f0c02b84c502560c2454182b880df036c08e811301e2000c05b803d01b6007403781f90716146c0f38b8c80df00640a6811301e2043c2908003016e00f406d8031002e001c29e85390b0a199c065829d01220c1c15f82bd0c42032406a806f0b9e460cb1c40cb800602dc01e801d06020324153851c816f036c00c8017095e14b405b80cb0232192c07880e10032053406d85c3019a0354707411d803a0944001813303fe13c208cc0170d56038e17280da819712bc296814d003a000c3328413071902de00c84af0a5a036c0a68031003a000c01b80cb0cca199c2098925016e0b9400b8007053a024418382bf057a18848c7832700e902de00c84af0a5a044c06d801d04a2000c05b40cb803212bc29680db003a0944001837f019604cc05bc4f1016e4f1a065c0190af212bc296810f01b6005c0658031000e14f418382bf057a463c2e794b081b7094400380e30212259c128800701c6042400c814d002e053c25284ab08763674a61864d27b9035e06b814f0c42046406d8dd902f2373208cc0d70c422eaa071c019002e141429684ab019e1e2435440578a02015a066c01901c612ac2968603029a02ec08c80cc8227044c128411981a6170c05e40f1a92e0942066c01901c612ac296860304a202ec06a8117019a03c4089c133273d03c600c84ab0a5a094400380e58a0a0422071c603003205340a794c31b3a033e1288439098a015c21b40bb829a12ac05d852d262e118205dc251095614b42628460803300c41288003029e14e400c80bb019e0ba40a2825f04b609f413d861b273e04cc29680e3005e12842548587007a184c06d40e38916186c3118017029e379c6ec8e1f1b9a0a4c4ae8841114e05e43ee40cf817600640188017029e14e4067824f0c32144c29695a127b9033e018861b0176006429c85130a5a038cad080ce81c7005c9ee40bb84a2005c00380bb02060424070c2bf019502ee05d8adf0062053c00c8619049e033e0178da28177006406780bb0a7218fc1288017000e4e1c28281010d5e0bf409140bb84a2001c0a281010176048a067c03100321f9412880030a72001c0a780cf028a097ca2681012bce0464175839f062209f42c3803d07ce036e0a7824f003a000c29c8351113e1d9c3e140cf84a214e4003863f019e4e1c08040cf8a7218fc01880190fca0944001801d06a2005c0a780fd023214141cf86af05fe092430d80cf0f261d02067c01d29de1d1a05dc2eb0f9d00660188017029e14e406d80190176186406c94c304f60bfc067863f26c5033e28094d8817700641cf80da8033094405d80db01f20454018801d0006001c29c8019007a161c067809d0a3603840f390e51086036430d8adf0ee618fc17d40e1802e053c5c28b6b17022e545c18b8f036a05ec2ce80dd852647b2067c01d04a2000c06292a709e1006612880bb01b603e408a8031003a000c0a78019042a031c27880cf15be186406c82832985033e00b85390faa18fc28294e88033094405d80db01f2033c08a8117003a000c003814f0a72027401c80e121c603740cd81e706160a0c2b081cf01b22b7c31f8d051a12126411b801881b7005c12880cf000e042428990b0819f094405d8117019b005c065c2e5053902ee06a80bb0a5a02f41728090817b094400395d28177035c06a80170a421164169814f002e092c17e86ae80cf14e4253937d0c7d00c600b80310d5e144c2828251002e001c0818109059a0a72018c2f1006214b4029c251000e1414033403185e2005c17e869b0d3a007412880070a4200c4225805325761354033c2e50211014e17882510062005c17e869b08b2001c091805280630bc4033801705fa1a6c18082ff006200741288003029e187c12494d3017602f40638039032e197c28d82ef03ce240428e40bd84a20bc400e8003017902ee00e8251000631d405d80bd85de13c205dc01d0602031c17781e71a21019e17882ff0062019c8ed806704a2001c067805280cf005c17e869b04a2001c0334069895a1ba2033c61f26960334029c2e5020100c60a78b410196184405d803127ce0362018c0bb00ce12bc296801701b61a740658611003a094400180070a7200c4283850d026a0d4414e8387020e44fc1e881228063) (ReplayFast.packedGroup 6 0xd3a06ace3501aa035c712410f8b22167c76d40ff80062c2a07bc5ff2359039618c80db8006150203ec07d1db9035e0018e2d01b63b9458585ff01ad036e71680db0bfe03dc07240fd836e176207bc2631dea03c612c807e81cb155476a8edb0bfe52a206dc003161638ba06ace3501aa38b406d8e2301ca03b676585ff04c63b02072ce2d01c617fc2cf826328f23c22071c5551db63b6412c85ff0b22175a03ec07d1db1038600183150a81036e00183152171035618a80171c5a035471481d707ba38b471380db1d7a3b3c78981b703c24c2a06dc1431c65035600183152ab615042c5801701aa3af476f8ecf1e2606dc0f0878b0e6d035e77482631da503562ff8e2704c62f5c7658eb9019f05e4066c2592359032e0bc91ac8187091c84d845b065d03063d0879725921c543c8843d29ee055a01ac247033a00d424840bda76e1a241d592708177091c22d94672cb502e600185590626192c8af96b50b0e0bfc13e828303664ee41d686ae810f0fac0f28af680bf06440eb805f09862c140439608816f0c1485940a580065a0a04fc5050cfa136a048c00322bd023611b8d768107153c2ba407fab020784a05407d846e0dca02ad4572376015203ac7a7069901ce11d937880d3000c8e34067a4760f8c8df40578006156458595410d26192ca0e961f2772161c2f382bb05061f12029c1e50f3501462a48355211d00ee1f4922a8073000c26b403183ca4f12017c591003b0ec408240198b26486200bc0032171002ea2a8038800f002c001c0030032005c214842703d6015a001c0030062006400b8425085200ec00e8007013e123c04e401780a200bc0188019003a005c00180070a7a014c0f580b9013a0bb43639159060e01cc2e8869d05ea31c2029c05100a6015e048890b097e200c00e88fb005e00642918407002e029438f887f03ce23cc27f92da80a7007404888fb00a2242c02b80070a7a0e9401780310032000c29c842d017e02e403380c3069a31c42f0805280af0144003801d0a7a0e940178031012200641c090d3086202fc05c8067018631c40f588c7191a23e2028c007003a14f41d2802f0062024400c814f085610bc27180690bca02ec195818311f201cc43988c6805f024400c814f009e01d40178057085e179405d81d303e100be018801900ea00bc00e8003000e10a4028809f0d8e0272028c1eb000600c400c8075070210a401c8427005e013c04885270a46007400b814f100601f417e81cf118e0144430963b11de029435481e7283a182410f407d8032148c04140758062006429180170006053c0348057084a10a401c803b05121d240cc405780ea013c0188091003214f40a7805711f24fb403e80b903d501f602793df029e074c00e8251002e000c00386fd2326261c03e809d01ee03e44a789810cd62d9a03ed3df012223e400c8523003a053ca4e807d023501d602780190a46005c29e814f075601d40e985cd05961d240e740758756015c003801d0a7a0e940278031002a006412880170006174403a84310dfa0de48c98c3111da236c40088e900fe01e404e8b4b01ee03e436e88d111ca1e0417b407f8122231c003801d0a7a0eac1d280190a46209ca4e812e80eb14f41d585d100ae001c00e83a50062024400c842d01720cac61881eb118d015e02780310032148c1288017000e053c2d481d305ea1a748c982c105fa1bf408080b9027900c600c8523002e5244003801d003202dc018853900ae161421680750122000c44d809f17ba02940f38b7c80af02dc03a801900ae10b404640578032148c00b80570d5d00c605b807500fe024400c801d04a2005c00180070a7a053c2ef842b085e109c2f285eb01760cac1d28b0111f6027c1348691017a04e487688c702ea00c408d40bd800e053c38340bb803210bc00e82510006001c0f5820d0262027205bc14f0336024400c8523002e000c00383e7292213e2052c01d0006001c38240918032148c00e87ad0a75023600c8539085e08542c0814d21b101fe00c801d000614e494940758032149c85693e705122432034c0190006053c215842f09c600e414496ca80cf0064214853d029e023202bc0190006053c17f830121b2598c0cc40539ae20fac1f48fd880670f948494031829e074c42a85db191e231a017c0190182000c0c994b2803300c4017801d000614e40338351006600640a7805726664e7c029852d2c9212b4258806900ea4d2c49487c30e8e09646ea40538a4254c4029407580ce00c43be801880af00bc00c80e70a5a001c02b825100ea14140814075805e0064073896680df09647494057805e0064073852d04a2045c289805384a2005c00380530a0a43e2018c06f003100be03380190a7200bc9f38074805f006401784ad0a5a12b427e90ad0f1a02f2017c01d000614e40338351006600640188251002e053c21b825f27ce186402b90ad215e03b4290877d25ca0cb4041858727ba53a417e830105ca139c12580c9039e00bc49481e702ee31343048d3e80af0bfc3c6805680cf0e2400c40338032007412880170006001c01984a70a5a143428084f127860422019c01904a2001c0198067096614b409980e480cf006429c806700eb18fc037c27f2a8d019e00e82510006001c033806f02620292037c2ef00cf00cc02bc251002e001c9ee80e50d59))) (q (ReplayFast.packedGroup 6 0x7600e828f1c5d02e6b42836901710a3e5a18d8e84d317ec6dc41878bf63b720a2cc6104a2340a00ec01d1c5104be0bd854b0bc20f8c91185db18fa348c1058bcf06b24d3ca75409f84d20c64779817b0762178491183af02320d8481e87a90ad900f630085fb1e31007600e803d1c46027c0978e2d04d23bf40a28167030e04fc1564187a07e410c09f818682cf04fc76a41459e1e3b640bb8ef2825f09cc717409f807a0074711809f1c5a0a042a88e2d1dfa051481f90430f2e41bc3cc8319023604bc06d828f1dba059c2d741459dfa0a9c15681e1005e1ca40a242ad8c023bea153c6011dc104be325831901b6154477e811b0f3240fc3ad9033208604bc147c02f030f061c77d412f8aa23b54097946b2475059e819875b0aa23b5409783e302ce035a140cf071dae05dc778409f85020294144809f285d0a263008f06850338b477e8e2705022bfc2a8902c850311ec21b8b11087a22e41a98551259109d623d83f9285d09ce23d843b086e2c4426d969311724abc291800f071d09b61aa952684d3155c2a58ef28007000c397426780064622132c00325d9098e001964484bf000c87b425d80062cf207dc00301f5096e001878284a7000c826425180064182127c0032b7909260019540843f000c8e0420b8006413a102c003246d07b6001921e8347000c8cf40fd8006421a02bc1b700b500be0f083e301ad00767178e2d007a015c017801d00060c642a0858b0b4203f47748ee31dce081476940fd83460ec407e817b03da06dc8fd41edacd23b5207eced901fa3bca0d1cf091dea04fe1f18730803b38b401e8057005e000c18c85410b16168400e8ee91da63b9c087c1b701db521481a9078803b11ec00e81ed04ca003c9f887bc805f3ac475b80ff1d720ec401796691d65015e02b8e2e818f0ec409f87550ede412c1909345226610fc220840b09ee427a02bc057007a38b406380ed021d049e1f19116821f000c585810f0346049c08783b1041606dc2ec9217043317ec77b420b87623b5476e85570bf6496a0d1c0031616068a076ce2d007a015c07640d5836e077c06a829a81db000c23d94711616031c08781ed003a03b42fd8eea83db000c7748bd71db607840bc801b2612321438e843b0ede418425b935f1a59031e758800316163ae41d885911d5e07840178eb307c64a9406b876a80af00f471680c71dca3ad402b8ed680b70ec42c8805b087a16ac885868704624ee202bc1ed1de2015c4708f0080af155c0328057087a0d4ca5241ed80060c5485c8f012aae3b5c0f08bd3036e198406ad07b2485031e001803d1c5a2c2c06380d5034606a46d68e2b11c236ba0d4c0030632457c22991730cf256620d1c10f1dea3b6c2ab83e303c2035c3948799028b08b40d441279da63b8c0f083e30cc2035c39440ed83da3b4a06bc5570f6255ea06ac64b1d623ae475983b101ae094ca5b8658818f000c18c915f08f619f421d403d807a3b1c01e80d51c5a03b40638daa81db3b3c0cc80ec807f2d0c6d5403d9c6a08640d180d5007a00fc09341358b3651e2093ce2d028a3bf409a85550f3240cc12c81270bae1e8439a8f0b046e08bc1498ed8828b38b412c814504162ec20a2c1350aaa096c2cd80ca818f11440a290a0807f03540d18219007a155471685ff007e3c1c77f859b019900fe0d1821f01a900f67168251049238bc716825d007a0dfc5d8403d84ba097c2aa85ff0b6a1b048458393049e434c9ea83ab04b2098c0ba85870b0a3d043318427007a00fc185800d018e59f471981931c4d098ea038db084bf2f6c1bf83931b7909762aa801502f2093c1c9845106a6096c2da86cf0e2a0084ad5815684b705e42aa8f1904b208dc88342498bfe38b412d8f070b36073c5e9837f0491096e001844f168645ec929858b173217fc0e74251ad0a0da412783931c5d093e2ff8dbd1732166c0e74249833a36ca0c9c59b0a661dbc0c9913284674f348b5880f24e5087e933969f2849086675a80d5041b2d0c6d4420b801e4b341b58b13069908162f083e303c207d20e7c555019d068e06a81a31e0a2d0c6dd41a381aa38bc71681cf0bfe068a100d07b20f107fe2278ed503f710e40fcc43703e312dc23382f88347000c58581a31dea3b6c0a9c3e302a5073e0018b431616073c2fb81e7089e36e20f3c68114c1073e71981a384c6389a0ccc003257d035606a8e28832706dc50692aa830f078496e40d581aa38d20c2c0030632046c8278c8883070a4c88641778aae166c0f083e302a605dc33685dd0f6e0e620bbc3e303c2155c2cd942d0351054e0f085f4829f000c18c904f023631e20a6c3b322810516b4f8436819b05ec06641398b5a3ae2093cefb29da3c3a06ac0d5024d04660018118824f049c712413780064c0c3958553063217f446a83e31a3e4be4a738c79209e2f2a09ac5f70bfa3c62093ce2d024e388c2aa8efd04b217fc3cc87a120661b0439a81351dae3bc457f822f280e054c0d3413580063bf42aa85ff0f3240cc3ad83190a82046c097902d00fe1bca097ced52b1a31ec1f1905129ce2f32096c1e107c61012093c259024d04ae11781532359049e00185ff062a15042c585550f3240cc8158e26823b4d9c38d411b87664a1a08ccd2517a2413c63f4113a3ce46d438d40d79d5e0f8c9a281e12a1e1daa03ac01100ea) (q (ReplayFast.packedGroup 6 0xbd4b408d1105ea38bca9585a5062e399c13182fb0aae3a640db82e684c753fc1f984d304c6367217dcfe3036e28c47f082e7012215547f342f7aa4a2a2473342f585ea53fca9284d31512399c17d8d110aae53fca9284d315120bdc63642fb85ea549426994ff1512399c68894ff2a4a134c5448c6d0b4a0c5c0608e7f0cee3a5a17ace2705ea155c6818c6105ef06d4137c59904dd0bd66818c6101820924715855b1c610b9e2c9826e85b7164c3d041198b4a0c5c08c80da85b31b2c3ac42cd82f2059e2a88166859707842cc855120890b262ae8248857305fc25a42b1ab923cfa156c357264d073e0e7897285370784a8942818706039c98a4269808a169423f83a50752131c56242198bf635f2106c0911d39080618b820a83ff164c70641fb8de205e412e8ba683eb119c2ab83eb238a4b4a00cc1b7003107c66bc9509188d073e3ff867e830b077c14d41818b261a320b3c1e105b1055602485b902a9053e2c991e4828b05148d383c725d2274ca184145808a469c84092e9287a120a09cc00d000d04be2cc81e1242903b63a180ed08ee11c431741198b4a4fac1d485590e760f6a087c00f007103b63a184cd0b4a50bc23b847c819b16640da820102b103060da8a3080fb0f8c8eb403f9c5e007603e803f003a1804768401d80fa00fc01e801d018215741568e2d05b6032c09f87210c023bba01fc07d1c5a00740608efd0aba032c0668ec503e200fa066ce2d019603c471140c19c5a007403e80cb01da03340878efd1da200fc0608bcb0a86053c68f82cd1d81043e2ff86011e35033671a85ff1c6a03b4065807d1c5a007477e8543019903b6065807d00fe00747168ebf1d7a166c2fe80ed1d66073c1f18aa2819701fc718409f9c5a007403f810f019604642ae809f01e214c42fd8167025e36bc3908268825f14dc5a1812f0271027e078813f043236c4096809f1de904660658e2d003a01fc08c810e82732d0c7748eeb025b114c032411981e2160c11296b681e3165ca3c40cb80fe38b400e80cb01e23bcc2fd8f0b022636d2078c0cb01e23bca065c10f0a8614dc2ae8ec902323c342ff85970f3240cc12c8ced019634ac5ea820b0236320a087c1cf1d6e03b475983552a4e3acc1aa83e325e61d743b6875920ae17ec75d8185027103b62a1855d1d7a3ab40e7859704b217fc75b92d70f2e1e643b69057206641cc68e825118ee0ecc94195f280fb01fc00e8e2d1c4601f408c8145007e04b40c085350bf603b45a18db90cb60ac2076c59f1dd60f8c0f080ed021e07d40d58ee90bbe56920c0c59f02f6150c95041459c5a0074711807f00fa04640968145007f00fc7614145828a15740b34145828a3c5c2ff8eed0cb6043c7894145828a059e7718b431b6104660fd8ee680fb38c403e81190b3e0d542a182e682333b0419881671c6101f603e855d1c5501f6718807d02320c742cf8543207e46f40608bcb029e0b2c68f40c18a861e5c83783c306c206040608ecc823304640bd81bf845a40c208cc17b0b3e150c29b837d0f2e14cc386906f20ae1dbc83a85ad028a2cd459981bf023105162cf854302f61c341be814481c70f741a592c880fb3b7c760807d01c601942298dac825b04b476941fb968636d20f8c3550a8614cca36872b087a10dc2338334839f0834758418580ca10f48e9413783ca47aa089d17303e25302078c5430b2e0ae203fc07f1d8e00742ac807f1e0a38b400e807f0b2e03c476b85431c5a0f8c0f0811302a503c600e855b1de201fe716801d01e201fa096cb431b5903c65a185591b762d0c6d585430ab2156c5a180f11b6204b42cb83e303c207ec22782b90bee0c24307875f0e6e0bdc1a993291e2104b62cb855b0ab2150c0ff82f5057103c62cb8ead1d5e3acc1f181e11d7a09648f391a90e3a119c3b7926480ff38b400e855b01e201fc1408ec680ff156c2ac81cf00fe3b0c7768ee31da604b4777407f8b2e156c2ac807f1d9e04dc762407f8ab6156416482fb0ab2156c16485ff0b2e150c3cc903304b2061403f95728593165c77c8ed51df6078416442fb9dbe05dc78d41379d8204dc76841cf9d5a3abc75f8ebd025a3aca078c01d0ab2073c78282fb1d8e17fc0788ed685f700742ad8ef082270c2408941cf9c5a00742ad85590a86073c2cb82fb0b2e0ae418e83e30cd217fc76f8d2f04560b5a184c62700cd0bee7628ef91daa3494175c5ff04b213b20e7c55b0ab2073c7618eed1dc60bec76941cf8ab61564184853700f2073c175820b0ab20c340c2431d8bfe3b3a186c5ff045a089476f8a0f1911061629b8079039e0bac10585970ab2150c0a78185023603c463d42eb8b2e15641f182eb17962f3417d8bd8839f165c2ad85590a8614dc7628ef90bfe073c08d811886133ab47578ebd1d660bee2ff80f085f306d490b42f7990e17dc64442f59dbe17dc76e42eb8a860ba61ab82b28077153401d42e787c60ace8e882b3066d0b7e2a794a885b7180475f42d587ca153c8ea88ce85a70f8c91d926307310b463608518859b166c3cc87b10597078c1f485dc859313bc36092dc858314b41b68074857f153c15cc3e30d7d007600e8e2483f311440fc90a085671d7421e876d25210ac66d68db7021f165c08742af87c64d3485b42a78d8254120dcc3130122281422d81b90b825662147c0110251) (ReplayFast.packedGroup 6 0x15c008855b04a231b4034c59f0a7d016e73b833f00ae0aa40238d9d0272025c3348e6700d2089419381d3016220bc0d58b1d16423a640638e9b00b6050c74e41d38d6a074c66b4327864e31b2112c557044a0172034c0570552011c0348e7e83a70ec40e94327822a0a0417d82e715ad0bee02381152a410b9e02384cb0266040a0b9c5570f324114819822702e506a62ff85fb1f8606a47e042d787c60bec98441d387b2074c46c40758ab629ac03a42a9812e00fa137c55b00e9095e4848684846b17ec80541bf862604e20c2c011245d046e0bd854b235902165d18b431821015e04280571a2203c65a18ce8818353543868b6a810b015c04b8669010a030412b80f08183015c7338b431b2902e62fd8fa6810b015c04b803f010a02e4060811b02a609845a18da482a74b6474b411b8bfe03c42cf837d1d2e2d0c6cf40f19d1603565a18d9a818303042cf80d51686366206acfe102f606fc1be40c19fae2d0c6fa40b983be025c01f80c103ce03c406a8e9d023202e474c8e9b046e0c9a06ad68503ce0aa406a8c1a81e303c474540c18626030408d8559002e054c0db855105cd054e7f18b431bf5046e7f38b431bfd03062aa85ff1516422c16d80c101e3167c17540c19fae2d0c11a408580ae025c01f80850182046c0a980f10a5e599c0bd8a711f463ec4ae3841082a717fc078cd95168603c47d1411b9f1e13448508ddc8183015c04b80c103ce399a060cf8f16863772042c057012e377c5a18e8a80af0214685811b0182025c01f80851a1e06140a9805704de494493c80a708ce10f488c8cf884df04fc6bc40578bf617fc02b80a719d1015e1988d7f1afa156402b8d7b002e07ac0f781e107c623f20c2c1850bf608946238c4d2bca30e2112c1b5045a089435e41858b3e155c299805d0e56311cb549250823702146858097007e021408d8ce9014e344208dc0c1012e00fc0428d0f023630ec2cf81b5076606141188223034e1e3c3934185a21610f493c8d1080bb167c3d085330dae1c543aa876f00b9046e0608097007e02146878cf3023617fc67b826119fd046e2cf8cf71872098408d855519fd03066848085810a030404b803f05ae06146cb80a71ced06162cf81df012e00fc334826f05d6095c0c28e9724a2029c6fc847b1c2d06162cf82eb012e00fc0c29251014e58fa0c2c1df1b3a0d240c283270e5a08c43aa929d21cd0d262cf82eb1cfe0c5474e8e990b42024216bcd9b1d16029e08a8043014d0aa61548ff704c2401a154c3150b4219740488ffa846b3814701865d1be903060428097007e010c6ca81151cce1344928931b0a1a593a053c4d124a24c6c9ac9110810b025c0538085046a03042cf81df18de09be0bd854b212d03060ef80c12b4e1cb439386d50eaa1dbc837805d1cf108d663580c11d19021605380970cd20214635823504af155c1f282d70b3e077c1158227208908d604b803f046a029c0428c6b04ae32fc65e92512bca11ec32e8cc3198a497c6604257812e00fc6348c6d24a249e4af2847b0cba10f46398c710bc60aa2042c0a703be025c01f8669036a09bc2cf829f0e521cb439386d920661b543aa876f20de2a2c02e834907ca45048f38399010a0ed412b870a869339dc9288e7308f639ea137c1b50692155c1374349836a025c01f833f24a257ac2ff9216867f025c74540a798ca08d404b8e65012e00fc0538e610766399c93c95e5087a0c943ab87151cd21f1c73640a79cc2025c01f83b3014e155c733925124f2119c21e874d21dd0cd62ff8fa8814f025c01f80a71cce494493c95e508f6197421e8e6d1ec20aa473540a79f1e57947ca85fb014d08d662780971b2a077c6cd95a70e5a1c9c36a87550ede41bc6cb805d836a0ecc0a3815900ba0c9419084df046e08d48a984950dfe1112197c5ff1c21009e99483d1004e01c2194d0e72d620f449fb4327a0fe198218ec3e923b10ace1ab83e30b2e0aca186c2371a2d0c266898d19067e345a17dd0850a3d0bde96780870e3a119c3b7843b096e4d7a0f3c55b16760da40f3844f089208cc1a4842724d50bd623d942f292610dc29394f1255d0a6e25b942e84cf33b4737426382f6086e0f285970e310836b42837f033a3f920fdc5592761035e1f581e501ad066e0bc8724823315740cc410ba1564b3a053c3950b2e1db49784097812e029c565804b1c4503a61bd95d0819b0d844ea40a79c86025e13182f5012e134ca9283c729fe2a241d583f507ba080473b8e7f06862efa04bc2f705ea134ca7f95251512098c1ee8049014e033408c93f3012e335414d8cd6812f0bd426994ff2a4a2a24066826300920bdc053811927e60fbc2f681d30d6a09740cd94ff07ee5494b5e84d315120eac1f7804903f62bc41338097012a022c10d90fb020628dc08580e900ba036436991f4823332fc3fd8fc6819b029c17b82f509a653fca928a8904c60fd41fb85a5019a0464b5e837b2cca07ec63641198aae32fc0da85990c1e089c115910c819b0c5c66381b5242e17fc10640a785ee0bd426994ff2a4a2a241d5826307ea0f740248317014e033495c83430272308a066ccc70ff63f82053c31b05ee0bd426994ff2a4a2a241d5826307ea0f740248317023203341a1813916ee029c61340cd998e3cf406642f785ea53fc26982f685eb098cb578e2e84c7))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c11d42738076027c2ff823a84c3165c051826104e657a471a4273807609d45a1855104e509d601d826104ea39ea130c0a300760a5c39085ff04c2365caf28e28852f0a5c01d429b82c659640b242978aaa096475392ee84eb3a9c13040a38146098e01d855103ca50bc25b82dc8147027c01d80a30722558411dc5510f3240cc676823a84c315443cb903f0f32415c3b690330b5a33b4752423ba8c639ba0e2c1632c4a0592070c23b02c5027e01d80e1003e341401d80e107220714130809e838b00ec070801f1c92007c2cb81c4820b43f408241578b3e166c7c5411d8b363eca070c11d02ae038423d94c119d1055e08e855d01c200ec18a80db0b1609d423d94c102ae0a5c14d86011c95055e0ab8d9e823b04740708227807633a468d8d19298209642be41f38bfe18046c6411d807604742a581570b2e3d5c0f941578a9605ecb3383912ac251e208ec03b0662055c2ad8227023a0ac2113c597064e0d320abc0a3062a055c1b541c585d638ea0abc58b01b50386070855d04ee156c2a1803b038a344ca6b81571a8234fc2cb8259092d055e8458715007605ec0ab823702e236220e2c55d0a860714131859703e74bbc12c8e48838b156c2ae8597069a3d4408ecf5307d2079408e8cec826b07143e640e1826a07cc01d80e1069600ec68994d71a0a05ec38a830d02ad03861a780e10b160d9a09ac1f3007609dc09a82770722558411341359a0a346c09a8d12869b51e4751825909da39a20f9c1f3014a162c01d847b28e20d341a58d0516fa0b34684434d869e0d9a0f9c3912ac209dc01d836b1a32345c6828d1b04b208dc0f983a708ce0d321b5c03b044f15443d086c125de096411390991cdd0d9e2a8829b87d20a6a1a7c6010bf63aa214dc29b20c90d36a388b7c869718042fd8d8a869314842388370858307cc73840e381c64192139cd951b4a33a46d085ff0f91028e2ff86011d55023614981b5221900ee046803b04c2389201dc08d0076364c72e8e571c4a557c5a180a724f2393c631843d1c9a0ecc294408d80760e4404682c10aba11eca178437096e364c21e923d04e6364c72f8e4f0b36594482d905d18c60eacb368e58811b028c160847b2d2e10dc0078d93087a1144a608e4f1c722ed40468e5a868f2d0c6c943418bfe17ec6c4433f8b3e3012193c5ff0c02409217ac5ff0bf63dea01dc31505ea00ec23d8091285e10dc25b843d1c9a417472c85a11cbe341c149849e80770bd418d82c10cba557c01d430f848e34e422983632b7d0bd66c98e4f06d20e4a160ce5f1a0e39741f4830f1c990aa6331840080bf0c54007805f000d019e2a780668473112411c407d8a9e01f20cdc151033509d62ac827484e3082422f42458086572a119c55b046502ee01a80ba844b15441d74035806a57320dfc6230bd106a62ae8366832f1684ad24081886602020a1c2c52619007e0a8801e827f154412240cb8a964232051ce4d0722032c0518e3882470a4c0da91368147395c051855b2d2a11ec09140a3814604fc1b4832d08a2364a09fc00f0ab60e44091942f04ea0bd421b84b7098a1134296836d11720f74b45839905e61da46318d07176a393c368813e8247397c68381431cb9028e23b84710a5a0d1c1a08477001e00042ad859f072202942d385e50b02161414593e702ea065c1808307041e085409e829d0862028c08481010756048c25b843301b20e5c11892fb0ed100ee6838e4f1cba00ec72c414387d20c3a09fc1b5076647f2097c01f1c8503fe1f8924881ef4c243d590b6805708fc015401f81ee03fc00f8e6881ef04bc154805701fe007c74b95e504ca154475080f7178104be07f801f1b3d03fe09792d901fe015c04b8d9b007e4944af2826508ce2f941388bbc825f04bc07f80971cc904be02b809701fe4b6473e801104a25a5c635806f140d03fe07f812f1b2a4b645a1813f1cc104be07f92d90a9605ec02b8e6300225a5c73782590bfe165c8d640ff8a9605ec2cf81d2818f099401f40ab808e06fa049c5ff1fcd00860fd95ad2835007e1548057012e007c928927908ce10f4250802104ca57e4af280ab01fe04bc19395f904ca2ee4112831909a249e4af2826524a212840238669158e2b0c5e28b6f018e045407e911117864c6c173809301122b5c04a849a825f2edc88e8e6081ff49e492884a105825794afc82651cc62eec73981790b3e19a47428b19162a031c74181d30a8603fa055c2c108ce02ac0a18557177a44740d4812e82873f7411b81428583156c23b82c08157119c5ff8f9f1efe08dc88e814280430aa400f925108ce134402b8047012e365405581e7037e50940108d99172e0c9e0bc826f83c20f8c57b402180422e9470380f78bf604ba055cd950552007c02b80971b3602ac07b8d9724a2119c93c843d223a2e5a07bc3190416365c1128c4e8157365404b8057003e366c055859f0552366430682611b4a50dc2aa80f6815702ac6cc41f7836a0ecc8854143977a0e9caf540ab86ea09ba00fc0570552025c00f8d9d1cce02ac2ab8e8b0b3e050c0bc81d3acce51d20a1c047037e2efa055c1851cfd016e2738089105d00862ab8f6a803f016c5df8e7702f2015c03c80971d16399c2cf81431cfe155c1ab8225260a1d6c36690330a3e21c4010801f280e4c1c1ef87a503ee453c055414382f2) (ReplayFast.packedGroup 6 0xada1a2cb431e95023e1a880970a9e373c03bc1e1056d018e6c8854f06a2023c79480631e4e16e402485471a61018e2cc85fb207e46f479285e1068a34c40318f2b2cbe3c8a031c0490bf60a4c3388689096e01dc1d583a307ee018a047c0971c9636442a7835116863ad4722804b0c020c4c0b3808f02fe2ecc09c8d0486a337045a18f308693133ca1240e9a64203a4ae8834906ee14b41fb883a869b192caae413787d604da1a4c04b078e04548b382a3085a0caa1a2c3eb28050cf61ee93d682df0d640bf816f25e50c76993853285bb168c024847f0c5e0e920f2c3eb03ca1cfa144d11b259104a6000812884f300ec74e41d78c0230aa0d7c05d069905b659f810080bb0d1402e859f061a05e42a881d280bb0e4402e816c824b4d7c1f481e3024a09e20b6c03b177d052602e814180763a2a02ec05d2d0a02b601d815280bf0c542ae92bc80bb0d1401d82dd061a003c18a805d00be001c034814102923a5c18a803b001e001c2cf854b015a18041448169008e3602056c227015905266408cd519ba011c2a580ef188d050618a803b001e001c02f859f0292050477f80471af205b4297816882db077c1d9859f00760c5417591f120264ce42ae92bd201d05061d98669062a00ec00780070b3e152c05685ff0282011c0b48d7f0aba4af437d8d7a82d308b4115833c828300ec18a8f050aba4af437d8f00815b152c1d9859f001e005401d91f10f421e5c836831d258a1b5c845905709ee1574190832528c60d6c1ae84df097a1e1c3c086e703c24b4c0d581af02c202b40ba805902da2d940a04149862a00ec007800700be167c6408cd5008e311c1758cdb0aba4af41128cd680d300ec007831501fa38ba02ec34500760b74186834906a20d9c1d9836b00ba3d347a3829303ae0f740f0814880bb003c01d805d0f6653e4a80855d06ea07ec0ba806880bb0ecc2cf91f100ba569c2a1816900d10dae01d87fb1e9a18041134367807631b21b2c60128f10d4600f834d8076390a1a4c00f062a03f401f43458076399a193c03b1c5d0c761d9859f0a664b143aa83dd24ba4dfa186c03b1ca90c260da81a685bb00ec73b42b187720ac2160c31d0ede08ea158c5e106dd0a5e2cf85911f4909d62fd95011eee007c7a542258762178411242738bfe3f2a02bc3b1063900ee01d80112d2e015a12bc5f902cd094eac18e6483db16c465d40ff8c62473203ac3610766440202bc0ff04ae015c2a88e6f03c201d415b8eaa80eb01d401d41e78376485a02bc03b002203fc2ad825700ae09cc01d801103da09d4716827503ce38a432e8599007617fc008831503c238cc1d8825323e24ce4630405784ae155412c85ff01fe09d401d80110692156c7328597052e015c160429784ea399432e81e71cd64a247304275807600441a4855b07ea478481d84770d3d09ceac487bb06a1047608e8f9a84af00ec00881ed1c4903fe01d801103da03fa0a1d251297e49e207fce351c4a09642ff8e27019638c2078c1310211015e2338ad306a1015600880fe8077015401d8d0280ab015401d8e371c4e09cc712403b80764f6401d804b1036133c02b847108ee0f04562964f087203b60a181c481ab17442e681c90d35015601d856300aa0924266874301da0d14b5f405580761334b4085a500ae1d0c995881704ae185c0b195b302c900ee02a803b1a1d01be92884d1102d015602a803b01a9015601d806f00aa399407882738c021544047405580aa00ec198865d034201bc73282eb04e901561398331007657ac03782971cea3a3473281df2d2e10dc007843d00aa2ef214bc27300763a4a13ad5eb24a238b2139c06f007609cc12c85ff0aaa48c484594b51d1909ce01d8e6484c71664ab7406f8076394a02bc05700de1d4c36185b3087502962d180a484c3133c0259584820b08dc34494ba81e300ec74a408f8b2a0a4cb01405780de015c0478105246a03c2082ce4b1c72180471184cf285e392412c8b2a811b1674046408f80de015c0478d1b0c0216546858d070aa2340c267881b07564a32047c06f020a0984267825b285e003c13185950c0207942a88b2b0e32096404742639cba39342a681e3056d09862ca860104c2003c71281e50aa21c640bc8bb084c3165430083152d2e001c130829303c6556c82242618b2a18047b087a1211657046768ede820b01bc02b8e37099e096ca17800f1d56397c5e483a7046e369c8b98ea881e3096c68e406f8076390402b803b1a1e00ec0379697001e394c74a9561177a18040f28551242901be01d8e950c02394c0378b2a80af015c266809726561d0c23b8aef07da5afc07684531b25015e01d805681c7390400f8e5280af390402b8e5281470d9434a409f88a6596a01dc0a301c615742cb809f062a03c4685803b257a041201dc0a31a36180401d8d09044f0a4c16540e3844e00ec05185511a3217fc1308d1501c604b467440e3814600ec2a88d1904b217fc1308d150cba344c2cb830908ce1e848458ce92cea10ec21b8b4316fa12dc21e8d0b001e038a130c0a30b2e14cc3aa876f19d216b45a18d0a844f0984051822684c3028c01d8551013e09dc13040f1814603c2130c3911ac2346468d8d0904b216d41498735045e443411881ab02c908ee38e872d027d028e131859704e600ec0518261013e08ec0968da48477)) (q (ReplayFast.packedGroup 6 0x3f8c7f4907d041901fe74c805d06fe0674a8090d307562c0421083130f2e1ae401f800d04be01fa02ec02b084201742aa85571fc603040dc8fe6818303040bc85c705263fa2060cc1720fa306202ec421160201740dc8a0507561ecc0609019019e3092060c7b30f421b043cb906f036e490c61581931835017658084211d3254043cb906f036e490c613907d185500fe00c86f5071100ae733802b2072093c10f8421007e154402e819d0c860d4c1b5860101810176210821f005640e401f824f037a07c201fc3c7140a093c08785510336060480d8257202d00ae0d781491602087c210802b06ca06f40cd80dc8057087c21082330056152c02e8ff4805703a4015803e81d30524074423380ba3fda074c31301d206020f8c1f1060605ec35d8232860740442fc901483e31e5c90c906f03e10306060830329aa1c346254303a4320df41bc40c18f2e41bc0db8019248603020c0c19b0302053c119cd7d0bf2360210fc369033a087c3a987ff039e10b4181823315ca565a10fc369033a5a140c2821f06ea01fa10fc369033a49ac1eb84270466169c10f40c382a6030c18983cb0b460f144f087170ae2444a1e5ce671cfe0dee74582c18aae08ec1f1872b0ede51748a2833683fb3f840fe8d68851f0f2c58b40c388b6426c0ce95cd140a091c0619337218d063e31a9284814b063c0a980a5051d063e0c7815283fb152c942418f9cce49ac1d581851a220b0474540e980220dea05ec01104bd00c60188e4302a616a405e818f08860614a80858f1d3e07f473387a11c5e1b0407482a918d9110e2d480bd031e361c6c08d7d298e17e46ab903f20860aa462380e91a5111060b28163038a1acc08342a985265432147c42d055102f601a84410179069eb378bb6831f063c0d381fd8aae39fa0d3ce671c5e3a7ca8085a9160234447458e9b0526011c34481fd0ce240fc35c84b72086456c0d38c6d03560454888816502060aecaf741bf852658ca0c7c153051e344205ed09b2b9a063c10796708177155c8a6403182a6108405d85a90882540474f8fa70aa21f8401887a302ea058c0b08231035602f2035d0d3283e01ac45040bb8b26077c05d8551246606fc942444188b60674ae68a05048e15fc37c861c817702eca8085930aa24a12216c7530ffe10b21b9c1ab02ea1aea154c0e10ab60da44b9926b033a115c1544135862604d21b6c00d06d9037e2cb80de86cb00ec1b941af807606ba11ac59d06c900c62a88030804f17fc11a40018002009a21fc01d1b8910ce00694f287a30c648a3418f848e1242070c18f01c10ee626c825b09a902f62fc80bc805f165c017421b8aa2086a015c315005603f209ac0fd26520f4408a804300e204d497a4375822a0ed41ba83b8885b110c181442b95e252642964421803a1066721803b1c7d104e01d8e62882316642ca8f8a881b00ac0d1433f881a166c19f440d984216745ff440b8a0e04f2159c7570ec20aca203c60119b910162fd8cd8811f1b6c04744018bf63f221fec5530f410fe62ff8e9c852f0a5c7cc85931fed07fe0ff8de084731d0c285823887eb53ec2c9859d1e290fce3008ffc837b06f45b4437587a24ca4021831306ea045407e83b50f9a01c21f8c04b17250fbe3008da68713164c1c443ed8a9e49021f4c58b00cd0f9e2ce9634828b14d40a243df8bf6309a1edc5ff1afd0f5661983571fa10f0ea6995b921cd00ae22d819d21ce00aca6943c1889e42021dec1032cf6593a1ddc4cf27b21ac49eb43b9848a02de0e894c9016d0ed6185962721650ebe74281238b3a048a1d6d0e7095a5ac21d4c4d329fe040c288964e824f153c09343a78b2e0f8c29280de874b01242678475255a11fc56283a2873f0adc6d342bf8b2e0afa1cdc35724a249e4233843d22350e4e9ea852c872318042ff8fbc871f43fc9bb40b38166536a1c5c23f0e1d0e260db85bc870722a497f92a486f7097c01f4379836a337a1bbc58d0b3237921bac3d114090a9e0db82a705b506be0d78f9886e706bc7fe436b86d6405206fc54f01bd0dc609984d486df0a7415d80b686db02c4a7141bf837e40742fc902086d730ac3bd901a86cf16542cc8e7086bb0d541ab8c1c864716542cc8ee0863b180474f42d58a061352159c355064657820f1c3cd162d035e06b876a82870d5c18e41378ab2035a063c5590b09020e29084d480df01bc0a1401d803a38ea033c3570671018e676944b026d007606380630106390c68281e30b320074033843a818f018c0418e431a0a1664725860105a9019e2338066803b0e44268801c80c7020c721806305660e4406342b39c7a2ecc144c54f0565020e7208e430512388c0258acb099e392c6828293010610ea144ce230092390c18c813905110d6e26784390876128424385092d650a2672196af06b60a2472184cf00920d6c2a78601087610e4250843d08fe4f6c1d14289899e2fb41ab85990a9e10ec21c8467087a0a221adc0631c79020e233808286b30e1c09d4351a5ea3dc48884345a25e539a040c081090e1434081412588f214b2047d0430eda0492031c0631c8607e46c840639c82018c5a18e4280c736a403183491b8d018e71c8351011e018c2dc804b0092151c68e4063811e0d440f080970a9e166403183450bf60d647aa87a10d824ce475f80e919310d661a881e10a9e) (q (ReplayFast.packedGroup 6 0x14bc29885fb02d2086405e8f02805f023c01795cd02ea055484d81cb027e06640c981a481ff08ac07f4193ab9a05d42978531037a3e940c98fa2834b3e647fb8ff506aa03da0ccc13f0a5e14c400881bd1f01023e047802f805e004409f8401017217ec7fc901106aa08ec1f19616805f04fcb398155017214c42fd8ff9005e052c1f187290ed60eac1cc8f03096e0d420c9c355055d05560c98155027e06640d2852f0a6206f60f09232834b3e8c7cc966b196506660c995cd02ea426c0d5801110263e020c9c155027e17ec96c901082ab0554047c08f07f204fa0aac13f017204fc00881550bf610147fc83b30297052c11d415584e6023c200413f82aa064c2a8813f0ace06642cc803b1da906662a8813f0b3206940de815503261d0c995843d08ce06620d2c1550326154409f85670b3206920dec1550326154409f8567007606f42cc8ed4837b154409f859902aa064cb57874308ce169418c80910ace348480f8ede827f05540c985672d5e00ec0de813f02aa064c3a184670ace5abc0e78b471db24a1469541e7849218ec3a141cf82aa064c2b396af002206949428d22827f05540c985672d5e00ec09f81bd81823b5209fc15503264cac18c85a501221d0c233843d2d5e00443cc85330eb61d5419d83dd07420eac19287a10d821e64819813f1aa2407c7c441b980f2029c71641938aa2064a0d7c2d1267100c60bf8030835b114c429414787664a0c0a341a9a75a18a20d2c0111da5068601d8e2a833700ec73e4193832616640cd419d84761cac3b782d2833747fc0c9c1550076064c7314199965a39a20c9c155057e399205ec31501790616ae682470d262d4c00b418182c60dcc0b24171802600e202bcfa500ae355a0aac55102aa166473341558f421b04845813f1ccd03367518bc7019a3a920a0c2671a1104a60e0816082333e6c5ff82b91aa903a695d93912726509a02ac05520e1030e6328e691ebe39aa05dc3170b4a036c2bb861f0c36116413495b28147064407090b521665ac40e2408fab9a062c12380e10c9618143e2406b8aa200d62cc91fe8057166400cc1e102e500465a18019025e006401a80112ce601ac04280b902320b240a4808f0a5e17ec1ef8ff92022405c231871b253e00ac10c408f80d6004401a80850a5e02e40c280e8810b17ec7f24011802204bc00c4011814602141898011017502160a980a3003202142d281ce810b028c1b4855b01c200d4042897308ae198c2c381751cce04a413c81710e3638bc0a0808f1a2102ee12f8e2e810b021405d815507e238ba05dc06b0032021416482490626169404886a10176012453c943d07562bc4196835329be15443cc903f0f2a1e7c74082031d0502ee0428019059202ec71740a380d639fa042c019010a01ac0518e7d0302030c7784181836201ac7c78fe31ad215443e440a381461a8457640858626006403581810b2e064c2d0805f033202447c781fd1fc2078431e8085245a3bc20c9c1810626165c03581930292066c2a88e670f32518c8198d110022097c5e984631dfd066e03581810326165c2ac926b030a0f5c213961902ea060c10d8d5683273e3c66381e71fc5060e2a891fe830300640358ccf1f323f5c08c81e71fed05ee14c8a370386513a0adc6c1211604fa061c11505ce04d40558af1018504d602083cd2bfd01ae00c801f1c8600640358e2f026a0dec7334135808e134c2d294ff27d60fdc215815282471694062c09102a501ae00c801f084200d40358219003238bc00f8421006a01ac00f84212ce614c42ab85fb018a08ec05c40c586621cac3b7928f01763fe2035c0191c5e01ac20b801f084204d4688812302a20312091c5571f320a5c9424035824600d20a8c55728c501ae0358152817754941df86a1080653fa035c019003e1084717833100d602ec6ab82c11add01ae035811b8026096a062c297023502ee00c801f084201ac0f580bb02a20a3c06281df066207bc1608ccf18360fac4f441518aae068494240bb9f32165c05d403588b600d4b2d414f842e067a0a2c1450491048e22d819d2b9a091c94040e98a6203a208dc0bb1f3103a60b4821881bb0cdc395823a819f070c0d640c3a9a6102487340c1a50a3492052d03f2086069473240199686006203fc6010bf63eea02ec54b0aae3a0202ad085259d00fe147842a806302a416c92468033006401880a5018500c673381530842006403f803f006100be2ac802e807f01fcb3e82cd177d00c611382f919b900ae13580110aba06a402a852c803300640a880311d3100667338551084200fc02e803f005610840db80c100325404a7c819d01ba281200cc019019e09746bc40cf85b61c542c981b7019d03761a983ab02f616ea060c1b70336053ca8094f9033a28141a983ab0b7500fe060837f033a00ac990803f0842406c80b812319ad030601f807f08420b34612403f80fe00ac21085930f2e1ae4060837f21a606741d5825d007d03060db807f05b61c549218593030630aa03fd50103721eca015ce670aa21084580802b00ba030422d819d140a0d4c1d5831d036e1e5c3d08a3520de1e44360868700fe40540c98ff4818306dca80879720de0304067c11b02b6087415340c1a02a41f4808407f82f6056c2b782310c82187202ed00f046a406a015ce670056108402e807f0aae) (ReplayFast.packedGroup 6 0xc3c7ea87a102b63982001c05f06320c3c0138003010a01e402c80bd00ce028a03cc085004e00f403c40858342017a03cc05f07d22ec203ac05f004e01fc1f48bb6809b426c0d680b903920482001c02700be0c641878013009a00bc02a84c501c204548598075017a016403c803b0146019c7448e870126000a03ac115008e14d41ff844d0a5a02d44178071218210942138584809b017c18c8013061e038401d8027009a016405e87990a661d6c3aa8075014602147318e8901263a1a051c02717922edc5e38093852602a2042c011004e1e8436085330eaa02141ab834525920c841ee843d075603549a993350ba606ac0e18131014207640b980a507663192042c08506420d5c5b78bc317920aa45db4085aac616fc7328e9505523a3a03ac03b0c92133c3da92eb07ba11fc1d5844d064210d41a9846724420cec2c380851cc5013602f8013061e009c008804d069e017c01d85330eaa1dbc03a83e90336398c0a38c6880eb2ef45b78147176d013602380e10076168c267835b255a10ec21c847308fe14b41d18427084a031c0c580a30482034c18881310205004e02f803b0022004c02685571ce50136009802700221044009808b0022009c02f8013009a027c05d803b1aa23e0c7be81e517f50136009805f004e00440268075081e16740498eee81773f5494240a984b246b4906910c80eb004c03a808b8022342a03ac0110026009c02f830f1faa4a14026c013006b004473040138aa2004c02f803b004e00d404f804d007a022c03a80c08117013401a80130b32009c02f809f007a4a140338b7e809b017c009803b1daa009c009832300be00d404f802700fe004c3d087990d9e422c3ad8ed91a4205bc5e6403580be0c3c0098027009a00f401a40758b3a3bea02ec3e905590136013807f0026017c01d8ed500be0134013832280b30c64048404d80ce2f32018c03b063202a2016c5fb0c023fca009c02d00be0c6407e805f0076004a016c05f009a027c016803b00b900b6013805f0126013401d801101ae00b42cf8031018a0d2c6b58b8900ea3112018c59f004e03141a587a10a66422c3aa948d26fe31242318b6a805b00ec01695951ac20cfc04581ed00620472016c07f0076016405d802c81af017c01d8027201a035c06d80e91ac20cfc2ce81a9200503a61ae833900bd036e65881191f361b3c159404d80be00ec18c804d0153004c07e4059961e01fc6a98caf169a3e5c5fe83b3015241b483587a10a6612e425d83e10dae1d548fe805926fe0ad41af915281af3e347ef80ef1acd03160b49284805b01fc5c2802d16e902ee1ab82e90a660f943aa937f1885013602f809300be0c3c2a880272ac2017c05d80c5009a017c01d853303061dbc6a98395195d03161f1805f004e0ba406285fb0c0230da062c2bf00bd02f604882768177017c01d80272ac2403405e80bb23fe3e3205ed1ff17fd02ee8ff834507d6355205cc247038a06b2049c03b0235023e08486a709a9022e1ae83550b360f5202fc02700be54042978531037a552a043c307060a09040e3815e80bf399c113805e810b05d40b3405f804e3a7a02ac1150086578c888402f8482071c0b2402d87ca4be2013c13f005e00b401396af03ce17ec2ff852f0a623ee40b4834080a31d543b78146804f00bc013802d88a645cc84d95cd0cea5902013c13f0bf617fc017803b005a009c20a819d1f7100b6017813f005a01362fd803b1d0900b60178319005a16840488011027e17ec02f804d288a05d4042819d2002023c02a8051183d02162fd8e6c809b17ec043819d2002056c159402d805e04fc2fd803b1d0a00b4008802f027e17ec02f8319010a05840d5808b009a0674800808f06aa307c8e18051841635d2026cf9f1f6a3ebc026805104163572045c02d002200bc09f85fb00be0c642ac808b033a023c60f820b037235d2047c39b1c59022e2988f9f1f6a01341d8820b1aba035c8a040858bf60c640ba80850322082c045819d200201546ba408b9f3e0bdc6ae40858bf60214026819d1c5901367cf8fb518060f8c1d88342805b0044017813f0bf6017c01d802d19963fbc7ee8f9503c206ba016c011005e04fc2fd805f005a058c0b086e50426021c0ce804d06a60d540639000810f17ec047963d030d01360ce81e1200a18ac669402d802200bc09f85fb00be05d4045802d009a0994042404d8bf6024c0c3402d827e00bc008805f02ea0f64016927924a210f4233808f010e06746ba402d807607bc02683d1002600a401680250312577c2f7844d086204943de4093833a07848028cd305624002045c175002200bc09f85fb00be03840c8818b010a022c0b2824102420ffc21e808f033a3a42047cf9f2ca632e2045d0c325610216928839b08ce300c1378c1e80bf00ec7df8f87033a3f02017c02f027e14bc298805f010a091c0458093066a060412783da810b59cc164808480bf00bc2d2813f062e036c29785310662017c84d95cd048e022c19a855f0302061405d83da811700bc18b812280bf04fc01785a5062e0314b39405781d200e495d808b272100be09f80bd0172023c12395cd213600bc2978531037a05d47c783350292017c0aa82511aae042c02b4155841e0754ad983052772067a05ec199011d02e6047813f0a5e14c40de8f98811f00bc09f80850172)))) (q (q (ReplayFast.packedGroup 6 0xc0548d990006167c0438b9700ce365a043c0030b3e17ec0438e1b013e37c2043c5fb186a021c60740a9807602f2027c0c5009e000ca228175018e059a027c03b018a000c06980c701522e5c0278e1d1c0248a46f9404f8b3e000c06387a1211600ec3ce87e3172e013c14982b7221a19bc0ed81dd035636640b2937b0172093415282c505760b1c0868a451b4248a43448df08153000c063859f009e518c3ce87330fc6369c14982b70152443433781db03ba06ac364816502c24dec1188b49049a08bc0cf82a5058a4f540f180f50726035412a810c81ab13cc4ff83332812290c51587010cc5034e2cf8003018e1e848458463172d031e2fd86011c3d03162a8800e816716849f14057852a015a01bc19106da003401b405780ae4e44a2292bb04a2562a055c39d0656437c89f40a58a96155c6fc404d8b320132043c3b10295017e1058d1080bb03e40504013808207040598310801f004c007805d0076052402f83350592552a02fc149007617fc0018087007618042ff8531204215740b4955923c2360202ec035001e0294013800300ba017a052c013004e003c298800302d236640ce8e2d04ca33d201bc191283e56a49b8803723160a14a6e404983220084a0f400f806a004c0078049014a000c0558593018a034c6d9831b0c5a5492062c0ab0b3e03060018d9a8157021400980a501564a1405dc00319d101260098003009236f46d8859d017609749428cea817702941608e2c809302940098003015602ec05583f10092367205dc0a5000602ec6cc800302a2366a05dc00319e60b0467a40a580260294007c149001e096c19340a58006365c05d8003005a02946ce8599000606746cd87430ace119c5a38db4814b004c05d802d283e06ac0528003033a366c12e87430ace07d467540bb8006089c6d340a5800600ac6fb40498692028a009c0a5002617ec0018d9d0e42368a009c079009202ec00980030116030406280d3018e37840ff928519ed034e11c932a818f0f143398461227d0316060804900065abc6ce40c3a8c633ca024c0bb00920302051c04b018901260018d950006004c6cb80490146030c06383f52509031e00180131b2e012405180c30096063c062c4cf08821bacb1086c9020d030e61c8d01037e33ea051c3c513c20fc40b5835319d636c40d591c2809301240518da7189e06fc6d040c1806a004c0018d97017b000c6cc82c11b3502ee05280030e42367205cc25502fa501a052c0130115028e2d183c514f1024e6f087211bb5022e0018d96810f0b2470840798076009a009c013000600b401d8d9c805b000c6cc4013805a004c0138079073602160018d8e80f3004c02fc00307dd004e0168013004e017c01a40758006017202fc00300ce167c6cd805d8ace363a009c003002601745cf8baf02ee2e9202ec013000600d402e859d0b3e382202ec067004d00d60018d948027004c016c003172d004e0168027006a167400980031b7900d60168027000600d2026c1e1208100d61a2817307ba00f41f481df0f6a0124675402d8006315c0018b9f004e000c01680131b5900b601a8de5005a36b201ec05d0a6500d687f9676805b012c2d18142804f3674001c551004e017c01a8011005a3f54001403581460132001c011005a00d4001805f007a022c1328e28807b00440138079250a398201ac02d006a00440138410806b000c12e802d002200d49428d0a806b00d4016c03d00be00ec0138075004e017c01e80a300060c64105802d017647fc016403d80be009c026834f007a00b201bc16126e2462c01b402d810e0214016805f004e028cab08092814700bc12380bd26321a72049c02700fe000c02f8319010a082c0168e6524ee3422042c085010f104c02f40858006017c04282651c4d0216013805f009a00b41298084809b0c6422982472b9a45cc0d68363009a036407980fa810b00b4013807f0a6639943b78d09029a3192016c05f004e024c016802f010e0212016c0930006017c12e803b004e02e401680a32b26017c01d92851a19028e02f803b1cc6024e02f803b004e028c0178057010e1a7405e80a507ea024a05ec453048e1882052c02700be00bc0438e268147000c02f825d004e02e405280a3017714c405d40a3814a02f4051403d807a47fa05ec05f0b4609840138777059502e68b984cf0099029605185a300be098471340a380060974051802700be02e481c80a5017705a41a540a5a50a485c68a81bb1875028e02f80b900060974013807f004e40e43d087990a66422c3aa8d09028204dc06140038aa2000a04fc3b126d61d3c3a8875b0eda21c49318396810f133c02a407982ae103c7bf4075a072560c02b82628007000c01ec02706cd004e2c587b525d60f741d583428007004402f8003013e009c0098fd50f42422c73c8e6108c62ee2009c05f0006027c013834f0f42021c84580131c62118c5d8401380be000c04f8027069e021c0428533002600f40208079176e01d4156408780be009c001803d010e0154267806b00f3017c001809f0076009c03f8e651cd2069c731403d80be000c04f802700f2021401e805f0076415419c40798006004c023807900be027c0138093869e47fa03cc05f0006027c01d802700fe319429987551cd2398c5db836100ea050c9bf8e6480070044001802700be) (q (ReplayFast.packedGroup 6 0x14b40e8841d23bd01260068041008a081c13891df256e0e041e940458162003402081e905fa0bb40e8809d299e477a01ec0b1007a0bec41782ab299e41a201ec0b1001a010401e9571013500f6006804105de07a4103827123be10cc95b80e7070900de185820906d900d62a78f72805b06d48f7402780a214ca010c045022a133c1de4019811202d44568102802f011c09c40138aae1e648d6875b206605d48f392b703b20d4c992400f803e000c008843e800701e401a80031b3a003c0018d99002e02ec11d80850e56133c93a807a801f009c01080190636003c0628013002e000c6c780571a7200dc0698649099e00b421c843b02ca112c30a84870a460d62016c045099e04c4081843927f6112c0434021801e031400980d306020bf400b804500ae0c5c0018091009200842d2954d02ba00b4903811b023d00b600180c5001e005c02b801301a6006418d8049062e02442d283012a9a0354010815d1b3a0c5c04885a50c96156417e8045007a536c05a813b070e1a74016403d899e03c200cc027001e005c06283c10115004e00180191bc6000c00c8de10032004c2c580170006013c6d640138032004c2a880c5007a00ec12883350f3240cc0a0403d8032000c6f0803d0032004c00183911bc2014c00c8e63002e000c5a3846727b236b2029c0030032024c007401980f2004c00b8317003216942af9112807b01d400b4019804e006400b80130aa2000c029804f0b1600f49428ce880a7006400b80130aa2031402b83f523fe00f60b481f2803300640018d9e8033031412880031b3a005c00980c5062e003c1e0855f0492006410580170026031402b803d019a0964065403d82ce05fc5dc401980063882009c017018a004c0878013000600646f18de10006005c0628057001e37946ee83c12d0201746ed8deb19de0d5430084e08033000c0298e0b00a6000c00b80c500ae004c00c82011c1a37dc6f78a6f2d3a33da00cc003002e031402b800f06ee0c7c01e80191bed014e0018017018a1544b40805300ee3862029c017018a5a042a8801300ee005c062800f078202a402b80031c3a38046f9835500a603dc680817506d9017600b82010189004e05680c5002e05c40018017018a003c009806b04d20174705406b802e031400180131bc607846fc805706ee386430081728027000c6ca8017001e03140018013028a09a402e8ba702fe000c00b80c500ae38346f7960701ed004e0018d9d0006003c00b80c500ae02e40098b9702fe0e94035408788fe45c2035c003002e031402b8daf1b6e415407b40138782004a02ec4cd08e9004e11e82432ba2115402e838d0382004c05a860a80bb01141e395d108aa0e3423f82ef026a02d4aa9805d22e1013e32493e2805b19342258618802f030401680c500d6021c18a855b002e51140ba804f000600ec0558e12810f02b4035c00f018a000c03580d3014a021c351832f013e3662052c06b005a03140e59445001e021c0598573032d021e001802d00d603140e5941f288a05d40d88087014a3774055c29320610296300809f800600ac6ca40879c0237cc6f582d7175d01ae001800f018a00b40638087007a06c4ab080d91bee000c03583e31546378a043c003013e029400780c5005a031c0d880870c0202ac0618ddc8157000c045826d0056378a04fc00f000603140169445263208f412181cb013e3cdc1808215002643b41d58003001e031401680c70362558404386011b3e365ca818d98810f000c06d8dea807b1804709402d818200f403c802c809f00ec0018de0805b021c05580d7005a02ac043804f000603746f08557001e34e400180d92452518c5d380bd19ed0376027855728de022a06bc0031b32180400780d30006035c19786a31c25035e300800f01a606740018deb0d4637a2043c0ad00063684001804f014a035c6f78df71c16021c6f040d7809e02ac00180d71bb63774b118de281af000c06b809f033a37b46fc822519e5035e2c88003014a06745d18ded1bf20ec406b40db800602946f98e01010e3862055c079007a013c00180ab1bee036c1db8153001e000c06c8127174e012419782de81b7000c62d40d9800637ba055c04f015600b206bc0ff071d02ae06b80030156365a06bc003189d013e027802681570ec41f1865901560b7a06ac55915ba0d3205cc16501720a6a010c02102c1034e69c81c1025205940c5852a818f16843499319288a072c06385cf047a053a063c5a10d2651140e594830b9e06242f940bda83e072c01b40b98c9e514a055d27b0a4902a60c68c8a809f1c84007403d80063682007c0350aa2013c01e8057001d00f62a88003001e00f41bb80030152106c9428ce904a23662054c0030076366201ec04f001e000c0548377004e011400180ab250a00f45cb825d19d102aeb4080c68153003c027800306ee02a400180b90f321d6c0558d968153000c05480b98bf6031c0a28df08153000c94280a919e20eec67540a98152365a055c045078e574453c835301560cf419b40a9a10211241dd83c708fe4f5c26080b50e45013e01a85510182009c054804f0006518c67440a9807617ec0ce8e84809f0314027809f8632082a012c205004a4352043c35507c60372027c0c50006013c0439319288a072c2d080b316920a0c79b824d0ae60b1c2e740878076) (ReplayFast.packedGroup 6 0x1b4125830108b2091401194d2805f003400480010a420eb401883b9005200bc02d94d32d4e0aec22c824a8063002488882bb00a900be25983ad01a2003401480010a42002497a808307720f2402d82bb0dda0f0a012c28501510086000807d105e5ac41d680070a5a04cc064830b2159002601780248003000417e800922220a6402a40098a0a002200cc01321590026004800105fa008414c82f109cd002e17f82fd0052003412580ac801300a400082fd0602074417f8115008600e4a1383c92576132403882f30846008c29694d32d62116485f4001822a010c00c800b057a0a741d481150086006400681ab00160a4415e829d00ae00041d58e53006212dcb2785130205000601e8019001a00a408a804300160af414e80571a0e10840d58071009e0a8ca9281d1062201a400480fd0046394c00094d32d6208c411f845d0a42593c25b81590e261dbc8e483e51ed900f600c800d00520454021800b057a0a7402b82910356148cb2784b70d0619ec2698e5300620eac038804f085e17340e84031a0c63d72010c00d09aa015200cc1150042004c273836f0522006411881ab0102007c0ac80630e2100be00f8080804304cc006802900260064879823104a206ac08a804300d600bc01080a30a5a10f409a80b508ba01c430a83ab079e438421385890062007c885803d1ca500c600e8e3e804301ac01780290026006487982c304620454021852700622b044738287078612a40108071011203f403c8081801a00a4721402184a206ac2e48589004101e600f885c804300a4006827501620082018c029022a00c4a64840d014900be017803880d704cc006802900320b0c00981150086015426a80390112025403892bb266e2b14018845929a612cc30c4019802600a408a96b1075a01ac85993e706160c140e8838b053a139c00c813305b901ae0098029001a045401881cd0652439c08a804300e202d403581a315e20224173829d09cd01ae873800d015500be04a94fe8053000c012c00d1ca9008603b871502b2390a00cc00d22220dc4273400d822a010c0068567099e0084888810304ca0b8c1b7400d840a00ec08a8043005210f4228844d08a60094132801921aa01c40d583ab005e04c40998ad70062000c72981c11cb603840068035007b3d9c7b483831ec500d62fd807880630ed405b402f808604541028029089a009400c807104ca139c98d81032d160284170836e8033010c00c40258052114c22682050076045402180a700620094210802f035600f40388023017e5ac42968231098a4ab413b8034807b00bc01280a70052113401e80a700d60af4af7406b822a010c888800b098a0bf41808ad703a100f622681150086139c08184c515ae02ba017c0430052113401d811500fa14b426292ad010210ea012c031022a00bc0128160805f000c72980430062029c0148453089a00ec08a81ab005e12dc262852d017e00f201ac15920de00d403540b18aa20032057c2bd2a520a7203ec82f08524bd2014d0e729a60a141028115008600a441792f5015210a408184fb086d018e82186371c9900a6014811507fd00a693c90e70586015426284b70356534c102803b022a010c00980230052039c0388ad7015e0c040e880032b9a394c01ec0710756341c03187710d8200f4a0a807f00f902be14e800a815b439c055d3f72d6102a608a8043105e001c0449207215a0c04a8840a587a6013a051c13d00260a82027c115008601c410892f4800f010c4178023000d00b6027802c804f013c013409f809e041204ec04f07f9026e02791b0812f013c93b4093809e0c22048c04f02d1023e02781728117013c1754087809e074a042c04f28f101ee027951480f3013c8dc4077809e1e82035c04f0f2d019e027908280c7013c1cb4061993606dc8aa4037809e019a009c0090415001e00480068017041c205810080130024001806080132174002c00b05fe004c01b8057000a09ec13f939f00120c6418b84dd2d623672004c05706320024035400580c60c6400285370c7e06cc27a80eb152a06540a9406b815e38ba031c00506260c54145828d0caa194cb30403786320c5429b803700d618fc0d984810946111a01bc28b051a10ca009c0770aaa0c64721801f0bfe3a7c0228e668017013c0318319001600dc3d983151cfe25540094063801600dc03b8319062a39fc68880631d3d01de18c8e9c806f0c64097400b884200dc00580050012007c03b80b1022241a203bc01f006e00249cf807729a202ba03bc319273e007c01b8009062e0b940474037863238ba005c3191c86007c7178319000a0c4c18a8009062e07ac058800b00ee00dc098809d05aa43ea01bc0b103d22b04417803680ef0b8443a829c80eb013c2ab85d480d709fc13e843280bb133c025872116864fcc1dd80a2805f00bc02a40578006007c21040538d2e07241208117059d013e2cb804f00060d9c04b801f0b323cba028c1c3283d013e2cc8e4c8093384c0088fcc808b16743d0825905261b0439a812b154901061868e50807b28247ad400d8a8a153c7b7400b840200f4058800d00820114834809b0a220fec293841f0015011601b8044807b02c40068041007a0a0402482fb105e013c834809b0a225a22027c2070089012614080b1001a010402490690136213c28882fd0602))) (q (ReplayFast.packedGroup 5 0x15c0058011069e023a008c03b22e6133c089802080170c6400b80070aae002c8b994c1096e133c2338d0900f63992005c0070632005c02b8421002200042ab807f010a01d412c8e711a1239846328e6d1cd239bc04f80591cd6025c2d18e64800f00542108e4d000e00945ce92d50e4e41bc59c8e5b0e4245ccaf28bef096e133c01695651ca5001e6c980010016159c00395e51ca6018472d912d053d002e0008e5f052640bc393906f0036394c2678c6322e6002a00dce5f052640bc393906f0632005c6838033096e45cc72d8b39004d005600e8e4d003a005400d85671ca60d1c1448e4e803b155c014801c803738e4016902f0e4e41bc6c980271672396c39091731c9e133c00d8e52805b0a4c72f822d0526000c01d808f18321bcc7008f43000205e40168ccc8043394c72080211cfa366c74a85570002003c635402982f2021a012c02516e5009e6c9800118c500960008b9c804717f402240218032038a002c003000900660018e52801f1804046400d8a5e0242005cb391cb5001e02b80070ace3952003ce53000e003c005800d0031002e0058e5b0bf60afc00cc0011ba9003e00084d11ba900360079250800f364c0068e53000e341c72a800b24a202ccaf284670a86396c2fd809a800f00640068e53000e393c00583b300424a943b486d120ae411c7ba8023024e2fd2011c04700e6507c028817b035604c40b64021a4f202ccaf2843d0a8600d472d4019801a394c00580070cd2327465092510166119c2a182290bf6026c01b8d0704ca2dca006cc631ca6002c71c800d000e00847b2801904ea037a010c00b0b42494402c802108ce0bd41f6400d800e003472d80191ba257947b2400d8016001c2fd823701be0032010c0070b4204b402c806e8033019421e83a700150036a7a8067036a3d62005c30d1eda002c79080071ec6159c26892510166394c7ad85430032327c010800d1cb500862fd8026803349e492884a109a2001c014800f08c9002e0038f631eda159c93c8e53087a3d6c00581f7193e00046e9400f8b420394006d29927d1002e11b8dd3025a396a003c00b000e004400f8d908017395401d8b43001e364a003c007168600260018d92800f054c00380e102f6014c06786a5007d001e0018dd480030004417807d0012002c00696b10042001c27380990192008c17f80188047003400096b1000e0454010800906de139a006c031000201f4570800b8012000497a800d0a420eb40188083078e00bc01184e7004a534c22c800b0279009601184e7001a00240008521075a00c401283b8804700bc0068009000214841d68031077220bc01496a70576) (q (ReplayFast.packedGroup 4 0xfe2000c0150016002401480190012003c00a80070006075c6158bd300ee2e9c360800107ce2dda001c00b000e00240078003000a0034077805e801b00640038e9e8007000c004800f002a002c003801900361d5c03b82750c02101c0da8221010e003402492c302ea5394a7c81fb04ba0d4c9bf83f2803700540078007002231b200cc0570015005e0038d10802b1084001c00700063952007c0071ccd00262a8830d0011002e0038e548013153c73f8007800e000c02080070006364c00580270012006408981f91cb6393c2fd80de8013003c0048006801f002c2b3800700ba133c025803b0632000400785a306b610e4a4b80ed020e593c081801702620dba007c2610017001c0018e24800f00ec0038e2b000e38940038e27001608b4115804c8017001c0158e26800f00ec0038d99000e10645a1800b000e000401d8c691ce600443b88757028e39f432484cf049245cc1d78e888017104c003c00b1c76003c2ab808702f2002c0038319176e005cb64400f9c9a002e0058e391b26009c00887710eae00545a18e4f0566051c72b8e530ab2092472f854f001d0056aaf809d1cb9004638a86c11662088c049400b83c2001e003801b001600545db400b800e155c00580108037023c116822b206e40ba008cd911b2a007c1cf400b800e) (ReplayFast.packedGroup 1 0x180150012002c00780070002001403b8087002205e400680231852004c66d40058002001c00c800f0016002400b80ef01164082001c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37988 : (runProg 6 (evenMask 217) (s37988,get4 s37988 0) p37988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h83 h85 h89 h110 h114 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s37988 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3990,Z7805,(R u65 Z24 65)⟩,⟨(R u32 Z1218 32),Z4914,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),(R Z6823 u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z7264 u10 10),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨Z320,Z4202,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5432,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u75 75),(R (R Z6939 u13 13) u41 41),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u127 Z3147 127),(R (R Z7364 u11 11) u75 75),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R Z665 u73 73),Z4396,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z6206 u10 10) u41 41),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R Z7052 u10 10),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,(R (R Z7469 u13 13) u41 41),Z3460,Z3460⟩⟩,⟨⟨Z1005,Z4602,Z1005,Z1005⟩,⟨Z1863,Z6734,Z1863,Z1863⟩,⟨(R Z2675 u114 114),(R Z7157 u41 41),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3733,(R (R Z7645 u41 41) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4034,(R Z7832 u41 41),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 Z1258 25),Z5036,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u112 Z2064 112),Z6862,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7292 u10 10),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z350,Z4264,Z350,Z350⟩,⟨(R (R Z1517 u85 85) u89 89),Z5691,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6964 u41 41) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3249 127),(R (R Z7385 u11 11) u75 75),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4438,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6267 u11 11) u41 41) u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7070 u13 13) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R Z7492 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z1041,Z4662,Z1041,Z1041⟩,⟨Z1918,(R Z6754 u10 10),Z1918,Z1918⟩,⟨(R u113 Z2712 113),(R (R (R Z7183 u10 10) u11 11) u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3774,(R Z7666 u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,Z5136,Z1350,Z1350⟩,⟨Z2153,(R Z6888 u83 83),Z2153,Z2153⟩,⟨Z3052,(R (R Z7312 u11 11) u75 75),Z3052,Z3052⟩⟩,⟨⟨Z398,Z4300,Z398,Z398⟩,⟨(R u96 Z1549 96),Z5958,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6996,Z2332,Z2332⟩,⟨Z3328,(R (R (R Z7411 u13 13) u83 83) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4494,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1800,(R Z6351 u83 83),Z1800,Z1800⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),Z7093,(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3615,Z7534,Z3615,Z3615⟩⟩,⟨⟨Z1133,Z4734,Z1133,Z1133⟩,⟨Z1953,(R (R Z6773 u11 11) u75 75),Z1953,Z1953⟩,⟨Z2768,(R (R Z7203 u10 10) u85 85),Z2768,Z2768⟩,⟨Z3831,Z7745,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z277,Z4134,Z277,Z277⟩,⟨(R (R Z1411 u75 75) u83 83),Z5198,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R Z2185 u110 110),(R (R (R Z6917 u11 11) u13 13) u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3100 u128 128),(R (R (R Z7333 u11 11) u75 75) u85 85),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z590 u11 11),Z4346,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1600 96),(R Z6054 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),Z7024,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,(R (R Z7433 u13 13) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4554,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1834,(R Z6543 u41 41),Z1834,Z1834⟩,⟨Z2628,(R Z7117 u85 85),Z2628,Z2628⟩,⟨Z3651,(R (R Z7576 u83 83) u85 85),Z3651,Z3651⟩⟩,⟨⟨(R u55 Z1161 55),Z4789,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z1981,Z6796,Z1981,Z1981⟩,⟨(R u55 Z2841 55),(R (R (R Z7231 u10 10) u41 41) u85 85),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3869,(R Z7776 u41 41),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4002,Z7811,(R u65 Z30 65)⟩,⟨(R u96 Z1232 96),Z4942,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6840,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R Z7271 u10 10),Z2962,Z2962⟩⟩,⟨⟨Z331,Z4218,Z331,Z331⟩,⟨(R u96 Z1456 96),Z5524,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u75 75),(R Z6944 u13 13),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3163,(R (R Z7369 u11 11) u75 75),Z3163,Z3163⟩⟩,⟨⟨(R Z670 u73 73),Z4404,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),(R (R (R Z6241 u11 11) u75 75) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7056 u11 11) u75 75) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7474 u13 13),Z3465,Z3465⟩⟩,⟨⟨Z1027,Z4622,Z1027,Z1027⟩,⟨Z1867,Z6739,Z1867,Z1867⟩,⟨(R Z2680 u114 114),Z7170,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3756,(R Z7650 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z175,Z4050,Z7852,Z175⟩,⟨(R u25 Z1267 25),Z5052,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨(R u112 Z2071 112),(R Z6867 u41 41),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3020 u63 63),(R (R (R Z7297 u11 11) u13 13) u75 75),(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z354,Z4272,Z354,Z354⟩,⟨(R u32 Z1521 32),Z5764,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R Z6969 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R Z7396 u11 11) u75 75),(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4450,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R Z1759 u114 114),(R (R Z6286 u11 11) u75 75),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7075 u13 13) u41 41),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,(R Z7498 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4680,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1923,(R Z6758 u10 10),Z1923,Z1923⟩,⟨Z2734,(R (R Z7188 u10 10) u13 13),Z2734,Z2734⟩,⟨Z3799,(R (R Z7671 u41 41) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1354 u89 89),Z5150,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2164,Z6895,Z2164,Z2164⟩,⟨Z3078,(R (R Z7318 u11 11) u75 75),Z3078,Z3078⟩⟩,⟨⟨Z404,Z4316,Z404,Z404⟩,⟨(R u96 Z1559 96),(R Z5977 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2336,Z7004,Z2336,Z2336⟩,⟨Z3339,(R (R Z7417 u13 13) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4506,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1812,(R Z6426 u83 83),Z1812,Z1812⟩,⟨(R u49 Z2578 49),(R (R Z7100 u41 41) u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3619,(R Z7547 u41 41),Z3619,Z3619⟩⟩,⟨⟨Z1139,Z4743,Z1139,Z1139⟩,⟨Z1960,(R (R Z6778 u11 11) u75 75),Z1960,Z1960⟩,⟨Z2776,(R Z7209 u10 10),Z2776,Z2776⟩,⟨Z3852,(R Z7751 u41 41),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z288,Z4150,Z288,Z288⟩,⟨(R u32 Z1418 32),Z5273,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2206,(R (R Z6923 u11 11) u75 75),Z2206,Z2206⟩,⟨Z3105,(R (R (R Z7337 u11 11) u75 75) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z607,Z4354,Z607,Z607⟩,⟨(R u96 Z1604 96),Z6114,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,(R Z7448 u13 13),Z3432,Z3432⟩⟩,⟨⟨Z943,Z4562,Z943,Z943⟩,⟨Z1847,Z6666,Z1847,Z1847⟩,⟨Z2647,(R Z7138 u41 41),Z2647,Z2647⟩,⟨Z3661,(R Z7592 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4818,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u55 Z1993 55),Z6800,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2882,(R (R Z7236 u10 10) u85 85),Z2882,Z2882⟩,⟨Z3875,(R Z7781 u41 41),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4014,(R Z7820 u41 41),(R u65 Z127 65)⟩,⟨(R u96 Z1241 96),Z4977,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6849 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R (R Z7276 u10 10) u41 41),Z2984,Z2984⟩⟩,⟨⟨Z336,Z4234,Z336,Z336⟩,⟨Z1466,Z5549,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z6951,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R (R Z7374 u11 11) u75 75),Z3184,Z3184⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4414,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R (R Z6246 u11 11) u75 75) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2436 112),(R (R (R Z7061 u11 11) u41 41) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R Z7480 u13 13),Z3491,Z3491⟩⟩,⟨⟨Z1031,Z4636,Z1031,Z1031⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,⟨(R u49 Z2687 49),(R (R (R Z7174 u10 10) u11 11) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3761,(R Z7654 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z185,Z4062,Z185,Z185⟩,⟨Z1307,Z5078,Z1307,Z1307⟩,⟨Z2079,Z6872,Z2079,Z2079⟩,⟨(R u127 Z3030 127),(R (R (R Z7301 u11 11) u13 13) u75 75),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z380,Z4280,Z380,Z380⟩,⟨(R u32 Z1531 32),Z5784,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z6974 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),(R Z7401 u13 13),(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨Z764,Z4470,Z764,Z764⟩,⟨Z1765,(R Z6310 u13 13),Z1765,Z1765⟩,⟨(R u49 Z2499 49),(R Z7082 u83 83),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3531,(R (R Z7505 u41 41) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z1099,Z4696,Z1099,Z1099⟩,⟨Z1930,(R (R (R Z6764 u11 11) u13 13) u75 75),Z1930,Z1930⟩,⟨Z2748,(R (R Z7193 u10 10) u13 13),Z2748,Z2748⟩,⟨Z3820,(R Z7676 u85 85),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z261,Z4098,Z261,Z261⟩,⟨(R Z1358 u89 89),Z5158,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2171,(R (R Z6902 u10 10) u13 13),Z2171,Z2171⟩,⟨Z3086,(R (R (R Z7323 u11 11) u75 75) u83 83),Z3086,Z3086⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨Z1572,Z6005,Z1572,Z1572⟩,⟨Z2340,Z7011,Z2340,Z2340⟩,⟨Z3372,(R (R Z7422 u13 13) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z883,Z4522,Z883,Z883⟩,⟨Z1817,(R Z6470 u85 85),Z1817,Z1817⟩,⟨(R u55 (R u49 Z2588 49) 55),(R Z7108 u85 85),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3635,Z7555,Z3635,Z3635⟩⟩,⟨⟨(R Z1143 u85 85),Z4758,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1969,(R Z6784 u13 13),Z1969,Z1969⟩,⟨(R Z2783 u114 114),(R (R Z7217 u10 10) u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3859,Z7758,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4164,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1425 32),Z5335,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R (R Z6927 u11 11) u75 75),Z2217,Z2217⟩,⟨Z3130,(R (R (R Z7342 u11 11) u75 75) u85 85),Z3130,Z3130⟩⟩,⟨⟨(R Z614 u75 75),Z4374,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6138,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2364 48),(R Z7043 u10 10),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R (R Z7454 u13 13) u41 41),Z3437,Z3437⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4574,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1852,Z6717,Z1852,Z1852⟩,⟨Z2660,Z7146,Z2660,Z2660⟩,⟨Z3670,(R Z7602 u83 83),Z3670,Z3670⟩⟩,⟨⟨Z1201,Z4861,Z1201,Z1201⟩,⟨Z2010,(R Z6809 u83 83),Z2010,Z2010⟩,⟨(R (R Z2890 u119 119) u128 128),(R Z7254 u10 10),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,⟨Z3879,Z7794,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4022,(R Z7825 u41 41),Z159⟩,⟨(R u96 Z1247 96),Z5017,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6855,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7282 u10 10),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z346,Z4254,Z346,Z346⟩,⟨Z1508,Z5570,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z6958,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (R Z7378 u11 11) u41 41) u75 75),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z705,Z4430,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6259 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z7066 u11 11) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7487 u13 13),Z3500,Z3500⟩⟩,⟨⟨(R Z1037 u83 83),Z4650,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6749 u10 10) u13 13),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R (R (R Z7179 u10 10) u11 11) u75 75),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3767,(R (R Z7660 u41 41) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4070,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1333 u10 10),Z5107,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6884 u10 10),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3035,(R (R (R Z7307 u11 11) u75 75) u83 83),Z3035,Z3035⟩⟩,⟨⟨Z386,Z4288,Z386,Z386⟩,⟨(R u32 Z1535 32),Z5839,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,(R Z6979 u85 85),Z2303,Z2303⟩,⟨Z3318,(R Z7406 u13 13),Z3318,Z3318⟩⟩,⟨⟨(R Z773 u75 75),Z4482,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z6338 u13 13),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u113 Z2514 113),(R Z7088 u41 41),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7525,Z3566,Z3566⟩⟩,⟨⟨Z1104,Z4714,Z1104,Z1104⟩,⟨Z1943,(R (R Z6769 u11 11) u75 75),Z1943,Z1943⟩,⟨(R Z2755 u50 50),(R (R Z7199 u10 10) u13 13),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3825,(R Z7685 u85 85),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4114,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u25 Z1375 25),Z5174,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2178,(R Z6907 u10 10),Z2178,Z2178⟩,⟨Z3093,(R (R (R Z7327 u11 11) u75 75) u83 83),Z3093,Z3093⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4336,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1577 32),Z6030,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2344 u110 110),(R Z7019 u41 41),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,(R (R Z7428 u13 13) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4538,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6490 u85 85),Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7112 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3642,(R (R Z7568 u83 83) u85 85),Z3642,Z3642⟩⟩,⟨⟨Z1148,Z4766,Z1148,Z1148⟩,⟨(R Z1975 u110 110),(R Z6791 u13 13),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u55 Z2809 55) u63 63),(R (R Z7224 u10 10) u83 83),(R (R u55 Z2809 55) u63 63),(R (R u55 Z2809 55) u63 63)⟩,⟨Z3863,Z7770,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z300,Z4182,Z300,Z300⟩,⟨(R u32 Z1432 32),Z5378,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R (R Z6933 u13 13) u83 83),Z2227,Z2227⟩,⟨Z3139,(R (R Z7356 u11 11) u75 75),Z3139,Z3139⟩⟩,⟨⟨Z648,Z4386,Z648,Z648⟩,⟨(R u32 Z1640 32),(R (R Z6174 u10 10) u13 13),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R Z7047 u10 10),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R Z7459 u13 13),Z3454,Z3454⟩⟩,⟨⟨Z992,Z4590,Z992,Z992⟩,⟨Z1857,Z6725,Z1857,Z1857⟩,⟨Z2671,(R Z7152 u41 41),Z2671,Z2671⟩,⟨Z3710,(R Z7618 u83 83),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1210 32),Z4885,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R Z6817 u83 83),Z2021,Z2021⟩,⟨(R u49 Z2898 49),(R Z7259 u10 10),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3978,(R Z7800 u41 41),Z3978,Z3978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3994,Z7807,(R u65 Z26 65)⟩,⟨(R u32 Z1219 32),Z4923,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2028 u119 119),(R Z6826 u85 85),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2946,(R (R Z7265 u10 10) u41 41),Z2946,Z2946⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4206,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5450,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),(R Z6940 u13 13),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3151,(R (R Z7365 u11 11) u75 75),Z3151,Z3151⟩⟩,⟨⟨(R Z666 u73 73),Z4398,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1646 96),(R Z6227 u10 10),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z7053 u11 11) u13 13) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R (R Z7471 u13 13) u41 41),Z3462,Z3462⟩⟩,⟨⟨Z1010,Z4606,Z1010,Z1010⟩,⟨Z1864,(R Z6735 u83 83),Z1864,Z1864⟩,⟨(R Z2676 u114 114),Z7158,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3735,(R Z7646 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z172,Z4036,Z7835,Z172⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5038,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u112 Z2065 112),(R Z6863 u41 41),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R (R (R Z7293 u11 11) u13 13) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z351,Z4266,Z351,Z351⟩,⟨(R (R Z1518 u85 85) u89 89),Z5757,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6965 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3250 127),(R (R Z7386 u11 11) u75 75),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4442,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6270 u11 11) u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7072 u13 13),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,(R (R Z7494 u41 41) u83 83),Z3512,Z3512⟩⟩,⟨⟨Z1044,Z4666,Z1044,Z1044⟩,⟨Z1919,(R Z6755 u10 10),Z1919,Z1919⟩,⟨(R u113 Z2713 113),(R (R (R Z7185 u10 10) u11 11) u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,(R (R Z7667 u41 41) u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4080,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,Z5145,Z1351,Z1351⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6889 u85 85),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3054,(R (R (R Z7313 u11 11) u41 41) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z400,Z4302,Z400,Z400⟩,⟨(R u96 Z1556 96),(R (R Z5965 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,Z6998,Z2333,Z2333⟩,⟨Z3333,(R (R Z7413 u13 13) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4498,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1801,(R Z6354 u85 85),Z1801,Z1801⟩,⟨Z2575,(R Z7097 u83 83),Z2575,Z2575⟩,⟨Z3616,Z7538,Z3616,Z3616⟩⟩,⟨⟨Z1134,Z4737,Z1134,Z1134⟩,⟨Z1954,(R (R Z6774 u11 11) u75 75),Z1954,Z1954⟩,⟨Z2770,(R Z7205 u10 10),Z2770,Z2770⟩,⟨Z3832,Z7746,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5225,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R Z2187 u110 110),(R (R (R Z6919 u11 11) u75 75) u83 83),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3101 u128 128),(R (R (R Z7334 u11 11) u75 75) u85 85),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z591 u10 10),Z4348,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1601 96),Z6066,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z7028,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z7444 u13 13),Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4556,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1843,Z6578,Z1843,Z1843⟩,⟨Z2637,Z7129,Z2637,Z2637⟩,⟨Z3656,(R Z7588 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u55 Z1164 55),Z4804,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u55 Z1989 55),Z6797,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2866,(R (R Z7232 u10 10) u85 85),Z2866,Z2866⟩,⟨Z3870,(R Z7777 u41 41),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4006,Z7815,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u96 Z1235 96),Z4945,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6841 u41 41),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R (R Z7272 u10 10) u41 41),Z2965,Z2965⟩⟩,⟨⟨Z333,Z4222,Z333,Z333⟩,⟨(R u96 Z1457 96),Z5543,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R Z6946 u83 83),Z2242,Z2242⟩,⟨Z3179,(R (R (R Z7370 u11 11) u41 41) u75 75),Z3179,Z3179⟩⟩,⟨⟨Z671,Z4406,Z671,Z671⟩,⟨(R u96 Z1652 96),(R (R (R Z6242 u11 11) u75 75) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7058 u11 11) u75 75),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3467,(R Z7476 u13 13),Z3467,Z3467⟩⟩,⟨⟨Z1028,Z4626,Z1028,Z1028⟩,⟨Z1868,Z6740,Z1868,Z1868⟩,⟨Z2681,Z7171,Z2681,Z2681⟩,⟨Z3758,(R Z7651 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z176,Z4054,Z176,Z176⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5062,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u112 Z2073 112),(R Z6868 u41 41),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3021 u63 63),(R (R (R Z7298 u11 11) u13 13) u75 75),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z377,Z4274,Z377,Z377⟩,⟨(R u32 Z1522 32),Z5766,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R Z6970 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R u127 (R Z3259 u119 119) 127) u128 128),(R (R Z7397 u11 11) u75 75),(R (R u127 (R Z3259 u119 119) 127) u128 128),(R (R u127 (R Z3259 u119 119) 127) u128 128)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4454,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6290 u11 11) u75 75),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2485 112),(R Z7076 u13 13),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,(R Z7500 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z1095,Z4682,Z1095,Z1095⟩,⟨Z1924,(R Z6761 u10 10),Z1924,Z1924⟩,⟨Z2742,(R (R (R Z7189 u10 10) u13 13) u83 83),Z2742,Z2742⟩,⟨Z3800,(R (R Z7672 u41 41) u85 85),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4090,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1355 u89 89),Z5151,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2165,Z6896,Z2165,Z2165⟩,⟨Z3080,(R (R Z7319 u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨Z405,Z4318,Z405,Z405⟩,⟨(R u96 Z1560 96),(R Z5978 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2337,Z7006,Z2337,Z2337⟩,⟨Z3351,(R (R Z7418 u13 13) u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4514,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1813,(R Z6458 u85 85),Z1813,Z1813⟩,⟨(R u49 Z2579 49),(R Z7101 u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R Z7549 u41 41),Z3620,Z3620⟩⟩,⟨⟨Z1140,Z4744,Z1140,Z1140⟩,⟨Z1962,(R (R Z6780 u13 13) u83 83),Z1962,Z1962⟩,⟨Z2780,(R Z7210 u10 10),Z2780,Z2780⟩,⟨Z3854,(R Z7752 u41 41),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z289,Z4154,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5330,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2211 u11 11) u41 41),(R (R Z6924 u11 11) u75 75),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3115,(R (R (R Z7338 u11 11) u75 75) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z611,Z4358,Z611,Z611⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6118 u83 83),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2361 48),(R (R Z7038 u10 10) u13 13),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,(R Z7450 u13 13),Z3433,Z3433⟩⟩,⟨⟨Z954,Z4564,Z954,Z954⟩,⟨Z1848,Z6713,Z1848,Z1848⟩,⟨Z2648,Z7139,Z2648,Z2648⟩,⟨Z3663,(R Z7597 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4822,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u55 Z1996 55),Z6804,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2885,(R (R Z7237 u10 10) u85 85),Z2885,Z2885⟩,⟨Z3876,Z7782,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4016,(R Z7821 u41 41),(R (R Z139 u75 75) u83 83)⟩,⟨(R u96 Z1242 96),Z5013,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6850,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,(R (R Z7277 u10 10) u41 41),Z2985,Z2985⟩⟩,⟨⟨Z343,Z4238,Z343,Z343⟩,⟨(R u25 Z1484 25),Z5562,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R u48 Z2249 48),(R Z6952 u41 41),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3189,(R (R Z7375 u11 11) u75 75),Z3189,Z3189⟩⟩,⟨⟨(R Z697 u10 10),Z4416,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6254 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7062 u11 11) u75 75),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3495,(R Z7481 u13 13),Z3495,Z3495⟩⟩,⟨⟨Z1034,Z4638,Z1034,Z1034⟩,⟨Z1873,Z6745,Z1873,Z1873⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3763,(R Z7655 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,⟨(R u25 Z1309 25),Z5091,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2110,Z6873,Z2110,Z2110⟩,⟨(R u127 Z3031 127),(R (R (R Z7302 u11 11) u13 13) u75 75),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z382,Z4282,Z382,Z382⟩,⟨(R u32 Z1532 32),Z5800,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z6975 u41 41) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7402 u13 13),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z765,Z4474,Z765,Z765⟩,⟨Z1770,(R Z6313 u13 13),Z1770,Z1770⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7083 u85 85),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3559,(R Z7506 u85 85),Z3559,Z3559⟩⟩,⟨⟨Z1100,Z4698,Z1100,Z1100⟩,⟨Z1931,(R (R Z6765 u11 11) u75 75),Z1931,Z1931⟩,⟨Z2749,(R (R (R Z7195 u10 10) u13 13) u41 41),Z2749,Z2749⟩,⟨Z3821,(R Z7677 u85 85),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z262,Z4102,Z262,Z262⟩,⟨Z1360,Z5163,Z1360,Z1360⟩,⟨Z2172,(R Z6903 u10 10),Z2172,Z2172⟩,⟨Z3087,(R (R (R Z7324 u11 11) u75 75) u83 83),Z3087,Z3087⟩⟩,⟨⟨Z504,Z4330,Z504,Z504⟩,⟨(R u32 Z1573 32),Z6006,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,Z7013,Z2341,Z2341⟩,⟨Z3375,(R (R Z7424 u13 13) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z894,Z4526,Z894,Z894⟩,⟨Z1818,(R Z6474 u85 85),Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z7109 u85 85),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3637,Z7556,Z3637,Z3637⟩⟩,⟨⟨(R Z1144 u85 85),Z4759,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1971 u110 110),(R (R Z6786 u13 13) u41 41),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2785 u114 114),(R (R Z7218 u10 10) u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3860,Z7760,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4166,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1426 32),Z5374,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,(R (R Z6929 u11 11) u75 75),Z2218,Z2218⟩,⟨(R u127 Z3133 127),(R (R Z7353 u11 11) u75 75),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R Z616 u75 75),Z4378,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1636 32),(R Z6142 u41 41),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,(R Z7044 u10 10),Z2401,Z2401⟩,⟨Z3439,(R Z7455 u13 13),Z3439,Z3439⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4576,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1853,(R Z6718 u83 83),Z1853,Z1853⟩,⟨Z2661,Z7147,Z2661,Z2661⟩,⟨Z3675,(R Z7603 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1203 32),Z4862,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,(R Z6810 u83 83),Z2014,Z2014⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7256 u10 10),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,⟨Z3881,Z7795,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4024,(R Z7826 u41 41),Z160⟩,⟨Z1250,Z5019,Z1250,Z1250⟩,⟨(R u48 Z2050 48),(R Z6856 u41 41),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7284 u10 10),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z347,Z4258,Z347,Z347⟩,⟨(R (R Z1513 u85 85) u89 89),Z5575,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6959 u83 83) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7380 u11 11) u41 41) u75 75),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z714,Z4432,Z714,Z714⟩,⟨Z1712,(R (R Z6262 u11 11) u75 75),Z1712,Z1712⟩,⟨(R u48 Z2459 48),(R (R Z7067 u11 11) u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3501,(R Z7488 u13 13),Z3501,Z3501⟩⟩,⟨⟨(R Z1038 u83 83),Z4654,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1899,(R Z6750 u10 10),Z1899,Z1899⟩,⟨(R u49 Z2698 49),(R (R (R Z7180 u10 10) u11 11) u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3769,(R Z7661 u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4072,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1347,Z5108,Z1347,Z1347⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z6885 u11 11) u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u127 Z3042 127),(R (R (R Z7308 u11 11) u75 75) u85 85),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z389,Z4290,Z389,Z389⟩,⟨(R u96 Z1546 96),Z5848,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,(R Z6981 u85 85),Z2309,Z2309⟩,⟨Z3320,(R Z7408 u13 13),Z3320,Z3320⟩⟩,⟨⟨Z774,Z4484,Z774,Z774⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z6342 u13 13),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u113 Z2516 113),Z7089,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,Z7526,Z3595,Z3595⟩⟩,⟨⟨Z1105,Z4716,Z1105,Z1105⟩,⟨Z1945,(R (R Z6770 u11 11) u75 75),Z1945,Z1945⟩,⟨(R Z2757 u50 50),(R (R Z7200 u10 10) u13 13),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3828,(R Z7686 u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4126,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5176,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2182,(R (R Z6910 u10 10) u41 41),Z2182,Z2182⟩,⟨Z3094,(R (R (R Z7329 u11 11) u75 75) u83 83),Z3094,Z3094⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4338,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),(R Z6035 u10 10),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u110 110),(R Z7020 u41 41),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,(R (R Z7429 u13 13) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4540,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1830,Z6533,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z7113 u85 85),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3644,(R (R Z7569 u83 83) u85 85),Z3644,Z3644⟩⟩,⟨⟨Z1149,Z4768,Z1149,Z1149⟩,⟨(R Z1976 u110 110),(R Z6792 u13 13),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u55 Z2810 55),(R (R Z7228 u10 10) u85 85),(R u55 Z2810 55),(R u55 Z2810 55)⟩,⟨Z3864,Z7771,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z308,Z4190,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5379,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R (R Z6934 u13 13) u85 85),Z2229,Z2229⟩,⟨Z3141,(R (R Z7360 u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨Z653,Z4390,Z653,Z653⟩,⟨(R u32 Z1642 32),(R (R Z6182 u10 10) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R Z7048 u10 10),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,(R Z7460 u13 13),Z3455,Z3455⟩⟩,⟨⟨Z993,Z4594,Z993,Z993⟩,⟨Z1858,Z6726,Z1858,Z1858⟩,⟨Z2672,(R Z7153 u41 41),Z2672,Z2672⟩,⟨Z3715,(R Z7630 u83 83),Z3715,Z3715⟩⟩,⟨⟨(R u32 Z1212 32),Z4887,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2024 u119 119),(R Z6819 u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 (R u25 Z2902 25) 49),(R Z7260 u10 10),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,⟨Z3982,(R Z7801 u41 41),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3996,Z7809,(R u65 Z27 65)⟩,⟨(R u32 Z1221 32),Z4929,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2029 u119 119),(R Z6828 u85 85),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2958,(R Z7267 u10 10),Z2958,Z2958⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4210,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5464,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u75 75),(R Z6941 u13 13),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3156 u121 121),(R (R Z7367 u11 11) u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4400,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7054 u11 11) u75 75),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3463,(R (R Z7472 u13 13) u41 41),Z3463,Z3463⟩⟩,⟨⟨Z1014,Z4610,Z1014,Z1014⟩,⟨Z1865,(R Z6736 u85 85),Z1865,Z1865⟩,⟨(R Z2677 u114 114),Z7160,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3739,(R Z7647 u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z173,Z4038,Z7842,Z173⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5040,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u112 Z2067 112),(R Z6864 u41 41),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),Z3009,Z3009⟩⟩,⟨⟨Z352,Z4268,Z352,Z352⟩,⟨Z1519,Z5759,Z1519,Z1519⟩,⟨(R u112 Z2274 112),(R Z6966 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3253 127),(R (R Z7390 u11 11) u75 75),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z724,Z4444,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6274 u11 11) u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7073 u13 13),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3515,(R Z7495 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4674,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1920,(R Z6756 u10 10),Z1920,Z1920⟩,⟨(R u113 Z2724 113),(R (R (R Z7186 u10 10) u11 11) u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3794,(R (R Z7668 u41 41) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4082,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z5146,Z1352,Z1352⟩,⟨(R (R Z2159 u10 10) u41 41),Z6892,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3075,(R (R Z7314 u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z401,Z4306,Z401,Z401⟩,⟨(R u96 Z1557 96),(R (R Z5966 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2334,Z6999,Z2334,Z2334⟩,⟨Z3335,(R (R Z7414 u13 13) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4500,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,(R (R Z6402 u83 83) u85 85),Z1808,Z1808⟩,⟨(R u55 (R u49 Z2576 49) 55),(R Z7098 u83 83),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3617,Z7541,Z3617,Z3617⟩⟩,⟨⟨Z1137,Z4741,Z1137,Z1137⟩,⟨Z1956,(R (R Z6776 u11 11) u75 75),Z1956,Z1956⟩,⟨Z2774,(R Z7206 u10 10),Z2774,Z2774⟩,⟨Z3847,Z7747,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z283,Z4142,Z283,Z283⟩,⟨Z1413,Z5269,Z1413,Z1413⟩,⟨(R Z2188 u110 110),(R (R (R Z6920 u11 11) u75 75) u85 85),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3103 u128 128),(R (R (R Z7335 u11 11) u75 75) u85 85),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z605,Z4350,Z605,Z605⟩,⟨(R u127 (R u96 Z1602 96) 127),(R (R Z6106 u11 11) u75 75),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2352 48),Z7029,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R (R Z7446 u13 13) u41 41),Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4558,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1845,(R Z6647 u41 41),Z1845,Z1845⟩,⟨Z2645,Z7132,Z2645,Z2645⟩,⟨Z3658,(R (R Z7590 u41 41) u83 83),Z3658,Z3658⟩⟩,⟨⟨(R u55 Z1167 55),Z4805,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1990,Z6798,Z1990,Z1990⟩,⟨Z2878,(R (R Z7233 u10 10) u85 85),Z2878,Z2878⟩,⟨Z3873,(R Z7779 u41 41),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4010,Z7816,(R u65 Z115 65)⟩,⟨(R u96 Z1236 96),Z4962,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6842,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2970 u50 50),(R (R Z7273 u10 10) u41 41),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z334,Z4226,Z334,Z334⟩,⟨(R u96 Z1458 96),Z5544,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z6949,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R Z7371 u11 11) u75 75),Z3181,Z3181⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4408,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1653 96),(R (R (R Z6243 u11 11) u75 75) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R (R Z7059 u11 11) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7477 u13 13),Z3488,Z3488⟩⟩,⟨⟨Z1029,Z4630,Z1029,Z1029⟩,⟨Z1869,(R Z6741 u41 41),Z1869,Z1869⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7172,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3759,(R Z7652 u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z177,Z4058,Z177,Z177⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5064,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u112 Z2074 112),Z6869,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3023,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3023,Z3023⟩⟩,⟨⟨Z378,Z4276,Z378,Z378⟩,⟨(R u32 Z1523 32),Z5770,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z6972 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R u127 Z3260 127) u128 128),(R (R Z7398 u13 13) u83 83),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨(R Z748 u13 13),Z4458,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6298 u13 13) u83 83),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z7077 u13 13),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨Z3524,(R Z7503 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1096,Z4686,Z1096,Z1096⟩,⟨Z1925,(R Z6762 u10 10),Z1925,Z1925⟩,⟨Z2743,(R (R (R Z7190 u10 10) u13 13) u85 85),Z2743,Z2743⟩,⟨Z3810,(R Z7673 u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4094,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1356 u89 89),Z5153,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2166,Z6898,Z2166,Z2166⟩,⟨Z3081,(R (R (R (R Z7320 u11 11) u75 75) u83 83) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z497,Z4322,Z497,Z497⟩,⟨(R u96 Z1561 96),(R Z5982 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2338,Z7008,Z2338,Z2338⟩,⟨Z3352,(R (R Z7420 u13 13) u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4516,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1814,(R Z6459 u85 85),Z1814,Z1814⟩,⟨(R u55 (R u49 Z2586 49) 55),(R Z7102 u83 83),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3632,(R Z7551 u41 41),Z3632,Z3632⟩⟩,⟨⟨Z1141,Z4745,Z1141,Z1141⟩,⟨Z1963,(R (R Z6781 u13 13) u85 85),Z1963,Z1963⟩,⟨(R Z2781 u114 114),(R Z7212 u10 10),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3855,(R Z7753 u41 41),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z293,Z4158,Z293,Z293⟩,⟨(R u32 Z1420 32),Z5331,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R (R Z6925 u11 11) u41 41) u75 75),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3124,(R (R (R Z7340 u11 11) u75 75) u85 85),Z3124,Z3124⟩⟩,⟨⟨(R Z612 u75 75),Z4362,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1606 96),(R Z6122 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z7040 u10 10) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R Z7451 u13 13),Z3434,Z3434⟩⟩,⟨⟨(R Z958 u17 17),Z4566,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1850,(R Z6714 u10 10),Z1850,Z1850⟩,⟨(R Z2651 u50 50),Z7140,(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3665,(R (R Z7598 u41 41) u83 83),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4824,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2004,Z6805,Z2004,Z2004⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7248 u10 10),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩,⟨Z3877,Z7784,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4018,(R Z7822 u41 41),Z141⟩,⟨(R u96 Z1244 96),Z5014,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6851,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z7280 u10 10),Z2988,Z2988⟩⟩,⟨⟨Z344,Z4242,Z344,Z344⟩,⟨(R Z1490 u13 13),Z5563,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2253 48),Z6953,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3191,(R (R Z7376 u11 11) u75 75),Z3191,Z3191⟩⟩,⟨⟨Z702,Z4422,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6257 u11 11) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2456 48),(R (R Z7063 u11 11) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R Z7482 u13 13),Z3496,Z3496⟩⟩,⟨⟨Z1035,Z4642,Z1035,Z1035⟩,⟨(R (R Z1894 u5 5) u33 33),Z6747,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R (R (R Z7176 u10 10) u11 11) u75 75) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3764,(R Z7657 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,⟨(R u25 Z1312 25),Z5098,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R Z2130 u121 121),Z6875,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u127 Z3032 127),(R (R (R Z7305 u11 11) u13 13) u75 75),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z383,Z4284,Z383,Z383⟩,⟨(R u32 Z1533 32),Z5819,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,(R Z6976 u85 85),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7404 u13 13) u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z766,Z4476,Z766,Z766⟩,⟨(R Z1786 u33 33),(R Z6315 u13 13),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2511 113),Z7086,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3561,Z7522,Z3561,Z3561⟩⟩,⟨⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z1933,(R (R (R Z6766 u11 11) u75 75) u83 83),Z1933,Z1933⟩,⟨Z2750,(R (R Z7196 u10 10) u13 13),Z2750,Z2750⟩,⟨Z3823,(R Z7679 u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z263,Z4106,Z263,Z263⟩,⟨(R u25 Z1362 25),Z5165,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2176,(R (R Z6904 u10 10) u83 83),Z2176,Z2176⟩,⟨Z3088,(R (R (R (R Z7325 u11 11) u41 41) u75 75) u83 83),Z3088,Z3088⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4332,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1574 32),Z6018,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u110 110),(R Z7016 u41 41),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R (R Z7425 u13 13) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4530,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1821,(R Z6482 u85 85),Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R Z7110 u85 85),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,Z7560,Z3639,Z3639⟩⟩,⟨⟨(R Z1145 u85 85),Z4760,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1972 u110 110),(R Z6787 u13 13),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2786 u114 114),(R (R (R Z7220 u10 10) u41 41) u83 83),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3861,Z7767,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4174,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1430 32),Z5376,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,(R (R Z6930 u11 11) u75 75),Z2223,Z2223⟩,⟨(R u127 Z3134 127),(R (R Z7354 u11 11) u75 75),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z617,Z4382,Z617,Z617⟩,⟨(R u32 Z1638 32),Z6146,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),(R Z7045 u10 10),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R Z7456 u13 13),Z3451,Z3451⟩⟩,⟨⟨Z989,Z4578,Z989,Z989⟩,⟨Z1854,(R Z6719 u85 85),Z1854,Z1854⟩,⟨Z2662,Z7149,Z2662,Z2662⟩,⟨Z3677,(R (R Z7612 u41 41) u83 83),Z3677,Z3677⟩⟩,⟨⟨(R u32 Z1206 32),Z4864,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R (R Z6811 u41 41) u83 83),Z2016,Z2016⟩,⟨(R Z2892 u128 128),(R Z7257 u10 10),(R Z2892 u128 128),(R Z2892 u128 128)⟩,⟨Z3974,(R Z7797 u41 41),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4026,(R Z7830 u41 41),Z161⟩,⟨(R u25 Z1255 25),Z5029,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2058 112),Z6857,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2995 u121 121),(R Z7286 u10 10),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z348,Z4260,Z348,Z348⟩,⟨(R (R Z1514 u85 85) u89 89),Z5582,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6961 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R Z7381 u11 11) u41 41) u75 75),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z719 u110 110),Z4434,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1723,(R (R (R Z6265 u11 11) u41 41) u75 75),Z1723,Z1723⟩,⟨(R u48 Z2460 48),(R Z7068 u13 13),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3505,(R (R Z7489 u83 83) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R Z1039 u83 83),Z4658,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1905,(R (R Z6751 u10 10) u83 83),Z1905,Z1905⟩,⟨(R u49 Z2699 49),(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3771,(R Z7662 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4074,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1348,Z5113,Z1348,Z1348⟩,⟨Z2136,(R Z6886 u13 13),Z2136,Z2136⟩,⟨(R u127 Z3044 127),(R (R Z7310 u11 11) u75 75),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z391,Z4294,Z391,Z391⟩,⟨(R u96 Z1547 96),Z5858,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6992,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3322,(R Z7409 u13 13),Z3322,Z3322⟩⟩,⟨⟨(R Z775 u75 75),Z4486,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1797,(R Z6346 u13 13),Z1797,Z1797⟩,⟨(R u113 Z2517 113),Z7090,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,(R Z7532 u41 41),Z3613,Z3613⟩⟩,⟨⟨Z1114,Z4722,Z1114,Z1114⟩,⟨Z1950,(R (R Z6771 u11 11) u75 75),Z1950,Z1950⟩,⟨(R Z2759 u50 50),(R (R Z7201 u10 10) u13 13),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3829,(R Z7687 u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4128,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5179,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2183 u110 110),(R Z6912 u10 10),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3098,(R (R (R Z7330 u11 11) u75 75) u83 83),Z3098,Z3098⟩⟩,⟨⟨Z565,Z4342,Z565,Z565⟩,⟨(R u32 Z1580 32),(R (R Z6038 u11 11) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u110 110),(R Z7021 u41 41),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3392,(R (R Z7431 u13 13) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z920,Z4542,Z920,Z920⟩,⟨Z1832,Z6535,Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z7115 u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,(R (R (R Z7571 u41 41) u83 83) u85 85),Z3645,Z3645⟩⟩,⟨⟨Z1159,Z4774,Z1159,Z1159⟩,⟨Z1977,(R Z6793 u83 83),Z1977,Z1977⟩,⟨(R (R u55 Z2813 55) u63 63),(R (R Z7229 u10 10) u85 85),(R (R u55 Z2813 55) u63 63),(R (R u55 Z2813 55) u63 63)⟩,⟨Z3866,Z7773,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z309,Z4194,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5380,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,(R Z6936 u13 13),Z2232,Z2232⟩,⟨(R u127 Z3145 127),(R (R Z7362 u11 11) u75 75),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z654,Z4392,Z654,Z654⟩,⟨(R u96 Z1643 96),(R (R Z6183 u10 10) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z7050 u10 10),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7467 u13 13),Z3456,Z3456⟩⟩,⟨⟨Z997,Z4596,Z997,Z997⟩,⟨Z1859,(R (R Z6732 u11 11) u75 75),Z1859,Z1859⟩,⟨Z2673,(R Z7155 u41 41),Z2673,Z2673⟩,⟨Z3716,(R Z7643 u85 85),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1215 32),Z4899,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,(R Z6820 u85 85),Z2025,Z2025⟩,⟨(R u49 Z2904 49),(R Z7262 u10 10),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3986,(R Z7802 u41 41),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3998,Z7810,(R u65 Z29 65)⟩,⟨(R u96 Z1229 96),Z4938,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z6839,Z2030,Z2030⟩,⟨Z2959,(R Z7269 u10 10),Z2959,Z2959⟩⟩,⟨⟨Z330,Z4214,Z330,Z330⟩,⟨(R u96 Z1452 96),Z5495,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u75 75),(R Z6943 u13 13),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3158,(R (R Z7368 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R Z669 u73 73),Z4402,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),(R (R Z6238 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7055 u11 11) u75 75) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,(R (R Z7473 u13 13) u41 41),Z3464,Z3464⟩⟩,⟨⟨Z1015,Z4614,Z1015,Z1015⟩,⟨Z1866,Z6738,Z1866,Z1866⟩,⟨(R Z2678 u114 114),Z7166,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3741,(R Z7649 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z174,Z4042,Z7846,Z174⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5043,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u112 Z2070 112),(R Z6866 u41 41),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3015,(R (R (R (R Z7295 u11 11) u13 13) u75 75) u85 85),Z3015,Z3015⟩⟩,⟨⟨Z353,Z4270,Z353,Z353⟩,⟨(R u32 Z1520 32),Z5761,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R Z6968 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3256 127),(R (R Z7395 u11 11) u75 75),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4446,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨Z1749,(R (R Z6282 u11 11) u75 75),Z1749,Z1749⟩,⟨(R u112 Z2481 112),(R Z7074 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3517,(R Z7496 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4678,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1922,(R (R Z6757 u10 10) u41 41),Z1922,Z1922⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R Z7187 u10 10) u11 11) u75 75),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3795,(R (R Z7670 u41 41) u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4084,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1353,Z5149,Z1353,Z1353⟩,⟨(R Z2162 u10 10),(R Z6894 u41 41),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3077,(R (R Z7317 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨Z403,Z4314,Z403,Z403⟩,⟨(R u96 Z1558 96),(R (R Z5967 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R Z7002 u41 41),Z2335,Z2335⟩,⟨Z3337,(R (R (R Z7416 u13 13) u41 41) u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4502,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1809,(R Z6425 u83 83),Z1809,Z1809⟩,⟨(R u49 Z2577 49),(R Z7099 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3618,(R Z7546 u41 41),Z3618,Z3618⟩⟩,⟨⟨Z1138,Z4742,Z1138,Z1138⟩,⟨Z1957,(R (R Z6777 u11 11) u75 75),Z1957,Z1957⟩,⟨Z2775,(R (R Z7208 u10 10) u41 41),Z2775,Z2775⟩,⟨Z3849,(R Z7748 u41 41),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z287,Z4146,Z287,Z287⟩,⟨(R u32 Z1414 32),Z5270,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R (R Z6922 u11 11) u75 75),Z2189,Z2189⟩,⟨(R Z3104 u128 128),(R (R (R (R Z7336 u11 11) u41 41) u75 75) u85 85),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z606,Z4352,Z606,Z606⟩,⟨(R u96 Z1603 96),(R Z6110 u13 13),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z7030,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R Z7447 u13 13),Z3399,Z3399⟩⟩,⟨⟨Z941,Z4560,Z941,Z941⟩,⟨Z1846,Z6662,Z1846,Z1846⟩,⟨Z2646,Z7137,Z2646,Z2646⟩,⟨Z3660,(R Z7591 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4816,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1992,(R Z6799 u41 41),Z1992,Z1992⟩,⟨Z2879,(R (R Z7235 u10 10) u85 85),Z2879,Z2879⟩,⟨Z3874,(R Z7780 u41 41),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4012,(R Z7818 u41 41),(R u65 Z118 65)⟩,⟨(R u96 Z1238 96),Z4971,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6845,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2971 u50 50),(R (R Z7275 u10 10) u41 41),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z335,Z4230,Z335,Z335⟩,⟨Z1463,Z5547,Z1463,Z1463⟩,⟨(R u48 Z2247 48),Z6950,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R Z7372 u11 11) u75 75),Z3182,Z3182⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4410,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1655 96),(R (R (R Z6245 u11 11) u75 75) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7060 u11 11) u75 75),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3489,(R Z7478 u13 13),Z3489,Z3489⟩⟩,⟨⟨Z1030,Z4634,Z1030,Z1030⟩,⟨Z1870,Z6742,Z1870,Z1870⟩,⟨(R u49 Z2686 49),(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3760,(R (R Z7653 u41 41) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z184,Z4060,Z184,Z184⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5069,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u112 Z2076 112),Z6871,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3025 u63 63),(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z379,Z4278,Z379,Z379⟩,⟨(R u32 Z1530 32),Z5772,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R Z6973 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R Z7399 u13 13) u85 85),(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨(R Z749 u11 11),Z4462,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6302 u13 13) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u49 Z2496 49),(R Z7080 u13 13),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3525,(R Z7504 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z1098,Z4694,Z1098,Z1098⟩,⟨Z1929,(R Z6763 u10 10),Z1929,Z1929⟩,⟨Z2744,(R (R Z7192 u10 10) u13 13),Z2744,Z2744⟩,⟨Z3813,(R Z7675 u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,⟨(R Z1357 u89 89),Z5155,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2170,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2170,Z2170⟩,⟨Z3082,(R (R (R Z7322 u11 11) u75 75) u83 83),Z3082,Z3082⟩⟩,⟨⟨Z498,Z4324,Z498,Z498⟩,⟨Z1570,Z5994,Z1570,Z1570⟩,⟨Z2339,(R Z7009 u41 41),Z2339,Z2339⟩,⟨Z3359,(R (R Z7421 u13 13) u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z6462 u85 85),Z1815,Z1815⟩,⟨(R u55 (R u49 Z2587 49) 55),(R Z7104 u83 83),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3633,Z7552,Z3633,Z3633⟩⟩,⟨⟨(R Z1142 u85 85),Z4749,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1966,(R Z6783 u13 13),Z1966,Z1966⟩,⟨(R Z2782 u114 114),(R Z7214 u10 10),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3858,Z7754,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4162,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1424 32),Z5332,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u11 11),(R (R Z6926 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3127 u63 63),(R (R (R Z7341 u11 11) u75 75) u85 85),(R Z3127 u63 63),(R Z3127 u63 63)⟩⟩,⟨⟨(R Z613 u75 75),Z4370,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6134,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2363 48),(R (R Z7041 u10 10) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R Z7452 u13 13),Z3436,Z3436⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4570,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1851,(R (R Z6715 u11 11) u75 75),Z1851,Z1851⟩,⟨(R Z2652 u50 50),(R Z7145 u41 41),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3668,(R Z7599 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4860,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2007,(R Z6808 u83 83),Z2007,Z2007⟩,⟨(R (R Z2888 u119 119) u128 128),(R (R Z7250 u10 10) u41 41),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,⟨Z3878,Z7788,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4020,(R Z7824 u41 41),Z158⟩,⟨(R u96 Z1245 96),Z5015,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6853,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,(R Z7281 u10 10),Z2991,Z2991⟩⟩,⟨⟨Z345,Z4246,Z345,Z345⟩,⟨Z1502,Z5564,Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z6954,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3193,(R (R (R Z7377 u11 11) u41 41) u75 75),Z3193,Z3193⟩⟩,⟨⟨Z703,Z4426,Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6258 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z7065 u11 11) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R Z7486 u13 13),Z3498,Z3498⟩⟩,⟨⟨(R Z1036 u83 83),Z4644,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6748 u10 10) u11 11) u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R (R Z7178 u10 10) u11 11) u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3765,(R Z7659 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4068,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u25 Z1316 25),Z5100,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6882,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3033,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3033,Z3033⟩⟩,⟨⟨Z385,Z4286,Z385,Z385⟩,⟨(R u32 Z1534 32),Z5833,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,(R Z6977 u85 85),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7405 u13 13),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z4478,Z770,Z770⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z6330 u13 13),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u113 Z2513 113),Z7087,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R Z7524 u41 41),Z3564,Z3564⟩⟩,⟨⟨Z1102,Z4710,Z1102,Z1102⟩,⟨Z1934,(R (R (R Z6767 u11 11) u75 75) u85 85),Z1934,Z1934⟩,⟨Z2754,(R (R Z7197 u10 10) u13 13),Z2754,Z2754⟩,⟨Z3824,(R Z7681 u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z267,Z4110,Z267,Z267⟩,⟨(R u25 Z1371 25),Z5168,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2177,(R (R Z6905 u10 10) u85 85),Z2177,Z2177⟩,⟨Z3092,(R (R (R Z7326 u11 11) u75 75) u83 83),Z3092,Z3092⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4334,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1575 32),Z6022,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2343 u110 110),(R Z7017 u41 41),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3380,(R (R (R Z7427 u13 13) u41 41) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4534,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R Z6486 u85 85),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R (R Z7111 u41 41) u85 85),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7566,Z3641,Z3641⟩⟩,⟨⟨(R Z1146 u85 85),Z4764,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1974 u110 110),(R Z6788 u13 13),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u55 Z2797 55),(R (R Z7221 u10 10) u83 83),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3862,(R Z7769 u41 41),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4178,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1431 32),Z5377,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z6932 u13 13),Z2226,Z2226⟩,⟨(R u127 Z3135 127),(R (R (R Z7355 u11 11) u41 41) u75 75),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨(R u32 Z1639 32),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2403 48),(R (R Z7046 u10 10) u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R Z7458 u13 13),Z3452,Z3452⟩⟩,⟨⟨Z991,Z4582,Z991,Z991⟩,⟨Z1856,(R Z6724 u41 41),Z1856,Z1856⟩,⟨Z2663,Z7151,Z2663,Z2663⟩,⟨Z3708,(R (R Z7615 u41 41) u83 83),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1209 32),Z4881,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R Z6812 u83 83),Z2018,Z2018⟩,⟨(R u49 Z2895 49),(R (R Z7258 u10 10) u41 41),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3976,(R Z7798 u41 41),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4030,(R Z7831 u41 41),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5032,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u112 Z2061 112),Z6860,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7291 u10 10),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z349,Z4262,Z349,Z349⟩,⟨(R Z1516 u85 85),Z5685,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),(R Z6962 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R (R Z7382 u11 11) u41 41) u75 75),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R Z720 u110 110),Z4436,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6266 u11 11) u41 41) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7069 u13 13) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R Z7491 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R Z1040 u83 83),Z4660,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1906,(R (R Z6752 u10 10) u85 85),Z1906,Z1906⟩,⟨(R u49 Z2700 49),(R (R (R Z7182 u10 10) u11 11) u75 75),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3773,(R Z7664 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4076,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1349,Z5134,Z1349,Z1349⟩,⟨Z2150,Z6887,Z2150,Z2150⟩,⟨(R Z3049 u121 121),(R (R Z7311 u11 11) u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z392,Z4298,Z392,Z392⟩,⟨(R u96 Z1548 96),Z5954,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2319 u13 13),(R Z6994 u41 41),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3326,(R Z7410 u13 13),Z3326,Z3326⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4490,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1799,(R Z6350 u83 83),Z1799,Z1799⟩,⟨(R u113 Z2520 113),Z7092,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3614,Z7533,Z3614,Z3614⟩⟩,⟨⟨Z1119,Z4733,Z1119,Z1119⟩,⟨Z1951,(R (R (R Z6772 u11 11) u41 41) u75 75),Z1951,Z1951⟩,⟨Z2762,(R (R Z7202 u10 10) u83 83),Z2762,Z2762⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z276,Z4130,Z276,Z276⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5188,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R Z2184 u110 110),(R Z6914 u10 10),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3099 u128 128),(R (R (R Z7331 u11 11) u75 75) u83 83),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4344,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1599 96),(R Z6050 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z7022,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R (R Z7432 u13 13) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z931 u114 114),Z4546,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1833,(R Z6542 u41 41),Z1833,Z1833⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z7116 u85 85),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3649,(R (R Z7573 u83 83) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z1160,Z4785,Z1160,Z1160⟩,⟨Z1978,(R Z6794 u85 85),Z1978,Z1978⟩,⟨Z2840,(R (R Z7230 u10 10) u85 85),Z2840,Z2840⟩,⟨Z3868,Z7775,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z310,Z4198,Z310,Z310⟩,⟨(R u96 Z1445 96),Z5409,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R Z6937 u13 13),Z2236,Z2236⟩,⟨(R u127 Z3146 127),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z660,Z4394,Z660,Z660⟩,⟨(R u96 Z1644 96),(R Z6194 u10 10),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z7051 u10 10),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R (R Z7468 u13 13) u41 41),Z3458,Z3458⟩⟩,⟨⟨Z999,Z4598,Z999,Z999⟩,⟨Z1860,(R Z6733 u13 13),Z1860,Z1860⟩,⟨Z2674,(R Z7156 u41 41),Z2674,Z2674⟩,⟨Z3719,(R Z7644 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1216 32),Z4910,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2026 u119 119),(R Z6821 u85 85),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z7263 u10 10),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,⟨Z3988,Z7803,Z3988,Z3988⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37988 ok37988)
