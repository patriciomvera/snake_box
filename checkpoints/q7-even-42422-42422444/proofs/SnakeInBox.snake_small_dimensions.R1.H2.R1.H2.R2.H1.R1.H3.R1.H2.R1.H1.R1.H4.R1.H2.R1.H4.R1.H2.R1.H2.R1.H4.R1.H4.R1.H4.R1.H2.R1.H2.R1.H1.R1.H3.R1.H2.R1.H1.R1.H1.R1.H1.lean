import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s42535 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3457327) (lf 9002902902068126203924) (lf 1138823)) (node (lf 819747502366670982) (lf 927851485340483656) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 7600896326860307644468) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 16778215457) (lf 942187) (lf 942187))) (node (node (lf 25840603766799) (lf 3440993) (lf 891797395594592282) (lf 25840603766799)) (node (lf 12819226767) (lf 9298239956233342550032) (lf 12819226767) (lf 12819226767)) (node (lf 990906280989720716) (lf 9150548940839411433544) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577380161131920359472) (lf 891787497707847688) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117110136316053) (lf 819744752043212816) (lf 884778) (lf 117110136316053)) (node (lf 3825639449) (lf 9150404802561591132190) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 1157533965012746248) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153058410315055288) (lf 738667307521572876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914386186381) (lf 963862690173468712) (lf 1126010965705195594) (lf 103914386186381)) (node (lf 12819325087) (lf 6641611587432091074604) (lf 12819325087) (lf 12819325087)) (node (lf 16846119067) (lf 141303753916438) (lf 16846119067) (lf 16846119067)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728896521) (lf 3408193) (lf 91262283989014) (lf 1188989886728896521)) (node (lf 97318121824421) (lf 1135020366734786638) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 900819989488533558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 1157559257941311558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113811198713999) (lf 3309933) (lf 90166933143588) (lf 113811198713999)) (node (lf 11879686313) (lf 9150666008041444212760) (lf 11879686313) (lf 11879686313)) (node (lf 14966972615) (lf 9298140910026889052236) (lf 14966972615) (lf 14966972615)) (node (lf 68727329169461) (lf 9076545756577952743432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 819744752580083736) (lf 134148204068906) (lf 1253401)) (node (lf 9150418326558640242840) (lf 7527046293573482151976) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577667287) (lf 1157516373094875148) (lf 16577667287) (lf 16577667287)) (node (lf 139105067163867) (lf 9076545758776975998988) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86440483642843358226989070) (lf 1116987276527599660) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 9150395803058917769260) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 141298250367012) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 135249460641806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652559497) (lf 3293511) (lf 16509747222) (lf 900812294652559497)) (node (lf 26941055131685) (lf 131952335110256) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221707) (lf 1135007170112225334) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 1157562559563251828) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3252619) (lf 7453376408669798318116) (lf 26939175837705)) (node (lf 103915996881045) (lf 8043555121041219354652) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027448525) (lf 1080980467258097748) (lf 14027448525) (lf 14027448525)) (node (lf 1117027413064843444) (lf 7305793433487435923464) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 32437673631771) (lf 837759151358033948) (lf 13288439878) (lf 32437673631771)) (node (lf 4094124061) (lf 7896026211044618059816) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1157562552583929868) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 882782499758440460) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319071) (lf 900818892459933748) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8043699245025388494892) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 91270270484518) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 84672327663636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006484530167821) (lf 3359055) (lf 91269800181786) (lf 1207006484530167821)) (node (lf 103365905588364) (lf 6641602564839673528336) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551661581) (lf 8855419042361449857082) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 78074452492296) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 188437) (lf 3506557) (lf 11140923430) (lf 188437)) (node (lf 11437512784544570728486) (lf 8043708243428550230044) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327672045637) (lf 1135039055949430896) (lf 64327672045637) (lf 64327672045637)) (node (lf 136356019486902) (lf 639588120148426764) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 837756402579759242) (lf 918823944785068062) (lf 135256305746036) (lf 837756402579759242)) (node (lf 16980091053) (lf 9298077839840896450600) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955624935450) (lf 10805739540) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105473) (lf 747675606019391502) (lf 2105473) (lf 2105473))) (node (node (lf 810742502202319010) (lf 981884785264377910) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468229559387799623) (lf 8043618181331607306286) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1827033) (lf 141303753916458) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 9076545763175022510100) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 9597689991) (lf 3473717) (lf 9224470996535902896148) (lf 9597689991)) (node (lf 31338833174565) (lf 1135017068199903304) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 7822338320538517733428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 1157536168062566468) (lf 1925283) (lf 1925283))) (node (node (lf 1215997190170869775) (lf 3539297) (lf 9224470999834437779482) (lf 1215997190170869775)) (node (lf 3288719377) (lf 6198817661073102192664) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 981894678385999944) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986913395) (lf 738665108498317320) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519273109) (lf 927831143100301328) (lf 909834881834975274) (lf 954862087519273109)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 121510330671253) (lf 1157559253780561928) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827377979483) (lf 7453223273088327909388) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121508719730829) (lf 1134999476013858856) (lf 121508719730829) (lf 121508719730829)) (node (lf 860289795624386718) (lf 8855220876281263800364) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869901) (lf 10805788698) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 9076545759876487626766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 91266713174038) (lf 110510650499207)) (node (lf 101716168335497) (lf 1135023665269669972) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211803272) (lf 9150512902146787754038) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500754985) (lf 141300801044554) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198697607) (lf 3408241) (lf 1125990074983727140) (lf 113811198697607)) (node (lf 16174686377) (lf 6641539521041959993372) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 1080976069211586636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781667380) (lf 909801896485928968) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84628054252200188107210760) (lf 927831143637172248) (lf 1108019656671526954) (lf 84628054252200188107210760)) (node (lf 67624193450027) (lf 9297933724652820332584) (lf 67624193450027) (lf 67624193450027)) (node (lf 16577650887) (lf 9396297740) (lf 16577650887) (lf 16577650887)) (node (lf 138555311210682) (lf 909804095509184524) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 105014032031887) (lf 819750800632234030) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515681) (lf 7600878308063751618604) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 141298250874916) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 891790798524825614) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10403045515) (lf 3457353) (lf 1107993268392067094) (lf 10403045515)) (node (lf 59926403964965) (lf 7526956208386795044880) (lf 59926403964965) (lf 59926403964965)) (node (lf 981897982156300426) (lf 9298059835337991585850) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7181262891) (lf 6124949611188743929864) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 9224281854147646013476) (lf 82209907429036952849072140)) (node (lf 846777897163456660) (lf 7527082315773431414812) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432137) (lf 9150666042126304673878) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511283) (lf 891787500258377736) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 50031738724379) (lf 954852741669879836) (lf 13556842570) (lf 50031738724379)) (node (lf 8389107765) (lf 7527109343968265453608) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 738678859104550926) (lf 16711885015) (lf 16711885015)) (node (lf 139104664395965) (lf 891789699013197836) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 963869287243235380) (lf 1351843) (lf 1351843)) (node (lf 116561924391109) (lf 918828890439909420) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 1157560355305472038) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 6125057704176870785044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479093899) (lf 3424597) (lf 10335109146) (lf 112710479093899)) (node (lf 26941189349391) (lf 8043591143241168617488) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082885) (lf 9150666026733141884986) (lf 114912724082885) (lf 114912724082885)) (node (lf 16174932143) (lf 639585921125171208) (lf 16174932143) (lf 16174932143))) (node (node (lf 1220629) (lf 3408255) (lf 137450094542886) (lf 1220629)) (node (lf 104465954168998) (lf 9150666010240467468316) (lf 104465954168998) (lf 104465954168998)) (node (lf 12544200349672429617172) (lf 17247830049) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 66528440393833) (lf 81373255860236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983952621706) (lf 1116982328389730334) (lf 9076689904751377694788) (lf 981886983952621706)) (node (lf 4228341815) (lf 8043708250025619996712) (lf 4228341815) (lf 4228341815)) (node (lf 16846135515) (lf 1157559254585868308) (lf 16846135515) (lf 16846135515)) (node (lf 1056881) (lf 6051225688587089690638) (lf 1056881) (lf 1056881))) (node (node (lf 1026919682631049378) (lf 100066497904694) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118211393151111) (lf 9298077843139431333934) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 17248583748) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 108861583835156) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 13355835527) (lf 3309881) (lf 882790193923571734) (lf 13355835527)) (node (lf 26940786647049) (lf 963882481382768716) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 8043708256622689763380) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1157559257807093828) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 3260771) (lf 7231871364596804927524) (lf 87420906365067)) (node (lf 7583703085) (lf 7379454317788934766616) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 9298276015816687157320) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 738665112659066888) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1134996725959720976) (lf 108858631045162) (lf 5838675991)) (node (lf 12416639129) (lf 9150666011339979096094) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 666609719321985036) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 9076536751577721241612) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8117414157133615890572) (lf 837764099630121004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1056817) (lf 6862999537914772619308) (lf 1056817) (lf 1056817)) (node (lf 6241820701) (lf 1157536165243994138) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 78072305238030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 7248101398) (lf 92919001391241)) (node (lf 828755251310133384) (lf 1117010366271782998) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12175328519692063703115) (lf 9150548930943806783542) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129453998121) (lf 17247862888) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 11006705700) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 6346436651858344083484) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 8043735292514105196622) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205973) (lf 107761266884616) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119309428007061) (lf 1134996726496591896) (lf 111063828348996) (lf 119309428007061)) (node (lf 104466222637210) (lf 8043564134837543878696) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401685) (lf 1157533965281181708) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 107761535320076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999887088878043278) (lf 927837191689322542) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105505) (lf 7822257251347178405932) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 1125990077601628196) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 9224480000436622770190) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155085) (lf 3195211) (lf 135247849914390) (lf 1155085)) (node (lf 59926403915789) (lf 6641530507245635469328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8855355991966666555450) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 630578721870413832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114908697059469) (lf 3219847) (lf 891803990382428198) (lf 114908697059469)) (node (lf 1098981675319459988) (lf 7527109337371195686940) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14027399313) (lf 9150666044325327929434) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 9224281838754483224584) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107389979) (lf 89620667678748) (lf 137452510462026) (lf 6107389979)) (node (lf 12685107381) (lf 837761898123837480) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 9530515470) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606779068) (lf 1098955282677858316) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1315079681447624741) (lf 1135006073083625524) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 9298140892434703007788) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 1056810) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 7305649324896429572116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3424599) (lf 107762474844186) (lf 112711552868493)) (node (lf 34637770743823) (lf 7527109330774125920272) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849485) (lf 1116994970625966138) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957100495022) (lf 81372987424776) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 5704491029) (lf 3539327) (lf 909818391442309158) (lf 5704491029)) (node (lf 1107989974287311014) (lf 6715371534432717832222) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443449557) (lf 1157506477221642248) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955257345633878072) (lf 738667307118805004) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51131384569877) (lf 783718705078321192) (lf 909835983359918150) (lf 51131384569877)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 270358) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 9076491716680959082510) (lf 3187075) (lf 3187075))) (node (node (lf 1324114369164148775) (lf 954865386523361338) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 117661570228358) (lf 9150548926545760272430) (lf 117661570228358) (lf 117661570228358)) (node (lf 1777873) (lf 13557309514) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 134150351650836) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 22541666230281) (lf 3506491) (lf 891802890870751254) (lf 22541666230281)) (node (lf 57727112224777) (lf 1135019267223158860) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 1135006070600597556) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 108858631045153) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3211625) (lf 11006197796) (lf 96216999387271)) (node (lf 11879702701) (lf 7822194189957278826520) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 954875279644983372) (lf 13893198023) (lf 13893198023)) (node (lf 64329148440629) (lf 7305658325498614562824) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691241495) (lf 756694357796782104) (lf 111057654333482) (lf 3691241495)) (node (lf 16711622837) (lf 6420241649148895789096) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822150) (lf 1157509776025010188) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 67627683373115) (lf 7231871351402665394188) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 52228882915343) (lf 954857689941966892) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 7822230229749414133804) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 1157560354500165658) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 111060204470286) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309946753158) (lf 3162439) (lf 13556596758) (lf 756688309946753158)) (node (lf 1342130966160048171) (lf 1135026963804553306) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1486246157188972619) (lf 9150666024534118629430) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13282160193960348811304) (lf 141303619682412) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187857) (lf 3178869) (lf 137449960325156) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 8043537106642709839900) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 1080977168723214414) (lf 5436448785) (lf 5436448785)) (node (lf 134705544077493) (lf 9127690248) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878685320454280) (lf 774708756574732316) (lf 135253084520516) (lf 972878685320454280)) (node (lf 137451705688218) (lf 7822230227550390878248) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973385289) (lf 76973061971980) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 9396125708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270367) (lf 1080959579020197934) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 9150485875051465343020) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604055) (lf 11140382753) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 1098959680723664916) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3391821) (lf 7305649328194964455450) (lf 42334217805837)) (node (lf 103915460010125) (lf 7526983229984559317008) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 7822347331036307374138) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930605) (lf 639585915353808904) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 1107976775717437478) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 7600977378459460927516) (lf 65424767508519) (lf 65424767508519)) (node (lf 1753300) (lf 1117012562812010586) (lf 1753300) (lf 1753300)) (node (lf 113038991888536552793096246) (lf 6124958620587021942796) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 102814874558603) (lf 810737553727979550) (lf 16778215528) (lf 102814874558603)) (node (lf 12685058221) (lf 9298059825442386935848) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 141296774512654) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577470014) (lf 6124985643284297842702) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 99517413531813) (lf 918834390481076278) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854519879) (lf 1135001672554086444) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 729169) (lf 141300532297770) (lf 729169) (lf 729169)) (node (lf 3227941) (lf 91269397528596) (lf 3227941) (lf 3227941)))) (node (node (node (lf 918828891648401546) (lf 3539291) (lf 10335649818) (lf 918828891648401546)) (node (lf 11879702695) (lf 9150485859658302554128) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 918844283602698312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 738665108095549448) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 756694357259911184) (lf 13153894442) (lf 46732801155093)) (node (lf 3825655849) (lf 7527046288075924013086) (lf 3825655849) (lf 3825655849)) (node (lf 14832803989) (lf 1157516372826439688) (lf 14832803989) (lf 14832803989)) (node (lf 136905641107641) (lf 84671790792716) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663781805736280076) (lf 900812295390167080) (lf 1107994367903989830) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 1080956278002286632) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 10805379094) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 1116994973108994106) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 1116988373556199470) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 2105452) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 882786897804951572) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1335431) (lf 3522863) (lf 909808495837659156) (lf 1335431)) (node (lf 819750800901554310) (lf 963880282359513160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 8043618184630142189620) (lf 57730333745221) (lf 57730333745221)) (node (lf 194621209395302) (lf 16778535034) (lf 194621209395302) (lf 194621209395302))) (node (node (lf 43432789811215) (lf 3473761) (lf 1098962979259219994) (lf 43432789811215)) (node (lf 855780697969049742) (lf 1080943083862753296) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 8855419050058031251528) (lf 1695823) (lf 1695823)) (node (lf 111225898279994892218925104) (lf 74773770190856) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117110136348821) (lf 837759150552727568) (lf 16375513130) (lf 117110136348821)) (node (lf 8120639541) (lf 819742002056183838) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 1157536164036034568) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 90169349013516) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121506572230797) (lf 981877088682983464) (lf 135247849947240) (lf 121506572230797)) (node (lf 12819292335) (lf 6862972516317008347180) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 141304022384662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 7231871352502177021966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3440961) (lf 11140382742) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 113260637438030) (lf 101716168335525) (lf 101716168335525)) (node (lf 936859236700815496) (lf 918834387998048310) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 1157560357452955718) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113811198697611) (lf 3342701) (lf 90167201579044) (lf 113811198697611)) (node (lf 11879686289) (lf 1080947481909264408) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 981896877409255500) (lf 122609439662223) (lf 122609439662223)) (node (lf 13724936103172250681428) (lf 9127149576) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13745439023113) (lf 837759151089598488) (lf 134148204101674) (lf 13745439023113)) (node (lf 1531963) (lf 7600833269868454576168) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 141296639754252) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067032763) (lf 9395585036) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798358) (lf 1135001675037114412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 9297969755648862617644) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1157533966891794468) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 137448483930126) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 16778215446) (lf 9597722763)) (node (lf 59926672416811) (lf 1135043456478969976) (lf 59926672416811) (lf 59926672416811)) (node (lf 129206375243915) (lf 7527172404258653405242) (lf 129206375243915) (lf 129206375243915)) (node (lf 7315742763) (lf 1157562559697469558) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361882121) (lf 3277175) (lf 891802893152731172) (lf 44531361882121)) (node (lf 134702859460773) (lf 774704906270769180) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 9298276022413756923988) (lf 14027448521) (lf 14027448521)) (node (lf 1135041811574325428) (lf 882780300735184904) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 50029859676187) (lf 900809546141335580) (lf 134153707094086) (lf 50029859676187)) (node (lf 8389107771) (lf 8855256902879259574312) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1157506477624295438) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 882782500026875916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319069) (lf 918833290969448500) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 8855355984270085161004) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 91268123000870) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 7231817312605183361044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95117487743115) (lf 3408207) (lf 7305658335394219212826) (lf 95117487743115)) (node (lf 103365704188044) (lf 6862963493724590800912) (lf 103365704188044) (lf 103365704188044)) (node (lf 100344237589254090412032012) (lf 9150566947541339553850) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148749316948012) (lf 7231763262812585050120) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 221205) (lf 3539325) (lf 11140956198) (lf 221205)) (node (lf 11437512784544503480342) (lf 8043735265026314502172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51132995510293) (lf 1135043453995942008) (lf 51132995510293) (lf 51132995510293)) (node (lf 136356019486902) (lf 5682263784414951669772) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 981871590655615114) (lf 927831144039825438) (lf 137455329034356) (lf 981871590655615114)) (node (lf 16980091037) (lf 918826691416653864) (lf 16980091037) (lf 16980091037)) (node (lf 12765696389844770185242) (lf 17248190484) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 1056895) (lf 9529638926) (lf 1056895) (lf 1056895))) (node (node (lf 8412526040113757855906) (lf 1080963977066709046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118211393167559) (lf 8855337970971087274030) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 141304022384682) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 9932455956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 11208302727) (lf 3359031) (lf 738675003700232214) (lf 11208302727)) (node (lf 22542605918217) (lf 109962102554696) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 8043699249423435006004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15705342114) (lf 107762944901188) (lf 15705342114) (lf 15705342114))) (node (node (lf 1216014782356914191) (lf 3162467) (lf 9224480007033692536858) (lf 1216014782356914191)) (node (lf 7583703087) (lf 6346436649659320827928) (lf 7583703087) (lf 7583703087)) (node (lf 43435743043599) (lf 9150666034429723279432) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 90169080578056) (lf 8255348851) (lf 8255348851))) (node (node (lf 116560313385109) (lf 954852740864573456) (lf 107759387836458) (lf 116560313385109)) (node (lf 94300641405253634983526424) (lf 837756400565698590) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134705007206549) (lf 1157560353292206088) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827377979451) (lf 738667311682322444) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8117288054694580748428) (lf 92369916510248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516157) (lf 9297942734051098345516) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 10335821850) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 9529802766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 1107976775717404694) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 116559172321364) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 927841587252805686) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1157559258209747018) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 113811198828687) (lf 3441009) (lf 107763145932836) (lf 113811198828687)) (node (lf 16174686353) (lf 6862900449926877265948) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9298276018015710412876) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 74773770354696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107194376) (lf 954852741401444376) (lf 1126034055449444394) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 774711503340535848) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068487) (lf 882794047046451212) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135045110511911098) (lf 76973062045708) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 122606218076303) (lf 837765199141748782) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105529) (lf 819749698637578284) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 90167201529889) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 909805197302775822) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13624270987) (lf 3490121) (lf 108858631045142) (lf 13624270987)) (node (lf 59927477723179) (lf 5829873768000938803216) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576194228362) (lf 7600977394952135344186) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2056427) (lf 630578717441228808) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 90167202086948) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 7600869292068403839004) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 9298239994716249522262) (lf 16174948557) (lf 16174948557)) (node (lf 66528440377399) (lf 9002902895471056437256) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3959676955) (lf 963859940924637212) (lf 13556875338) (lf 3959676955)) (node (lf 4094009373) (lf 7600896320263237877800) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1157515273717448718) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975708) (lf 891789699281633292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 981883685752750132) (lf 1368227) (lf 1368227)) (node (lf 125358017413317) (lf 8043708252224643252268) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967038111) (lf 1157562554328760358) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 738671705568083988) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552835723) (lf 3490133) (lf 84669375004698) (lf 112711552835723)) (node (lf 26941189316623) (lf 7896026197850478526480) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9298239979323086733370) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772278959) (lf 9002650693891923230728) (lf 15772278959) (lf 15772278959))) (node (node (lf 1946361877) (lf 3441023) (lf 7305793449980110340134) (lf 1946361877)) (node (lf 1107989974287311014) (lf 1080949680932519964) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230484) (lf 17247862817) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445950943320) (lf 7453151215494289850380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 909834884116725828) (lf 1286173)) (node (lf 4228341807) (lf 8855364989270316662824) (lf 4228341807) (lf 4228341807)) (node (lf 14832853147) (lf 1157560354097512468) (lf 14832853147) (lf 14832853147)) (node (lf 2105597) (lf 84671925010446) (lf 2105597) (lf 2105597))) (node (node (lf 1368103) (lf 900822190994817082) (lf 1368103) (lf 1368103)) (node (lf 117661570236615) (lf 918829989951537198) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 13288128545) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 111060607123476) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13356032135) (lf 3359035) (lf 90162772344854) (lf 13356032135)) (node (lf 57727649128485) (lf 981896879892283468) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125765) (lf 927840487741177908) (lf 119310502125765) (lf 119310502125765)) (node (lf 134155788124324) (lf 1157560357318737988) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 96216999387275) (lf 3309923) (lf 7305658340891777351716) (lf 96216999387275)) (node (lf 3288670225) (lf 7822176175558769311768) (lf 3288670225) (lf 3288670225)) (node (lf 14027448519) (lf 1117002667207360584) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867123) (lf 9002749773083725561864) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 30238650343447) (lf 89619862372368) (lf 108858899480618) (lf 30238650343447)) (node (lf 16711622839) (lf 9298239963929923944478) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 1157506477490077708) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827243696219) (lf 9224110704167666089996) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 7379508371979579588652) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 141297579786266) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 78072573673486) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 137447141097494) (lf 110511187435657)) (node (lf 828759099802173576) (lf 1135024764781297750) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 963870384271835190) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66527500509225) (lf 141303619682408) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174410) (lf 3539313) (lf 11006738468) (lf 7600842271574581174410)) (node (lf 11363464596172608667668) (lf 6641584557038233780252) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436465169) (lf 9150548944137946316878) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 108860778528776) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 828750302635262088) (lf 89620399243288) (lf 13154189380) (lf 828750302635262088)) (node (lf 137451705696443) (lf 8855220874082240544808) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 1157536164304470028) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019293) (lf 108861046964236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 999903581619609754) (lf 954858789453594670) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9445588753034933305504) (lf 7896044227642150830124) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 1157562554194542628) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 747678904554274836) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 137447141638166) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 6862891436130552741904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921925) (lf 9150503897146556252218) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478765) (lf 9002641686692668473352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697059465) (lf 3244411) (lf 909818389160345638) (lf 114908697059465)) (node (lf 9002857885867424645268) (lf 7600896313666168111132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 65428660084791) (lf 74774039298056) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 87421711769739) (lf 756694358199435294) (lf 884840) (lf 87421711769739)) (node (lf 12685107373) (lf 7527172394363048755240) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 882794047180668942) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609204125884) (lf 1125976880844734476) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160531650773029) (lf 98966986276916) (lf 160531650773029) (lf 160531650773029)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 2105386) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 738671709728833556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552966797) (lf 3359067) (lf 108861986488346) (lf 112711552966797)) (node (lf 34637770711055) (lf 7600896307069098344464) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 16107815086) (lf 7231790284410349322248) (lf 16107815086) (lf 16107815086))) (node (node (lf 5704687637) (lf 734170311808974864) (lf 91266713714726) (lf 5704687637)) (node (lf 135252682399910) (lf 7379454321087469649950) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564368533) (lf 141296371154952) (lf 14564368533) (lf 14564368533)) (node (lf 136905775554777) (lf 9395421196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85835946946058649289785356) (lf 810740302842593320) (lf 9076707920249398837318) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 9298140890235679752232) (lf 4228309023) (lf 4228309023)) (node (lf 14967070923) (lf 1318934) (lf 14967070923) (lf 14967070923)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 1324114369164197927) (lf 963872585778118714) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 17248632906) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 135249863294996) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 40133852274697) (lf 3522875) (lf 90166933094422) (lf 40133852274697)) (node (lf 89464347790445215167578120) (lf 112161125810252) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114912455598217) (lf 837769594705231926) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 108860309045318) (lf 7986798663) (lf 7986798663))) (node (node (lf 113809185431687) (lf 3309929) (lf 882795691481841700) (lf 113809185431687)) (node (lf 11879702697) (lf 819738703521300504) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 8855401037858544992332) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 7453232278088559411208) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838725143) (lf 774708756306296856) (lf 111057922768938) (lf 5838725143)) (node (lf 12416524441) (lf 6641602578033813061672) (lf 12416524441) (lf 12416524441)) (node (lf 12617996333166656798742) (lf 738667307118895116) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 114248139091603013227069530) (lf 7453232280287582666764) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 34636696838159) (lf 963864889196724268) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564833) (lf 7896017206044386557996) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 1157562553523453978) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 9530310670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900803498022609030) (lf 3211591) (lf 851990) (lf 900803498022609030)) (node (lf 1342130966965354539) (lf 119857707204698) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410416455883) (lf 9298239977124063477814) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196222757367775272) (lf 141303753916524) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9346855575561) (lf 3277173) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 101716973625493) (lf 6641602571436743295004) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 1117005965742243918) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982748884) (lf 134149546344456) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7969822190145161560200) (lf 783715955829489692) (lf 137452107808836) (lf 7969822190145161560200)) (node (lf 1548349) (lf 810740300359565352) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 141296640294924) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 134149814779916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270365) (lf 1116988376039227438) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 9298059827641410191404) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054815) (lf 11141128230) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 1125981278890541076) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1206988891270283277) (lf 3457357) (lf 738675008532152346) (lf 1206988891270283277)) (node (lf 846773498580074636) (lf 6346436645261274316816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8043735281518988918842) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 6051171642093026263048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 107763280150566) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 7822338307344378200092) (lf 34638307581975) (lf 34638307581975)) (node (lf 1786068) (lf 1135026961321525338) (lf 1786068) (lf 1786068)) (node (lf 136905775308983) (lf 639588115719241740) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407060603019) (lf 819744752982736926) (lf 16375513196) (lf 120407060603019)) (node (lf 12685058205) (lf 900812292907139112) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978123) (lf 1157559254183215118) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138711704186634616894) (lf 81373390077966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 927841589735833654) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762757857351) (lf 8043591159733843034158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 17247830058) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 7305658332095684329492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 918828892453707914) (lf 3318163) (lf 134150754304026) (lf 918828892453707914)) (node (lf 11879702671) (lf 8043699229632225706000) (lf 11879702671) (lf 11879702671)) (node (lf 936861435992506508) (lf 8855365006862502707272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695729) (lf 747672307484508168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 774708755769425936) (lf 13288128554) (lf 46732801187861)) (node (lf 3825655833) (lf 6862999530218191224862) (lf 3825655833) (lf 3825655833)) (node (lf 16443416773) (lf 141296371318792) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410315284696) (lf 693631315408535564) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736230924) (lf 918826693899681832) (lf 9076897071433748742214) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 17247830038) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 7305649321597894688782) (lf 3416479) (lf 3416479))) (node (node (lf 100617059360903) (lf 1135009371618508858) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 1135002772065714222) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 16375881844) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 882786898073387028) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1335435) (lf 3391797) (lf 1125981278891245588) (lf 1335435)) (node (lf 1384489) (lf 1080973872671359048) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 7527172400960118521908) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 17249026170) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 3490145) (lf 1125984577426096154) (lf 43433863553039)) (node (lf 1450033) (lf 1134986279391297552) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 9150566955237920948296) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174948529) (lf 1107960283042856968) (lf 16174948529) (lf 16174948529))) (node (node (lf 98966516727957) (lf 900809545336029200) (lf 16509747242) (lf 98966516727957)) (node (lf 3825541145) (lf 7379535385880762466334) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771093) (lf 141296371826696) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 7231862344203410636812) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 1080956280485314600) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1157515274522755098) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7453232281387094294542) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 891803990382395414) (lf 84122371432583)) (node (lf 92919941079177) (lf 963886879429279828) (lf 92919941079177) (lf 92919941079177)) (node (lf 972888033719779464) (lf 7896134305132256542774) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454243881) (lf 1157562556476244038) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96217938911367) (lf 3285391) (lf 1098968476816850980) (lf 96217938911367)) (node (lf 16174686381) (lf 1134990677437808664) (lf 16174686381) (lf 16174686381)) (node (lf 13893165199) (lf 9150666036628746534988) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681396) (lf 882780298319052808) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 48932092846101) (lf 900809545872900120) (lf 135247849947178) (lf 48932092846101)) (node (lf 67624059232299) (lf 8043555127638289121320) (lf 67624059232299) (lf 67624059232299)) (node (lf 14967038151) (lf 9395511308) (lf 14967038151) (lf 14967038151)) (node (lf 138555311341786) (lf 882782497342308364) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 86441664369572614550798350) (lf 94568939765804) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 810742499382820908) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1157536165915082788) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 882783599270068238) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10403029131) (lf 3408201) (lf 891820483057057814) (lf 10403029131)) (node (lf 33538124898341) (lf 136350381621368) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416439435) (lf 8043681238323460374586) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 5460866824533992112136) (lf 8255266891) (lf 8255266891))) (node (node (lf 82208726765350394861289480) (lf 3408249) (lf 891802893421166628) (lf 82208726765350394861289480)) (node (lf 134702859460757) (lf 783712105525526556) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948559) (lf 1135023662786642004) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040562678857908) (lf 882780301003620360) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3959660571) (lf 918823944650850332) (lf 135253218738246) (lf 3959660571)) (node (lf 4094074925) (lf 9150404808059149271080) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 141296773808142) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 9076680866765797359628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319065) (lf 927840490224205876) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 9150503889449974857772) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070927) (lf 141298385092646) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 693635713455046676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112709673787531) (lf 3457359) (lf 747682207786909722) (lf 112709673787531)) (node (lf 846773498580074636) (lf 7527046280379342618640) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845393964) (lf 7453124191697502322696) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 221207) (lf 3359103) (lf 134151559610406) (lf 221207)) (node (lf 135802102669479) (lf 8855401011470265925660) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 141300398063649) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577642678) (lf 6051198665889813790732) (lf 16577642678) (lf 16577642678))) (node (node (lf 981886983952629915) (lf 963859941058854942) (lf 137455463252086) (lf 981886983952629915)) (node (lf 9298010295745849426076) (lf 7822347321140702724136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357895706) (lf 141297177133076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 882783596853772302) (lf 1056893) (lf 1056893))) (node (node (lf 1026915284316102818) (lf 1116992774085738550) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 113812943986823) (lf 9150485876150976970798) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 13153894433) (lf 2105567) (lf 2105567)) (node (lf 3260711) (lf 909808493555695636) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13355786375) (lf 3424567) (lf 747682203089190934) (lf 13355786375)) (node (lf 57727112241189) (lf 927853684363739212) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 8855355988668131672116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 141300398358596) (lf 16443547845) (lf 16443547845))) (node (node (lf 1216014783430656015) (lf 3195235) (lf 747687700915863588) (lf 1216014783430656015)) (node (lf 3288703017) (lf 6641584554839210524696) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720623630) (lf 9298239987019668127816) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 8255365235) (lf 7231862342004387381256) (lf 8255365235) (lf 8255365235))) (node (node (lf 116560313417877) (lf 963859940119330832) (lf 1098986069003108394) (lf 116560313417877)) (node (lf 12416639157) (lf 9150485867354883948574) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 1157562552315494408) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732068443) (lf 738667311950757900) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 8117414157133615939732) (lf 810742501865848876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516153) (lf 783720901618548780) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 17248239642) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 891790796242894862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 344086) (lf 110511187370119)) (node (lf 828759099802173604) (lf 981902377450422358) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 50033081294923) (lf 954863185017077814) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 1157560357721391178) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 108862657576996) (lf 6420178585566483398790)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1117004866230616140) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 74774038790152) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094446217) (lf 963859940656201752) (lf 1126035154961088554) (lf 101715094446217)) (node (lf 11585104751533025091610) (lf 7379481348182792060968) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1108007568621101254) (lf 882782501436162060) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 138004414546106) (lf 1098955282677317644) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 122608365592731) (lf 900815593925050414) (lf 122608365592731) (lf 122608365592731)) (node (lf 1450145) (lf 7527109346167288709164) (lf 1450145) (lf 1450145)) (node (lf 9298154428528259072156) (lf 141298250907684) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3358995) (lf 78072574181390) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13624369291) (lf 3539273) (lf 1107994367903711254) (lf 13624369291)) (node (lf 59926403964941) (lf 6198808649475800924176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173263995018) (lf 7822338323837052616762) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1925323) (lf 76974940848136) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 1125990074984267812) (lf 82209907429036952849055752)) (node (lf 1098981675520925844) (lf 8043591149838238384156) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027432081) (lf 1080981566769725526) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 9076689871766028861448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6107160603) (lf 981874339434151964) (lf 134153975529546) (lf 6107160603)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 141296773971982) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975676) (lf 909804097791148044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1351717) (lf 1080962877555081268) (lf 1351717) (lf 1351717)) (node (lf 125358554284229) (lf 9150539918246993887276) (lf 125358554284229) (lf 125358554284229)) (node (lf 14966972575) (lf 344097) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 90169885884436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95118293082253) (lf 3539285) (lf 84669643440154) (lf 95118293082253)) (node (lf 34637770743847) (lf 9150404794865009737744) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 1080966173606936634) (lf 121509793849541) (lf 121509793849541)) (node (lf 16108044494) (lf 6051198663690790535176) (lf 16108044494) (lf 16108044494))) (node (node (lf 5704458261) (lf 3473791) (lf 882796793409601574) (lf 5704458261)) (node (lf 135252682408119) (lf 1134992876461064220) (lf 135252682408119) (lf 135252682408119)) (node (lf 102762974726248130400518164) (lf 1157502079175065608) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950812216) (lf 666609717912698892) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 89620801896478) (lf 107759388131396) (lf 15944730714125)) (node (lf 4228341791) (lf 9150512894450206359592) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139083) (lf 141298250317846) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 7231817309306648477710) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 918836589504331834) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064070) (lf 954858786970566702) (lf 113263121064070) (lf 113263121064070)) (node (lf 2105565) (lf 13288611910) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 9932963860) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 891803995215036551) (lf 3391803) (lf 11006148630) (lf 891803995215036551)) (node (lf 31338833158153) (lf 1080976071694614604) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 981883683269722164) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 1157562556342026308) (lf 7986815079) (lf 7986815079))) (node (node (lf 113809185431691) (lf 3342691) (lf 747687705076613156) (lf 113809185431691)) (node (lf 7583703081) (lf 6641602569237720039448) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1135017065716875336) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 91268592222216) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47830836387863) (lf 734172511369134104) (lf 1107994367903711274) (lf 47830836387863)) (node (lf 12416622761) (lf 1080950780444147742) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 76974471168012) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243696187) (lf 747674506776330252) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 17044242358287) (lf 918828892922937388) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 141297579819034) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 107761669537806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 13153894422) (lf 110512261177481)) (node (lf 828759099802157192) (lf 117658683949142) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486246156383649867) (lf 8855419040162426601526) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13282196226605860044872) (lf 141303753916520) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7600842271574581174406) (lf 3391859) (lf 134151425392676) (lf 7600842271574581174406)) (node (lf 11363716799950966136868) (lf 7527028272577902870556) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 963883578411368526) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 111059801817096) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972865490711117960) (lf 734173611149213724) (lf 13154222148) (lf 972865490711117960)) (node (lf 1126004373065261210) (lf 9150368779262130241576) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 88520082128908) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019261) (lf 111060070252556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140627843104910) (lf 963865988708352046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 8043618180232095678508) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 91270269976614) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 9932292116) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143965709) (lf 3293515) (lf 90170288537626) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 702640715162943504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 9298077849736501100602) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930564993069) (lf 9076428662987640897544) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316510998665) (lf 3277179) (lf 91266444771366) (lf 97316510998665)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 14698602709) (lf 1080983765792981082) (lf 14698602709) (lf 14698602709)) (node (lf 69826975031351) (lf 1125974681821478920) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102815008792731) (lf 774708756708950046) (lf 16375513192) (lf 102815008792731)) (node (lf 12685107357) (lf 7600959370658021179432) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 1157532865903755278) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728991) (lf 9076897039547911536652) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 160532187643941) (lf 837769597188259894) (lf 160532187643941) (lf 160532187643941)) (node (lf 56630151028807) (lf 1080958477025542188) (lf 56630151028807) (lf 56630151028807)) (node (lf 761945) (lf 141300398063658) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 9002749779680795328532) (lf 3178789) (lf 3178789)))) (node (node (node (lf 774704907479523466) (lf 3391835) (lf 111061009776666) (lf 774704907479523466)) (node (lf 11142112670088899641358) (lf 8043618164838932889616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793800333) (lf 9150503904843137646664) (lf 121509793800333) (lf 121509793800333)) (node (lf 15705161902) (lf 7305577260705321746440) (lf 15705161902) (lf 15705161902))) (node (node (lf 29139004497941) (lf 734172510832263184) (lf 1107976775717945382) (lf 29139004497941)) (node (lf 1515577) (lf 7895963155152276619294) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 1157515273314795528) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554745) (lf 6125012663782550487052) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 819747502097350696) (lf 108858899759174) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 981877086199955496) (lf 8523341879) (lf 8523341879)) (node (lf 16846151899) (lf 1056790) (lf 16846151899) (lf 16846151899)) (node (lf 3252619) (lf 738668407033200654) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 981886984287633466) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453701) (lf 9298239972726016966702) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 852001) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 137448886583316) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 40134926016521) (lf 3350935) (lf 1098968476816801814) (lf 40134926016521)) (node (lf 89464347826477860678582280) (lf 963883580894396494) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 8855337975369133785142) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 141300532576326) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938927759) (lf 3178861) (lf 891802890870800420) (lf 96217938927759)) (node (lf 11879702673) (lf 7822338305145354944536) (lf 11879702673) (lf 11879702673)) (node (lf 14966972619) (lf 8855419052257054507084) (lf 14966972619) (lf 14966972619)) (node (lf 68727597867061) (lf 747672311913824264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 783715955561054232) (lf 1126010965704917034) (lf 5838921751)) (node (lf 16711622825) (lf 6862963506918730334248) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 738678858970333196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114248139091603013227069498) (lf 747674510937079820) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 52228882882575) (lf 981879287706239020) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105535) (lf 8043591158634331406380) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 1157516374705487908) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 9530343438) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294115631238) (lf 3227975) (lf 884758) (lf 900812294115631238)) (node (lf 1342130966965370923) (lf 1117024659922944112) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 113813212455051) (lf 1080963974583681078) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 141304022384748) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854093) (lf 3342709) (lf 882795693897973796) (lf 26939175854093)) (node (lf 134702591025317) (lf 6862963500321660567580) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 1135020364251758670) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982748852) (lf 135249057988616) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 810737553593761820) (lf 111063962566726) (lf 1269787)) (node (lf 4094124085) (lf 7379517376979811090472) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1157559254048997388) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 135249326424076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 819754099167117364) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 900814491930394668) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604047) (lf 1157533967026012198) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 6051225691885624573972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1207006483456327693) (lf 3490125) (lf 9224110711864247484442) (lf 1207006483456327693)) (node (lf 103365905588388) (lf 7895963147455695224848) (lf 103365905588388) (lf 103365905588388)) (node (lf 59929625469003) (lf 8855392020763685584954) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792233005) (lf 6124958618387998687240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 108862791794726) (lf 7674638256168252850312)) (node (lf 65425170161703) (lf 8043699236229295472668) (lf 65425170161703) (lf 65425170161703)) (node (lf 1786070) (lf 9298276037806919712880) (lf 1786070) (lf 1786070)) (node (lf 16645021910) (lf 78074720927756) (lf 16645021910) (lf 16645021910))) (node (node (lf 120409073885339) (lf 837759151492251678) (lf 16509747308) (lf 120409073885339)) (node (lf 16980091061) (lf 7600977385056530694184) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195851) (lf 1157560353694859278) (lf 67626341195851) (lf 67626341195851)) (node (lf 14093889002893577273406) (lf 666610817155891214) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125906229469349) (lf 954863187500105782) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229558850879559) (lf 810743598894448686) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 106390194915959185433296928) (lf 17247862826) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 747678908983590932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 918828892453732493) (lf 3375457) (lf 135250265948186) (lf 918828892453732493)) (node (lf 12819226791) (lf 918813497277120528) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769868) (lf 9150512912042392404040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13577380161132188991536) (lf 74769609441288) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 99516339658901) (lf 783715955024183312) (lf 13556596778) (lf 99516339658901)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 14295802005) (lf 9127862280) (lf 14295802005) (lf 14295802005)) (node (lf 1153058410315284664) (lf 693631315676971020) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 927833893154439208) (lf 111057923014730) (lf 86322065875085)) (node (lf 12819325111) (lf 1116985075021316136) (lf 12819325111) (lf 12819325111)) (node (lf 16846119115) (lf 17247862806) (lf 16846119115) (lf 16846119115)) (node (lf 3449251) (lf 738668411193950222) (lf 3449251) (lf 3449251))) (node (node (lf 819750800968704162) (lf 102265521160250) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 57730333745223) (lf 819754096684089396) (lf 57730333745223) (lf 57730333745223)) (node (lf 876647) (lf 17248977012) (lf 876647) (lf 876647)) (node (lf 3506477) (lf 9002893894868871446548) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 10872766598) (lf 3424565) (lf 9076897043945958047764) (lf 10872766598)) (node (lf 26940786663461) (lf 1117002669690388552) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 7600977391653600460852) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 1157533969039278148) (lf 1876131) (lf 1876131))) (node (node (lf 43433863667727) (lf 3514795) (lf 1125984577426128922) (lf 43433863667727)) (node (lf 3288719401) (lf 7526974227183351070744) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 9298140907827865796680) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663295664) (lf 84671522357256) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 116558702772373) (lf 918823943845543952) (lf 16778215466) (lf 116558702772373)) (node (lf 8120639529) (lf 8043618172535514284062) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 141296371859464) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827377979507) (lf 7305649320498383061004) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 121506572181645) (lf 1116985077504344104) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 7600842279266732589100) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 141297579278362) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 747675610448707598) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 91266444738582) (lf 92918464454791)) (node (lf 97318121824393) (lf 1117009266760155220) (lf 97318121824393) (lf 97318121824393)) (node (lf 972891882211819656) (lf 8855364996966898057270) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500755017) (lf 141300801011786) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955783) (lf 3375473) (lf 1107975676205809700) (lf 113810124955783)) (node (lf 11879653521) (lf 6346391615862070296604) (lf 11879653521) (lf 11879653521)) (node (lf 14966972559) (lf 9298239989218691383372) (lf 14966972559) (lf 14966972559)) (node (lf 13724918087124272185396) (lf 891787497708011528) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 84628054252200188107210772) (lf 918823944382414872) (lf 137447141638186) (lf 84628054252200188107210772)) (node (lf 34638576050203) (lf 9150359772062875484200) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716439) (lf 10805673996) (lf 16577716439) (lf 16577716439)) (node (lf 138555311341754) (lf 891789696731267084) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 86441664369572614550765582) (lf 810743601377476654) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 6863008545114027376684) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 90170758856740) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 882783599538503694) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624254603) (lf 3424585) (lf 107759119400982) (lf 13624254603)) (node (lf 24741897609229) (lf 138549404876924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 8855337977568157040698) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255266859) (lf 6051162634893771505672) (lf 8255266859) (lf 8255266859))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 909817291930681380) (lf 82209907356971112272592904)) (node (lf 134702322458773) (lf 6862999529118679597084) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448465) (lf 8855419057754612645974) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 891787499989942280) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 137452242026566) (lf 6107144219)) (node (lf 4094074909) (lf 819747499614322728) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1157509776159227918) (lf 14564384969) (lf 14564384969)) (node (lf 139105067049149) (lf 9224254819355742208012) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319057) (lf 954862087988478004) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 9298077842039919706156) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 1157559255793827878) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 693635713723482132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95118293049483) (lf 3391829) (lf 9076545766473557393434) (lf 95118293049483)) (node (lf 1433647) (lf 774698309201002512) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 981886981804605498) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175161551) (lf 639585920856735752) (lf 16175161551) (lf 16175161551))) (node (node (lf 150634838016020) (lf 3383707) (lf 135251071254566) (lf 150634838016020)) (node (lf 135802505322663) (lf 8855419025868775440412) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135043605) (lf 141300800765985) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403978) (lf 981874339568369694) (lf 891820485338775620) (lf 981886983818403978)) (node (lf 1564735) (lf 7896134297435675148328) (lf 1564735) (lf 1564735)) (node (lf 14832853195) (lf 141297177165844) (lf 14832853195) (lf 14832853195)) (node (lf 1056889) (lf 78072305074190) (lf 1056889) (lf 1056889))) (node (node (lf 1026919682362613922) (lf 1135007172595253302) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 118210990497927) (lf 900815591442022446) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826977) (lf 13154656324) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 107762072190996) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11208351879) (lf 3277113) (lf 10334978070) (lf 11208351879)) (node (lf 57727112241161) (lf 954875282128011340) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 918833288486420532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 141300398391364) (lf 16443547813) (lf 16443547813))) (node (node (lf 1216014783430770703) (lf 3228003) (lf 91270471270436) (lf 1216014783430770703)) (node (lf 3288702993) (lf 6715371531134182948888) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 1080973870188331080) (lf 114912858300615) (lf 114912858300615)) (node (lf 1666398940256174195) (lf 7305649318299359805448) (lf 1666398940256174195) (lf 1666398940256174195))) (node (node (lf 2080579607) (lf 981874338628845584) (lf 1126007667169984554) (lf 2080579607)) (node (lf 12416639145) (lf 918821193858514974) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834291348) (lf 1157503178955145228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727732068411) (lf 9002749775282748817420) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 8117414157133615939724) (lf 819749701120606252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 6715425585324827770924) (lf 1056831) (lf 1056831)) (node (lf 8389369941) (lf 1157532866709061658) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 909805195020812302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 111055640805398) (lf 110512261111943)) (node (lf 792726454291169416) (lf 1080981569252753494) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829174317131) (lf 8855401025763917086774) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1157562556744679498) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 111061680865316) (lf 7600770206283894702214)) (node (lf 64325524299813) (lf 8043492070646436053020) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 1135019264740130892) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1125974681820938248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119307280490633) (lf 1116982327987077144) (lf 108864805060676) (lf 119307280490633)) (node (lf 94905178124558541550600218) (lf 7895990182247599030312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1157532865769537548) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1125976880844193804) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187406) (lf 918829992434565166) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105521) (lf 7600896322462261133356) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 1157560355171254308) (lf 1826911) (lf 1826911)) (node (lf 3522835) (lf 1107963581578412046) (lf 3522835) (lf 3522835)))) (node (node (node (lf 909811796654784651) (lf 3162443) (lf 1107996566926999574) (lf 909811796654784651)) (node (lf 59926672416781) (lf 6346382602065745772560) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398212746) (lf 8043699252721969889338) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 630578721601978376) (lf 16846250187) (lf 16846250187))) (node (node (lf 79724190736521) (lf 3187075) (lf 11140415526) (lf 79724190736521)) (node (lf 1098979476296204436) (lf 819740902544556060) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948553) (lf 1135024762298269782) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 909801898767892488) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 1134996726765027356) (lf 135253487173706) (lf 50031738740763)) (node (lf 8389107741) (lf 9297996775047603634216) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 9529729038) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 1107962482066784268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29140078370853) (lf 1116991674574110772) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554316997) (lf 9298113870836938735660) (lf 125358554316997) (lf 125358554316997)) (node (lf 1004422578034032798) (lf 1318954) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473695) (lf 7231862348601457147924) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112710479126669) (lf 3359063) (lf 1125984577425588250) (lf 112710479126669)) (node (lf 25841409253391) (lf 819734305474789392) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298276008120105762874) (lf 112713566560397) (lf 112713566560397)) (node (lf 16108044462) (lf 6124985639985762959368) (lf 16108044462) (lf 16108044462))) (node (node (lf 3557007381) (lf 3506559) (lf 891803992664358950) (lf 3557007381)) (node (lf 135252279746726) (lf 6346436652957855711262) (lf 135252279746726) (lf 135252279746726)) (node (lf 14564368581) (lf 1157503178686709768) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445145505848) (lf 9224038646573628030988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237020685) (lf 774711505823563816) (lf 1126007667170312260) (lf 51129237020685)) (node (lf 8523341883) (lf 8855401018067335692328) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 17247322134) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 693632414920163342) (lf 2105585) (lf 2105585))) (node (node (lf 1324114368627277863) (lf 927843788759089210) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 117661167575174) (lf 8855401021365870575662) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810593) (lf 13556596769) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 9932996628) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1122313) (lf 3473723) (lf 882795691481792534) (lf 1122313)) (node (lf 57728185999397) (lf 1117004868713644108) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 1080962875072053300) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1157536168196784198) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3178857) (lf 9076545771971115532324) (lf 87420906365063)) (node (lf 7583703057) (lf 7527046284777389129752) (lf 7583703057) (lf 7583703057)) (node (lf 14027448463) (lf 8043735291414593568844) (lf 14027448463) (lf 14027448463)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447000599) (lf 734173610880778264) (lf 1126008766681628714) (lf 47832447000599)) (node (lf 12416622745) (lf 1134993975972691998) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 141296639590412) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 91268860657676) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870927) (lf 927836092177694764) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 7600869300864496861228) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 1157559254988521498) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 108861181181966) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 13288128534) (lf 110512261243017)) (node (lf 32438747504683) (lf 1080983768276009050) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486246157188956235) (lf 981884782781349942) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13282196226605860044840) (lf 141304022384744) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7600842271574514024582) (lf 3473779) (lf 135250937036836) (lf 7600842271574514024582)) (node (lf 11363716799950966136852) (lf 7600815248872875294748) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965261) (lf 9150666037728258162766) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 9127657480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878685320454292) (lf 756694358065217564) (lf 134153572876356) (lf 972878685320454292)) (node (lf 137451571470490) (lf 783718702595293224) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973401625) (lf 141296640262156) (lf 5973401625) (lf 5973401625)) (node (lf 68727329366109) (lf 9396092940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999903581619609742) (lf 981880387217866798) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 141298384584742) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 882786895388655636) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217707533) (lf 3342667) (lf 7231862351899992031258) (lf 42334217707533)) (node (lf 97318390243469) (lf 6346391609265000529936) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 918836587021303866) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 5460875831733246869512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697043081) (lf 3375485) (lf 91266713206822) (lf 114908697043081)) (node (lf 31339772698647) (lf 9150485866255372320796) (lf 31339772698647) (lf 31339772698647)) (node (lf 14631485652) (lf 9298276025712291807322) (lf 14631485652) (lf 14631485652)) (node (lf 113039213253971786519593046) (lf 6051171644292049518604) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 120407194837147) (lf 783715955963707422) (lf 16509747304) (lf 120407194837147)) (node (lf 16980091067) (lf 7896107275837910876200) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 141296774479886) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577470046) (lf 6051198666989325418510) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 160532187676709) (lf 900819991971561526) (lf 160532187676709) (lf 160532187676709)) (node (lf 56630687948871) (lf 9298276000423524368428) (lf 56630687948871) (lf 56630687948871)) (node (lf 761937) (lf 108860308766762) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 747678904822841364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 918820095555379338) (lf 3490139) (lf 10335617050) (lf 918820095555379338)) (node (lf 97318524477583) (lf 9297996761853464100880) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769924) (lf 9298077857433082495048) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974385) (lf 666607518621007880) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 734173610343907344) (lf 1125991174495895590) (lf 46731190542357)) (node (lf 3825655861) (lf 6641602572536254922782) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 747672307484598280) (lf 16443482325) (lf 16443482325)) (node (lf 136905775325369) (lf 693631311247785996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736280084) (lf 837761900606865448) (lf 1098987168515031110) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 9298239969427482083368) (lf 4228243487) (lf 4228243487)) (node (lf 14967070875) (lf 2105366) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 90169483231246) (lf 3318163) (lf 3318163))) (node (node (lf 96218610196615) (lf 1080966176089964602) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 1080959576537169966) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 2105448) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 7305793440084505690132) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 40134926082057) (lf 3375425) (lf 1107975676205760534) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 1117005968225271886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 972891882211819716) (lf 9150485880549023481910) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6912794663) (lf 141300532609094) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124972175) (lf 3244397) (lf 909817289648717860) (lf 113810124972175)) (node (lf 16174686383) (lf 918817895323631640) (lf 16174686383) (lf 16174686383)) (node (lf 13893197967) (lf 9150566957436944203852) (lf 13893197967) (lf 13893197967)) (node (lf 66528305913909) (lf 9002758780282980319240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 810737553325326360) (lf 7248609322) (lf 47832447049751)) (node (lf 16711622809) (lf 7379472340983537303592) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 1157515273583230988) (lf 14564384967) (lf 14564384967)) (node (lf 114248065300118170422165562) (lf 747674511205515276) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 52231030431767) (lf 1080958479508570156) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548473) (lf 8855247897879028072492) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 90162772344865) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 134149948997646) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900812294652502150) (lf 3260743) (lf 16375513110) (lf 900812294652502150)) (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1116992771602710582) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255283307) (lf 1157560360539963508) (lf 8255283307) (lf 8255283307))) (node (node (lf 44531361898509) (lf 3211639) (lf 882795694166409252) (lf 44531361898509)) (node (lf 134702591025301) (lf 7527046286976412385308) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965201) (lf 9298239993616737894484) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982617780) (lf 137448081276936) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 2080612379) (lf 819744752848519196) (lf 13288407110) (lf 2080612379)) (node (lf 4094124077) (lf 7600878305864728363048) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 1157560353560641548) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 137448349712396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270353) (lf 837768497676632116) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 7600977387255553949740) (lf 178126521466949) (lf 178126521466949)) (node (lf 6375989279) (lf 91266444738593) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1207006484530069517) (lf 3539277) (lf 747682203357724698) (lf 1207006484530069517)) (node (lf 96768634421388) (lf 8043537100045640073232) (lf 96768634421388) (lf 96768634421388)) (node (lf 59928551710733) (lf 8855401027962940342330) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 639585916695986184) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 111061815083046) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 918820094346887196) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1117024657439916144) (lf 1744981) (lf 1744981)) (node (lf 16645021878) (lf 7231763265011608305676) (lf 16645021878) (lf 16645021878))) (node (node (lf 120409073901723) (lf 900809546275553310) (lf 16778215532) (lf 120409073901723)) (node (lf 12684992669) (lf 8043699242826365239336) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157562552718147598) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893308837950) (lf 738668406630432782) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229559387750471) (lf 819750798149206062) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1827037) (lf 141303619682346) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 9002758786880050085908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171471) (lf 3408225) (lf 137449289236506) (lf 1171471)) (node (lf 11745419407) (lf 8043708236831480463376) (lf 11745419407) (lf 11745419407)) (node (lf 990904631520952460) (lf 8855401035659521736776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132188794928) (lf 9126985736) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117108525703317) (lf 810737552788455440) (lf 852010) (lf 117108525703317)) (node (lf 3825639465) (lf 7896026205547059920926) (lf 3825639465) (lf 3825639465)) (node (lf 16443416725) (lf 1157532865501102088) (lf 16443416725) (lf 16443416725)) (node (lf 9445854497302812229816) (lf 6125057699778824273932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230805) (lf 954855490918711336) (lf 1107996566927245386) (lf 121506572230805)) (node (lf 12819325103) (lf 1134999473530830888) (lf 12819325103) (lf 12819325103)) (node (lf 14698504347) (lf 141303619682326) (lf 14698504347) (lf 14698504347)) (node (lf 3482023) (lf 738668411462385678) (lf 3482023) (lf 3482023))) (node (node (lf 783718705347707014) (lf 918844286085726280) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729259986953) (lf 7527109350565335220276) (lf 57729259986953) (lf 57729259986953)) (node (lf 942183) (lf 17248993398) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 891794097059708948) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p42535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67e3b58c410ec217941d8839d0b2e0d3c2ee81790726067c09e81b316054b1e3b68c3f0ede30f43b58c410bee17cc2f683b1075638c432c86571756308c97692e725b21204028807100e629bc56781bf052e165c1a792d30f461dec3df817902f603a496392d4a5db1db461f85f307560c2496e92eba4662a6a974c06b000d4b9e682876d187e30b429d876b18821a6c3b086f111961dfc3f588c70efa1e943b78c3d1c62195c6118659175617dc2f683af074a4b6c969848104ca0f0c0e68e33043e1b140ec8b46a5a701440388a6f037e4b4a972c61f25c70f7c970c3bd25bf46cc41c52dd860e0c245a3803715354b6e14a8297168e00d453752d98ede30f43b58c4107824b5e61186571c614b5609e876d187e1dbc61e876b18821d842fb85f30bda0ec41d280e90a1e06343488acf0de24b340b688c70cb2195c3be8bab18461e94240807114de0a5c969c4bf01994b4614b84bf0d054b3e1a48740a59b0d3c2cb86f10e824b2e46292c991b62362963c543258b04dc54d5199a33208ea961c5f707620ebc03880dea58347d40eb5209a41a07c241ac7dd0fbf21ec41a41d19b5238340e887df24120efa957c76b18821db461f8c2d0d361dbc61e862d184218bc5a3803724a6042c95747bb8f061eea95fc3c10d754af601780069ad735ac3748d64a577143435d52b9985616fc58152b78b2e05ea95ac3bb2567180c41692b1919e222a6d6cddd1a76091c6d652af9ad20e942f683b103222b3c95680eb15354ab62f983b1075604da955c76f0eda327c32b8cd0a55301240b452a78eda1b72952c045000d471e22d91c694cb116c12380bb14c91e164678784a3fb1dac392858123cd1fa63f491fd07bd4a8e1d7839d0026004414152a18092001a94fc2b103ad4a763b786050cd94a6e2cf815b031d4a6615081d90455208e1c986ef24d2208a942c4c925094a5e933817aa4e717949395295873a17940da529382b2001a948c04500f14a362ee928d0eb54a3e2ee922b251b239443e4d2f8386167c697528b900a0ae2944d2570ebd4a1e1c1926ca3170e9c1cb918aa50b0f042104d2f8b8a17ea343c76f099e1a1a695cd2b1a5e0eca941c76f0d0d4a062cc859b079d49fe21d84a8a4fb20841c95277898649dc2fd527b887611f292bd257072549e60e481cb045520663e2832d0f02206293bc413095149d61f28006a4e712a4326866ea4e3011403a526f8f062222936c1f505d149ae3b1876716f949a63be88c6a4cf17743df88db10fd4996922817285670da41595263838616a4039818ea4c31774274887f11b6219a442c781110a177292fc5e1095149761f280148ffb164c32e825508ce1ff442ec88710b9496e1c9922b24af207c472c8e711c90ace19e82f70726495c15952598466004c2135257900a236c410525585420d640ec8d1f1a3a0eca929c2a106b236ce0ec825a9b6336c46d983b2a4a3071491985f30765493e0bd924d85721f044648806a4970764924c359059504ce0e28132835f07040d7524789920f0421452458f8a0e4c3c088269b6f169c3a94db59b6a36dc1d9524386fa0cc2920c013000d48fe0e482bb0446079a91dc1052476043291ec31b247715449195239886a48de8e1823aa46b07142aa8138a467071409c52318c86431a3ccc79911a221423f1c6030fc607ba917d19110a148a61a792288f3723043cd481391ce204a916c64b0c15118e21684628ebf1d8c2de875ea4571d8c3af52298eca165c1c9817b1042489e46d87bea44b1da43408393115a22bc41252238eca1da43304be997d2213a910c4fd09b5487e46d88a8a43b2304469521b8c1e182a90cc8e710dd485e4738860a42b1fbc44ec8cf1139484e8e1843697d31dc444e866497130b1c0f448418ed62e245f447f390f621023bac7750fe54846133823ca41f09bc11e520da3be1f828fcc4fd0a5a13623fcc76f0eda47e23bcc7790ff1482e3fc83bb24131de441b52078c92481621c91c30479480e8de83dca4031de43f451ff8fd20f848fec779108547ee4688798a3ef122c8fb4c398ede1db43188633187147e63188633199147de32091cba396180a429c8c110a547d63bc87dea3e709248f8c1d723df477c3f751ed80ae34ea8f5c6030fc71f8c468888ca3d3144436e51e79b1a47960728d76a3c7117c8eb51e189f61aea8efc8cf0fa947763b6876b07560e9435e91d30591476e467878ca3b313f408651d78c8247563bb8436a32b465442951d38eda1dac8e8c4ff0d75473e01480dca39b033c0048043016132ee3688cbaa397224c5c5c85508712e263b7876b17162e228e4c459238f10dc8e2d1b50775470e3fb885590f621523bbc8550c061ddc44951c18086004400351bf87c246f641d8850a37711648dcc437236f0efc8dac84f2367233c41651b18eda14a436e51af8086033c0584bf5840a07ba5c5c76f0ed6196c32e8bf497132e2c32b8b888ee71fc43b987e303dd46b616f81f0a35718248d4c043234f002400351a58086001a8d1c459077d468630183e1233f223441dc8d110751fce3f9823aa32f180c8cb823ca33b23043f9519b8eea223e4478602a333180c8cbc7f3232b230444751938fe2464646887e2a31f376c1068da0a31b139c1df518b83960a0a8c4c4bb052a18c43405187875e0eac0fa822ca30b17dc2f983e3083d) (q (ReplayFast.packedGroup 6 0xe941ce83350b06315c3888ca2987b0ebc1d28007185a076401e806304c130b61d783a504b930860b5823f0cb2014c03e8d3a968f0b7c6794b039a0233fc1fc8d04959f1bc42078a9b919629be45788488b27067c0e8c00f000d067e1d783ab234e08ca0ccc76f0eda1dac3b085f30bda310461e8c3f0b26308425d853f0c5a2c0c0e88199153606f41848b4717560a4432c868311561df43da8847033e04ac616840e833f067c02881991536164c61085f707620ebc00b801b01be29ba0cfc76f187a164c61084bb0eda30fc316876b18822d1c5d586590ec20a4434188ad0efe220c41288ab0efa1ed4454877b0ff61efc0e88e390d3a2ff41a6819915360c240de8b030a7e0eac1d28255039a0b4c0748103024e067c5674b478ede30f43b68c3f0b263084316876b18822d1c96b4c2d876a03a42874b478eda30fc0cc8a9b061206f42c98c210a7e1dbc61e84bb25162d1c028807300e22b3c537829725a61e8c3d287a70ef61df43bf87bf0f6a2094441819f02512d1e945876d187e1dac6208c2d0d3a2ff40cc8a9b06121dbc61e8593184218b429f84bb0bee17b41d783a5090209941da81cd03b2103c5a3884d052a087c957c7830fd930b63b68c3f03322a6c18481d10ede30f42c98c210c5a14fc25d876b18821d842fb85ed1c721bc432b88cb18461dfc424928b081e30b41da8480a517066454d85931842005c00d92c314dd0666581876f187a1db461f8593184218b429f876b18821d841d783a5255e4ae495680e9020203fc5fe8acf06920c0c3788199118a09943bd81cd25154ae6581876d187e1dac620869d25322ff2957c76f187a1db461f8593184218b43b58c4117561964718529982024ab2616c0510ede30f43b68c3f0b263084316853f09761d8418486f1118e1df40cc81bd0f4a2b3c0368a6f052e03320ccc0510ede30f43b68c3f0b263084316853f0ed631043b092cd0332195c5378071184507463488b0309be1dbc61e876d187e164c610862d0a7e1dac62085f70bda38c432c86571756308c616848100a201c40398a6f159e06641838303168e2ff40ec81d0985b1dbc61e876b18821db461f8593184218b47188657184619645d58691160614fc2f983b107561434616805100e201cc5378acf03320c249624c2d8ede30f43b68c3f0b2630843168d650ed631047188659175617cc2f683b1075e0eac1d2826503222b3c96281cd0ede30f43b68c3f0b263084316853f0ec20c2407a86f117fa232c0ec877f168e1fac14a801f043d2c0e3b78c3d0eda30fc2c98c210c5a1dac6208c2d0d362c0c619c3cd0c1a38ca581cc2d0bda17dc3b58c410ede30f42c98c211606308c240805108ee011c3b68c3f0c5a27a41d783ab1c6219645d5807100e629bc56792db060e0c241818b4715362ff40ec82350056001a581c657076e383a42cc60d0d75164e95780170bee17cc2c984268133026404d86728d8b469406e4593a5320ed43b78c3d0ed631043628c230cae33ac25b8593255e005c3b68c3f13d21d841d783ab186638c43178b470466080c96380511606119c96e88590ef621fc45485dd257229bc14b867ea57317dc1d883af01ba028404e92b8a58f1b1461192af002e17dc1d883af258d4a663628c23255e005c2fb83b1075e4a64963c0df25b229ba94cd29916071dbc61e876b18821b1461186570762011402192951b2a356458181951af94a6695780170be617dc21092e718671dbc61e876b18821b146118657255e005c2f283b1075e0eac1d2839d00220f9c0db92511afa30cc581811515351b163b78c3d0d8a2d1c95780170ed631042f983ab253219645d592c314de006497552998eda30fc3b78c3d0d8a2d1c3178e308d8b4abc00b89e90eda1dac2fb85f30bda0ec41d783ab074a4b1c94c8e390852109c11a823307820f0c0098c2d0d8a0b1c6b3813b153603dc56792d503214ba60918d7ca5cf27a40035299a55e005c3b68c3f0ed631044f485f70be617b41d883af07561a4434d869d185a2ff41e092850a1e040c23b8481008e001c008801301ba4a6403a52dd8eda30fc4f4853518660f9c00341998ed631041a785970ede30f425f8297037e1db461f87610762066296dc76b18820d3c2cb876f187a12fc14b81bf0eda30fc3b083b10d3614ec0ccc6f1118a231c3bd877d0f7e1e9444081790192177409e819900fe4a5458152c78ed631043b78c3d255e005c32c8bab13d217dc2f983af07560e94213823300264ba413052af8eda30fc3b78c3d0ed631042fb85f3075e0eac963862f168e4abc6838429046a196432b86111756308c0ec83c117fa1b1434e8d08a55f1dbc61e876d187e4b1c3178b470ed631043b092db006e00d454d8a6f037a12fc9578c230cae4b6402880cd0f521e04458867ea5b31dbc61e876b1882195c1d783a51a76015c1308baaa55f1dbc61e876d187e4b1c3178b47006a29bc01b8a9b005e4b7496d89e90bee17b41d883a525b2120423e83c107864b9c9578bab00a62b3c977c18f25db013400352af8ede30f43b68c3f0c5e2d1c3b583af074a099495781d90d894b9e3b58c410eda30fc616869b0ede30f41d783a51a7634f432c86c51b662eaa96cc76f187a12fc3b68c3f0a8606f44f48051019a1e8c3d287a70ef61df43bf87bf0f6a20944418129033e2b3c96ac069000d) (ReplayFast.packedGroup 6 0xebc1ce81f705054c4e1d783ab25894c463b78a8310422a8c5bc9311193200642fb85f3084e32e6000876f148217941d8839d24ea004465c8cef036e020c58a53118ede2a0c5bc829310422a8c00c876d19be0c242a181bd00a217941d883ab073a0024006800b008206dc58a9311019a1e943be87b5184204a2988c76f0bee17cc2f284b909660ad465c84a908de107a987c1bd025603343da88c90f4930860898c20a61b33040818c16a61717dc2f692eb23a6183423b486b8f0221aa984c64d089d4c1e3b5876f19c21db466f869b0d3a33040808c169017239c4054821875e0eac1d2839d24a201443b78a410ed633843b68cdf0be60ec41d5813701d22084003802b005a4be4012800916f22d6c58a8a83060e33a46bd8d570526066c0ca92291b2605f4575482187620eac2f9813701d21dac3b78ce10eda337c2f2839d008606dc58a882115d603fc96b806900ce330415a8bd50d36197471c482183720114028876b0ede33843b68cdf0ec20e942cb834f259e1efc3bd882126122f549838b79060e0a341c9837306da06649218c6ca60f1dbc01b8031191e2a0c1479306a6131dac3b78ce10b2e06e402892cf0f7e1dec3d18043002e0ebc1d2839d00c601ac54182b509720334144829317ee2de4141822504b94c1e3b784bd03761e8c2f983ab019a005c00d9305a4662a8a981c5f70bda4a540238476a603499c0bc52958ede17dc2f683b1075e0e9423c84410096013421e8cd501b6063c94a8cb915062bac58a80830286351a97fc3090dda04ac46688870f71074602581d0a5ab18c496a52fd84b64b760e48006a59f0d3c0bd4ca98d3a4b3a581cca91606381c1ff8e0c96b71dbc5ad862d25b92d6e3b78b5b191d2c3e3178b0ea5df17b41d883a525de041a97dc7b5119222023bfc77f0f4d4be62f985e507620eac1ce9233001206da2b0c7c70ac24bde3c18878a5eb239c3e4478d909e1dc43c68060a5d737e427f876b0eda1afc16392eb05694bce0958cff02f522fe46888bea5e3011494a52eb985a31e2680c76d0ed6181c35e4ca99606101c6544c798ede1dac63c8d0119c14ba615686bca5cf011c00352dd8c662de296dc1c90c1e079a96cce3b1c5b384c22c8e2c96b718bc5ad52d78eda1dac07f80fd0d7d4b5600e8d04a5a71dac3b68ce30ede33842fb85f30852325431692cd80363412961c76d0ed6338c3688ccea56f040c35d521f8ed617941ce83b1036e2c5c3b68ce30ec217dc2f9841f1aae383470e8d7b192a06741fb85dd0de249a44404d018cb62f62656c3af075608b263cc76f18f132a61fd8e1c99331dbc3b68cdf15462de46478633003e341263cc6570cba2f520cbc1970ed632bc3b78ca9075e0e941328bc90cb237e261fc7830f5530861748198961f006468242b5832e30b415a4a7d8016001a39dc1951aad0ad60cb876d195a1dac657876f19520ebc1d58bc90cb238c4316862f18f22d8c11a8017006a36b43b78ca914fa12fc3b58caf17921964675834d0522065c3b0805100f234040668047008a1e8c61f877b11b21cea12ad19f0c05065e3b68cad0ede32a40cb8b630c5e37da0cbcc2100a207343b68cad0ed632bc3b78ca90ec2065c63c853f097618b412a8bc903b2303c34e834906061bc415a88c4953f1db43b586bc84ab0a4432c834d04aa1a0c90f87fa832f308402881cd0ed632bc3b78ca9032e005c01a8a7d037e0a5c25f80cd0f461dec3fd8a9f181e07645e48659069a095254fc197006e2a7c01a8a7d0eda32b43b58caf0d3a4b320cbcc210eda32b43b58caf0ede32a42f983b10756065c34e869b181e32640ec8bc90cb2341c56f8103161d2b7e2fb83b1075e01f403d804301b9065e6108051039a1db4656876b195e17dc2f983b1075e0eac0cb8a7d01ba010c95b8adf00f6165c1a781d9181e0c0c92780e901ea4b0a927c1bb249d4ade1d88c2114361dac657876f195217cc1d5806d1792196471c8d070c1e07a41638b0f8276359c9748a9e832f30843b58caf0ede32a42f683b1074a02e40cb81d9179201f403c8659008a38e4163818c832f1dbc65484bf052e06fc6108051039a1db4656876b195e1d842f983b10756303c1a48303259a2a7c09d80e905722014403877b0efa1e8c41087c101920e4c0cb92b715bd065e03f876d0ed60ec40be80ff252a1afc58781971b2d4b3661085ed07620e9496680e901ea2b7c0c6804525a50ad63bd880505694b4e50d9259000d4b363b68cad0a860c0c3b58caf06921dbc65484bf052e06fc6108051039a1d842f283b1073a0ae4402877b0f461ecc41080c9024e0e4c03f819b036e2c3a610c3af074a098461052c78a8604aa92cc5f70be60ebc1d5802f24b14b160098232984330843b68cad0ede32a46fb862d18f218bc5b192c514fa286c3b58caf0bda0ec41d28bc90cb234ec71c80530c1e2b7c5c4819098431db4656876f195237dc3168c790c5e2d8c9628a7d0ed632bc2f683b1074a1a7434d8c0f193207645e48c2115be040c0c852c58bee0ec41d7803501bd4b0e09d8a9ea5731af471c51958c06465421a528b8776469e41a81d29a031db4656876b195e0eac1d286910d3a1a6c6078c9905a603a4081810115be2a7c0dd8597069e05ec2a18309025633fe3df88db0f65328e3bf88ac8137026c0034c3f8e0a1dac65785ed0bca))) (q (ReplayFast.packedGroup 6 0x337c2fb83b1075e0eac1d2839d0122026406f925115062a8c0cb82b500aa33b409180191a262de49758d3d0d3a305c12984ed98f234ea129c3af074a36ca0cbc5f7004e21642f6847c813321643b780270bee17b400b84ed19820264129819709f611e2129c1bb0ed61dbc6708597069e005c2768cc110ce1dc40bc802704a502663b5876f19c2165c1a7801709da3304433809915461db466f854306120ae407480f5182e0eac1d282cc8ee31dbc00b84ed19820264551876b19c2165c1a788670eda337c2a18309057203d460b80e907560e943b8869105991dc63e2878111c21efc3bd88c50ede005c2768cc101322a8c3b58ce10b2e0d3c433876d19be150c18482b901ea305c42c80270ec217dc2f683af07560e941ce86f10dda1cf43a086150d1a18fc301847d11160ad43b88c79105a09940ec8b790c660ef43be8d3d09f634aa3bec02710b217b42fb847d100a0ad215cc1bb1999026643388590ed61dbc670834f0b2e06ec013876d19be1d842fb85f30bda0ec41d783ab074a04dc983810101d2305c0bb87c10f8a1df43c0880711c20ae43a081cd04ca0262433c859004e1dbc2fb85f30bda17941d883ab073a04f40d98b15028633544338aa3026e4c1c98584fd1a7a3844715847908b60ad2276c8590ed61dbc670834f0b2e1db466f87610be617b42f283b107560e7434d853b09da04f40d98b15028633542c187050e7a23743be886911b213aa276c76d0ede337c29d876b19c21a6c42c834f0b2e06ec01387610bee17cc2f683b1075633fc551813701d205dc3e087c50efa1e0443488e109da1d041da8479056a4bac2308d3c99ff14ec0dd830901ee33360958cff02ed31b60418d5890b31dbc42c8c6d0afe3352636c55910b201340b5816718da323e1d2839d066531b62ac876b0c9e1c9242cc76f004e17dc2f985ed07620eac42c8c6d154604dc9838d9725d61ecc2404c6d81221dbc1ce85e5076206cc0878b1490cf1dbc1ce85e501220ec40d98b15022a1354666485981ca02423d9c60d23c102460138d171afa1dbc01383a5075e02441328bd504a235b2048c0910f661dec433876b0ede33842cb80270eda337c2fb85f30bda0ec41d5885909020ed41e08cc10d3614ec27688d981d203dc09b8aa290b30ad40138d17100b009c3b78253875e0e9402c826117a902463d9877b11b21dac3b78ce1069e165c013876d19be1d842fb85ed191e0244660869b0e821ff424082b5076e31e470886bf03b2094a3fec61107991fee2fb85ed075e0e940268261013311f463c82b481231dbc04880e904a6026460b80f5255a2a8a129c76f0eda337c5ad8d7a8133024407487fd039a1ecc3bd88d90ff61dac3b78ce1069e165c0138a410ec207740ec822517aa026400482530d221d0463c8197100a001a129c76f148217cc2f6850f079620140cf40998ed61dbc670834f004e17dc1d883af01b62a0c029828f1a42094c04c8d0e900b009c2fb85ed009611f2048c7fd039a1ecc3bd88050f7e1dac3b78ce1069e165c0dd802714821db466f85f707620ebc1d2839d259e05dc09e82b9182e216454180db00124bcc112819f01220cc46368b14a5e700fc5ad81011ac94a66025800690b31dbc05c805310b22f5215cc69d06060ae242cc1d9253201023fec76f0f661dec3fe8cc10f7e4bcc42c876f07620eac2f980e902762a8c07a8c170bee0ebc01380df1506323c64c930303b2014c5ea52f38ede17dc1d783b1004e037c541876b19c2165c0dd85ed259e01540cb84810782323c27e876f0bee0ebc1d8802701be2a0c2f983ab027633c400d8aa28ffb1dbc2fb83af0762009c06f8a8310ce1efc3b58ce10b2e06ec3b68cdf0bda1a6c29d92f3259e13b402a83b50ff94bce3b785f307620eac07480f725e54c0e3b785f7075e0ec401380df15061dac670834f0b2e06ec2f983ab02f633b4074801b25e704ec55148598ede17dc1d783b1004e037c54187b30ef61efc3b58ce1069e165c0dd885907820ad402a91e502f121663b785f7075e0ec401380df150617b468b80550ffb12040cb47b38ed61dbc670834f0376009c3b68cdf0bee17cc1d883af0f664bcc60b88591546150c1848129024e005c07b80df19822a0c00c801b16f2323c98181cd03b22f540298429051e0ed41e082b509721ff2981c3af075608d242cc76f25e6305c4628a410eda337c3b585f307620ebc1d583a5073a04dc9289307020235fc66082c725d614ec988830716f200ac003885926054c461d883ab0be604dc98380271a2e0ebc1ce83a524a21db43b78cdf0ec21bc49888a8300a609945ea5311806200cc5ad52f38eda1dbc66f87b325e62a8c98892aca63733343688198a6231dac3b78ce10eda337c34e82ad1afe13fc35f52f3860606ec2a180f5024d31b60a08c6c9ad735ac6b447eb8f6e22bc3f552f1837a4bca8f0c76d0ed64782610c8c90f692a7e1648a9e97ef0ec402192f0804f009c3b78a411043001c02291e681331dbc1d7839d00fe09bc1418bf6804f1dbc4108aa3262202643b6876f19be17dc2f283b1075e0eac1ce80dd001600a401381b716b62c546108d7aa6234c4400583af073a0024141800d262f1dbc2fb92730ce54c46988876f0bee0ebc1d59313263608cc0fb9273262d4c6e000876f14824c66007819ea62f4c443b78673262b) (q (ReplayFast.packedGroup 6 0x2a9400083b10bee17cc1d7816f06ee325421386b90022037403b43778ed615849568aa502de0ed43b68ce306121a4401387610c5a2a7c6b281231af505be3b583b10bee17cc1d7842925a632545428b0300220372048c76b0ac2291c1d885f70be60ebc1d587b302de04ec2148aa5192a4b4c5818a850d8a02420b7c7b30ed62bb40dd86910eda338c52380270ec217dc2f983ab073a005c56783090a8605bc316862f192a2dfc20f803501222a140288297097e03343d087a90f4e239c44388af0ffe23343db86ed02521b1c0038bf7162e04540898ccf1882461417881f5197a07ac5fd808306ee09d20b7c76b0eda338c56785430612005c57681bb0d22291c3b086f1119a221c3dc812902de001c0cfc76b17ee01140218b170e76364a0b7c6830ed61db46718acf06122bb40dd86910ac21ecc7068d6510ce306452385f70be60eac1d28091105a34dc20f8e1d02de32541fa921f0092067c11282c88d071dac3b68ce30d222b3c18485430ec21bc446388c911561ecc7068121004e17dc2f985ed16fe0a5446e80911a6e107c70e8c9507ea1a0c2308481195d23763b58a470072001c031806511ba2f62567c76b0ac20ec42f983ab026e2a9235cc6b90eda1dac95f4a9f897618b429f8ace90cf1ae43b6876b25d11ae63b5860f0d7230b45ec48598afe113235cc76b10ce1ae460c860f10b218342b0876d19c6291c1d885f70be617b41d783ab074a2de456f818d008a001c006800b083e08b454f4b798ed61db467185f70be60ebc1d5823508522a7e5bf8b5b153d2b7e42c860f047e18342fb85ed11ba11dc02380750ed62bb443386b9183215843b68ce3004e2b7c64a862d1b5235940e780f516fe00c45524adf8c1e1dac3b68ce3004e00d44338b7f0d7218bc60c8a9f839e36a246ec23f0ed61db46718027195e2b7c03e865b1c6218b43178c95006a2dfa42cc60d0ac21dac1d885ed074a216454f819117b232bc276805915d9219e3b583a50ac20eac307876d05921afa3e4d2a5031915863b58a470bee17b497587c90ac21814306886725ce11da2b0c5610ed6291c57591dc8f9315843b58a47076217dc1d78aeb0f92004400680dd16f22a123e4c76b0eda338c01385f70be6474c306841f192a18b46fb45618eda1dac2b0885923a11b8662086e111b91586975876b148e01ac00392eb26161dac0388a8500e62bb402880e9075e0e943e4842b037e1dac97c8b1718f232f421d8cdb0b1616d40a1856102e931e601384bf052e06fc04185bf01921e84430c8e710c212323e4c105058e09721c5c1bf010616fc06487a10f4e239c45787c90f8606941c58172982f221c458868097ab020c58b4b8996fe4b5464a4b798ed61db46718027076217cc1d783ab00260034116813916fe2c3c5524b15849236a2575c60f17112b0e2cb92cf14aa1d02048c76d0ed602449758a9f0c1a4aea276c4ed05692a8e1d583a503920b246804091874a17b41d881910121299e013876b0cb2014c5764783882a0f2a048ca6723ce02442f283b1073a1ecc54f82b518f234ec707845b1c5215fc0b18783036d2a7e2fb8a838bda120246ec76b258623746674a6781220ebc1d292fc94ab23843e2c8870f89237608b8d8091b30eac1d28a9e90cf17dc2f6860b0c1a120242cc3af074a183c132482d9a6e364c0b68d648f071db43b585f70bda126c224844f0c0a0fb435d83c109011e066c68e050656374a048c3af074a0984048444384ce19ca129c7830fa5024612985ed074a0ec4048818f012b012c2fb85ed07620ebc23e82b50ef631e406f80951c5234ec1f6845b082a383a129c5ed074a0ec4048818f0bee0ebc06d878104a61dec21e844301311dee15a8c790ef5094e2fb83af0762036c2f683a5031e11f415a92eb18f220b469d825314a920b66ca8d3b02da359a403c41500792016013876d18e218bc5a847bf8c1a182a3c0c3af074a09823bec32b047502663b7866c812317dc2f683b1075e0e943fd804d0092036c048819101320ad43bdc3af074a34ec130877184a6295402c8a6684a7015402b8ac2813317b402685f708f902462fb85ed08fa4baa013c76f0bee17b41d883af074a2904013809115d606440c7809904a64b5c9758771001a001c024929501b6105401d4771874a009c2f683b10ede0244575819104a64bac0c78a410bee1dc4003804d08f91dc63b6876f19be0e9401385ed07620244575819101d21dc412992d7154606f404c80170ec2150c97f86c70be617941d5839d00160bc4296931a8133094c04c80270ede024457583a50bda0ec40c8876b0eda17dc3bd86bf0a1a12023bdc76f01222bac1d280270bda0ec40c892d7013229042fb81030ef61df4977847c8efb1dbc55185f7075e0ec401380df15064c4c5bc8c99003232e23bdc76f074a009c2f683b101222bac0c88103013217dc2f984810c1a109c1e642538ee237f204cc76f0bee0ebc1d8802701be2a0c3b885ed074a024457581910be60eac9758d0901322de400c93048133009c1d8876f0ee217dc1d780df1506094c04c4771874a009c2f683b10ede024457581910ed633843b68cdf0d361a7498642538bda009c1d283b10ede0244575819125d634f415a83af1c72099423081db1c22065e27e83ce81330ad4013876f17aa31e48f64091804e1dac3b78ce10eda) (ReplayFast.packedGroup 6 0x1dac3b68ce3148e009c1d885f7075e019c54280dd01b6054c64a862d1c660e2c30884630795054e048876b0eda338c0138415006a0e2c5bf862f1c65019e01780910ed61db46718027076217cc2f683a500ce054c0c88aed081e1054287838b198a38cc6b48d3d01f618bc0298c1916fe07645ec440f8ed60e942f683b100ce054c0c88aed002e009c25f802f07a200ac3b68ce3148e1d8464a862d0a7e20b4206884b000e221c3fd88b125a1054e00b8027097e0a5c0df802f07a21dac3b68ce300a203343d587a7105622bc444884d0f6e054c64a862d0a7e10320a9c017005e02443b5876d19c6009c3b083b10be617b42f2839d082a143c662853b02a60e2c6ad8e331c2218bc2718b7f0bba00dc55283090d8a04a21c5c76b0eda338c04881530ac2383437491b11c25054e8d88d6a80cf00ac3b58a4710421dac1d883ab0be604ec55281cd0122009c2f683a50322054c57680f701ea331460c850f00ce014c02a8bd9195e07641e08b8880cf0ed43b5876d19c6009c1d5839d19da103c00c8c9516fe0f0492a84ec805f17dc01785f3084e019c3b585f7075e0ec401780dd150a1db46718027192a18b46ab8d05017634da0b8c421160632520a9cd1319e202ec6a1406780561dac52383b10bca0e740338153162d019e015876b148e4b9c0b880e90ed6019c5768051004e17dc1d783b1005e037454284bf052e17942548cbd23ca0e2a0b8c76b00ce2bb402885f7075e0ec401780dd150a1db467180270be60eac09d8aa502e20ed420784271929103e2a184bf052e06fc316801b019a103c3d4c7ab105621320b8c76b07620eac2f9813b154a02442fb85ed0842143c64a8cc5003603dc678406780561dac5238171162e019c003417180561dac52383b10bca0e740a9d2a50369019e3b585f7075e0ec401780dd150a009c2f2804700ce01a42548bd9195e32f432d8c6c805f00ac3b5876d19c6291c01383b10bee17cc2f683a5002e00bc316862f192a2dfc35c841f006e00d45528a85037a0c242a184bf02a6033498787a90f561e9c0748887105622bc41388890f6e04a40b887c901d202443b583ab074a2bb407b80f5198a30641e082d303b201f20b8c76b0bca0e741d881b7162e03a43b085ed074a343c0c8819b033a2bb41c981710bb9054e3b580270eda338c017862d192a18bc5bf8035150a00dc55285f70be6107c35c801700560ec42f683a500a2054c53380e903222bb402980f517b2076460c4a6780a2009c25f876b0eda338c5528543061206f40488a470ec204ac3dc8887116219fc3da8aed14ce01545ec8caf03b20f0460c810b198a1a7c6b447b5876217b41d2818f0ff6001a0a9c051004e1dac3b68ce3005e18b464a862f16fe00d454284bf006e2a942a18309037a17dc2f9841f0d72005c0158a47076217b42f283a5119604ac3da88c90f4a032c6b18acf000e041c977818f0952054c5ea8cbc959f01443b583af074a0f04657805704b62f62465c0910ed60ec42f683ab074a03a40c882d315da03d460c48c781ee164497845d7802e02443b5876d19c6009c1d885f70be617b41d785d90bae12fc25b8a85195e036c01a803300e201bc0288b7f154a2f64576830706964bc407b8b0e90cf359416982b118311ae6013876b052a0a5c5bf803515091586048876b0be617b41da84e7159d13966a5876b185a2f646ac82491a9900be3b585e5073a0ec40db8b170056291c2fb8d571c3a35ec0ca8d93000e013435c402b81221dac3b68ce3004e1d841d885f30bca0e740178c95097618b429f8867002e00340db8b171c66355c70e8d7b033a1394552802500562a145bf8297060e1a0445688af1196158437744e583721dac3b68ce30a7e009c31684bb01221d842f985ed0bca0c2408a8ccf0a5a1b1c37788c71196233446488af110e220442487b90bba103c09584e5076a2c3e0748acf8a1e33122b0c6c70a2e1582433c0270ed61db4671802f192a18b41d885f70be60ebc1d580dd150a04e49668aa48d73389c254848b197900be56783e5161e2b3c1f280270ed6219c54284bf052e06fc3b68ce30ec20ec42f985e5073a005c017802d036e2dfc5528b170c5e0c1c2a18681115a22bc46587b70dde04a436386b8961f17dc2f9842695bf1dbc3394acf8ed632f45678867150a1dbc1d885f30bca0eac1ce8139036e2a9458b808319de0064339931516fd2b3e01384b10ed6219c5428297037e1db46718761076217941ce8017005e06dc5bf8b170c5e020c34080cb153f22c446ec8870f51219e1d885f7075e473a3d0c297097e0322362c1b7033a2c5a35cc1150ac314b4667446380ca001a0b7c58908c502460b783a50ac217b41d880910322063402283778ed6291c003416f8ac20ec43b5876d19c6009c2f283ab073a4ab4552816f001600240db8b1706ee32543168d7b02260ba4620437782de003435c416f8ed615849568aa50eda338c01383b10bee17cc1d78377192a49642138b7f00222c3c06e8a84812315843b5876d19c6009c1d885f7075e02449568aa50d8a0ddc0b78c9501be496439dca85161e2dfa362c76b0eda338c2b08091255a2a940008aed004e0ec42f2839d001a00240db8b170d7232543168d651af6355c07b8115032a33146678d9309aa058a35cc5f70be61a0e3d9841e82df1dac2b08091255a)))) (q (q (ReplayFast.packedGroup 6 0x1a599cb6f19692cb63b68b2c95db1dbc3b68aec962f1dbc3b68b16965b2ccc5a28b350c5a2cb23fcc76d0ff22f02542c45923ad1fe63b68b5b0ff22a125e0cb5b190218bc5ab4b8983ae1f5630192b10fa92dd63b6802719b218bc5ba4b7f8ede1dac0138cd30e1631825bed191105d2de695983be96ef19142af843891a7466c4694b71841e3432599c76f0eda2cca5b7cc250d9e32ca5adc76f16b5110e2418442948f1dbc3b6876b148d2db63f983e096b72dbc3fc8c7e95bf1db40138b5b15be18c46494b2f8ede1db45974b458c5e18c45f24b3397e62ccc3198be2968715fc26e4b2f97e22cbc3178bee912322443014b3d8ede1db459e8c39183a18bc60f4b3d8ede1db45a18b450c5a2cf25b5d1eb03e12c5e6178b410c5e30c2587c70b0e124812576cb6b16da18b45aa4adf8eda2d6c5be4acf890610e2552d1ff03e52a163168b70950738fc3d98e12912b2254301488d911a180a533c51107c1291e66e8b770c663232465c68d1bfd22b638b8711005521be38a870f0055219e22891d490971dac15a8c550e12313a424c4591b1d211e3249238905b2eb455e805514c520861fc83ba8ff7484c11e47ed976a1c2c5e847eb9a82117c71e47d39942327432c8bc08f93180c8cf83dc8f7306ec07b830502551ed635a860a8f6304b408547ab82d213742e581b6884b134c15580dc8847108c2f884248f4f0d8c3a8473b898249fa370c4c90b3617ea340c7690d011b1626880da8d730a2c33f45d78d6e168c3a74191838606422b0c34f0e7d13b697a87b089cb0c4403344e38bbe178c23e44678a8e172426185fa88c70edc25a8466881f1c4483f438b83760d040a4817686ef068c2b192f70fa50b4e29b8115024d087e0df80550b2a05ea0cfc1bb0696014c0bd419d85623fa20cdc4ff09b505c62ee92fb024d04e6023844880cf152c09b402b80ce00ac3b585f70be604e4004801102e104e609c802b00860dda09cc5ed0bee019c0cd84790056012c09c800906ed066e015813900121dac52383b10bda0ebc1d28caf04c22f64276805915da4a840c741398ed60ec42fb83af074a037c542813904c21dac6578bd900ae13b209cc5f700ce2a0a04ac61f0fd207c2033c76b0eda338c52380270bee17cc033809503360254033876b148e001c015876b076217dc2f983af075600240078d05084e08cc09c8c9516fe007c552419b8c5a18bc64a8b7f257a109a04ac067005601fc3b5876d19c6009c1d885f70be617b41d280430092063c57681bb1bee18b43178c9516fe109c01a80170d7200dc5428aa5097e0c242a180cb0f4e22bc3db812b01ee03d44658cc518320f040ec877a812311f41e44067805600443b58a47076217b41d783a5234a001c024818f04c20252015c02b00ce1392017d1a7077900ae0158067005e02443b5876d19c6009c2f985ed075e0eac1d2819b05a60e2c60c862f16fe08d420a80371ac6143c55280f91989066e0158067005e1dac3b68ce3004e0ec42f283af07560e740cd862f16fe08d401a8037150a2a940db8b170102020c5fd8cbd230e0f8c370419b81d200ac3b583b10be60eac0cd8aa5033a04e20cdc76b0eda338c2a1819a833b00ac017876b148e0ec42f2839d00662a140db8d7b162e06540418d93197a49d40cf87fb1c61066e017819d002e10542eb819a833b019c3b5876d19c6009c1d885f7075e0eac06e82350e75066e3b5876d19c60c2467480270ec2341409586b9182e1ee2015c067005e0f443b5876d19c6009c64a84bb0c5a14fc10f840d109222bc3db8ce9071603a40158aa5061204aa015c76b0056306403380270eda338c64a862d043e0e2c67484bb0a7e00bc1e8840d108e23244408761076217941ce810101fa06dc6bd8cc515da2c5c0ce85910bb900ae10f80270ed61db46718c950c5a019c67480911c6636a425d853f005e0f44206884b110e209c0158a470ec20ec42fb85e5075e0e7418182af000e06dc6bd819f162e066c06d8393052e2a121c5c0911c6636a43b583ab074a219a10fc76b192a0ec42fb85f3075e0eac00b80dd150a006c09c8aa482a7356c6ab86e91ab9019e10f876b0bee0ebc1d8815301ba2a140df806701d200bc1e885f30bca0eac1ce8139036e2a9458b801b003232545bf838b07c632f456f80831a8a044c9368c4087171dac3b68ce30a860c240488ccf022a16ec6bf81270f62239c437851d0dd235ea10fc1530ed61db467183b10be60eac09c8aa50a860c24013876b0bee0ebc1d8815301ba2a1425f829700ce03a4015876d19c60484987821f0c5a18bc9698c9514ce2dfa10fcd0502a7019c07481cd0ed61db46718027002e054c35c838b006a00cc5bf8aa50c5e0c1c10f81bd0a861fac095438b82a600bc20a85d70d72005c03380e900561dac3b68ce3004e1d8454281bf071618bc5bf8037154a0c242a1812b261e1ee444388b10cfe01443b58a470bee17b43da848115da0154657438b8ed62a140df8153005e10542eb86b9002e019c07481cd0eda338c01387610d0222b445988af10561edc3f6821f16fe00dc5528309258d087e183821e82a7005c01783d10ed61db467180270ec2325425d862d0a7e103442588871162054c54282970d01054e1d885f7075e036c013876b0eda338c64a862d0056291c003819f1af5019e017802b0122) (q (ReplayFast.packedGroup 6 0x20da978c77904714bbe20a83cca5d70c2441452d788220fb296ac20b03a54b4e78e919b1c912fee5fd8274a5a343bc8cd8e98a49f09249274e5d9f0e466c72e52cf84de0b7c0f952cd8c3a07ca963c7d107254b0e24184a5252a3de28c9d19304714afe41d8dff07c14af693488eaa57709bc0f952b185ba0b64414529b90ca21f294bc25507bd4a5622c9194a50f4acc60b52858a921bfa63dcc7b0e7a4b24454527f88b20eec6b58830a4eb46d421a526f802200347af8e7904de083c3f1526d911e09bc8ce8238a4cb0044006901b1ece3a0c137820b0fc5498e126845f249f493c92cc559086d495613782388daf1b6436b876306ea32f43ae525187fe0f7a927c23b0cca31b61918c6ca497116421a848307da0fcc60b521f8c2208fc90f9239840a0792914c2d5040a080290fc4510cb60f2c1f98638a43708940f046a78dd21a9a65ac6151969484e24591bf086947b618782ec857b0af411192daa3cb120c8ca51e18c2207a28eec4cd01b9474613c91cf844207fa8dec475079d469e15681e0a343117c8cfc0bb00bd466e1248d96a313116463e51879ed2233c82c518583fe19d433784c51ba537fe24186749ba70aa49414db7847608e41918db384ce239a630c43518c2198a612cc250c6d365e10c81d29b2708140e94d8fa33a477c66f4d7f84fe07fa6b6c3ed07e60eea6b5d19d10a6224c11c84350cc6099c6304d6986c21d4a6b1c2030402099c1028d629acf0fcc24183ec9ac708e46a1d1ef03a534863a1872a9a27224c11c86631a1f099c33b86709a1b1f743fb8cde9a03116467fd1c5086933c6124845919d210d2676c83111261992674c84f10ae477c670c77919bf074c66dc23919ab081413381fe999f1ba444688bf0db133363258b6e998b0d4c1304cc18cf6090c3314cbd910a23ba31ac635197719dc3364cb98c220f3a65bc24d08be199265ac6e90d46195c31a4cb383924a92657c48b07be46f421a4ca9886a0fcc60fc45107952dbe0e4921a959f01140be81669587117c21a48e78c9630b446dc6750ab22b3a468c2ad03ad233e24583e0919305f408648c7994621f2460c55918d90dde0dc8376917706ec94b48b98376499245bc619183d22d60dd8ac2915f0d1c92748a5861e4a1a44fc53d118d22662c88cfe910f06ec914487b809a2dba3dcc53d0f711ae63b486b885a706f416944638b1a118a2b0c7650ac121de3b38ca8905706ec96746f18ece1bc2377c7670ddd1bae3b386ea82f306ec0bc4177837605da0b9c1bb02e505d60dd817482f706ec0bd475b8ec61d6a3aec7630eb91d5e3b187568eb31d8c3ac40c5837e0312063c1bf018d1bb63b386ec819b06fc06640c9837e032233ec7690cf904ae0de812a824f06f40934129837a04a239ec7650e791d063b287408e7f1d9439f467f8ed219fa3d7c82b0f5d206e415881a900720ac40147c790561f1a40ec88710ed1f4644387d08f2f20743cb478b903a1e2a3cac87b0f291e2643d878890cb22bc432485b915e216a400c8af100121c6464887090d32324434480d9192203243fc8db10fd21d646d8874902b236c40a40e791ce039a439c8e710e50c2e452830a912f229445d48939182227a3c8c8c10f21222646888988f0f23443c34883919e22e2440c8cf112d1a3e45b868e90ff22d434746039126180a2eec8890bb921f644185dc904f22042ee482590fe1772408c87d0bb90e4e4138392901f20941c9430b901e0c2a3d6c8110615039e3d680e68f5f1ebc07341a38372068a0d2c1b9034906860dc81a0819706fc06541a78372069a39dc5c50e75326630f81f28baf1dac2eb47a78ed61e9a362c1c70d89019e0e280668f4306fc3d0438b8b160e2a64ac76925a1324e2a69284990b070c94d4c818ed636da63fc3152495037e0e380de81b3071c06c40dd838e03720c6c1c30319036e0e380da8317070c0c5418f8386063a0dbc1c1036d06ce0e081b298fb192421b4c7b8ed2462209dc1c5027504d60e28134826f071409b41ff839607fa3a9c76b0ea51c0e3b687028403072c10042038396080a0fec1cb03f91c063b687008dff1db437f46fd8eda1bf237dc76d0df507960e481e483cf07240f341e1839207820f1c1c903c507a60e481e8836307040d841b5838206d23a8c76b0ea11d3e3b5874e8e9b1dac3a6474b8ed61d2a212c1c7084913960e284e498f30d7c9314c6d8e5e1caa630c677090619c2414c3930bba49bc4144c4f84922f5240fc393065a204c40f4c4185be405261cc81f072530c61c9882b105130be252801107e130b6325872c984b19dc3374c1f841a07c260ec6450c8e18fc88d4c19819e02b260bc45907752fee45387ff91ce1ffa5fbc3dd17e720ec3eb4bd58faa074a445c88b0c051dde3bb84390ab22fcc26e4b3397aa1db45994bf38a2246825f8d1bd08712fbe1068db097cb4b841ee4be3a5be0eea3cfc81d0f3d1e7643d879c954b187c5524bd987f220e48d983b8968b145c1f04aff968a2b7a535caff010629aa5eac76d17aa32ec0cc4bd58d9a1b546144b018eda1dac6488709190929b6580808314d92f4637486d8961b2c340418a7895db1dbc5768bd10c6618bc63d4bd18ede1db465b863118f92d165a287f89783083c0f84b6f8afe113a5adc76b0afa1c92461c8a51185235645288d4968b1b5459e4b35801a) (ReplayFast.packedGroup 6 0x3104325861d0c061fcc447885307b2223485891fd1116220c4449191193207c48d78267041e144426c84dd09be13bc27d855918fa10e4228848307a64cb43388cb526424cbc74951afa32218748d78c9887b3192c8fe83f307b20f7c241851109b2137427a84ef07820f142ba932d0c1617ec00284cf09a219c403c8077053249be1af825ca4cb18d41fe90aca4c7192c93151af84ce4afa72ec5750dc10f661f98e5d07b118d67ac861d0c6a43ae22c8fdb911e180c4298fd58fbe3e0e21b8f618ab2352626d84df077d18d61fe86351eb1201e27d83cc8c6b18d46a4861d111a46444034d498c3a22348c8800d002249bc16f81f103e6083c1378e5a900f004430e9265259e3df231ac61d111a4644382864b0c6a201c80b82df264607ca403c61d111a46444478853233a1e6c24192c3086a10e4137920f08ba07cc04782dd05be053c1bbc5b506ed18d630e888f10a64674449864b24c647f444688892322201c21a8437090615641f683f107e6104c20884150a4a352431a86e91f063d841e084da9f0718747788e4705be2f027b0d32d0dae17ec27a83cf0c1a370680e80e11fa9352632591fd1b4e3c2c7b084750bf5201e30e888f0c9647f444691910f3611447b08dc107da120c6a4826f0fc607cc0468205041e0b7c05c88071cf135261f684a51a92359a6e0c61d111e214c32584511ec2223444483f3082a3d9c31a86e91f06196c31c820f1b823a4a7c1c61d1b6f223c429919d1b6d3d9e24183e326213d8632591fd1b4e1b5c7aecfd301c2406a7acc3fd211d35b694a860309061f7c6b64e838b02136a735c4f909b5370630684fb079d359e1f684a107920fb427a84ef092617ea36bc4fd09b2136c1e4851f08224c821fec70504920ff463d861d0dad31ee22c888f0c06222c42988930fbe477c21b86650cc60eec1df81d703a6161c1a486a118f51b5e1fe8459049246bc3258e6b0dad344e3fb88e78fbe21541dd8d6708691b5e94a888f0906344a1fecdc111ce09241fe861d111e2234445919d2322477c11c826f0dae3a0c0048f5d1f493a0e12492d51eb23b0a36bc2490c3a223c8ce823904de22348c8889310a61b1c74180091eba3a7c32586d708a2493a7aec249047209bc99288b69d3f3d9c0708f5c9d0718744478249233a08e444591df04ce4b5444691911d3e3d643258e829eb3092496a88b705be39fa741c61d1d06145c95f4e9f84924b5474092771d8d0ff6473931f0c06222c3f991df07fa43b4875919b261a3a5c0048f8287fb4c7c447919d1116477c44688bf1126214c30183fd0c96493a1fec7f3263e1b1c22883fd00121b5c67b930d1ec203847ac4cf7a04a03847ed46d789fa13641e484db0b86107429643fd88aa117422887f3263e1c1496883fd233643821fece9d19ee39ec28b8b4507be12241f983fd07921b5c27d86e91d3d4c3624591f71c8a0f82473c011001a0924473861d111e2234445919d2322477c11c92d504de396493b8e6691cf239c8d7d19d111e39ae30a90e091cf092411c826704760c8c870861511cd397621c8e458a224c326e0cdc11c8a3972729c5470a593916124861d111e467411c826f04ce08ec191888b23be224c429864b249e498c2288e451ca6156421c84831cd6092496a8eb09ca718744478893233a192c124823904760c8c30187f30e561cbc33086771ca539ae79891af1f29394e32582670ce2120c26e861d0a220f848974e458c9647f413392d5185a156421c84830ce24cac1e484fd09de13ec722932f25060eb49904e459cae39148d2860707953916722929f1ca5395e735929f1cad4cae34384cf075a4cac9905331841a393a990c5690aea17ea72ec2491b824c7c447919d0472099c11d83231116477c44988530c96498c72e90ed21d63c648cd8e97264215646165321911e214c21c91f7090646bc7c14e5d84924c7c44591df111e214c325919d1126498c92784510472099c11d832326420f2c1e48607185a13bc27a864b0ab215d421c8483013219c472e932f0bf60eb4941532f89a61a1401e803b25a70c6c1164e5da5a2122c72e91a525a54cb61d683a30386071c12e807ca643192c98f888f233a214c124823904ce180c3f993210ce94cae27793298a8e1362990c3f3090610e42ac84dd0a220f6486e531f8c361854877527785be22da6e0d2770c964c841f680990a8e4cac8ce888f0c3a18549948dc10a4a104498f532ba4ee4c84325824904724c8e1338674a643120c1f185c909264c843fb919d10aa223c21a861d0c2a4ca42288dc50a3e4c8a990c4930b92120c3258249047608e419182670a3e4c8499488e7911e214c47353298c3a18548765321849208ec191932108724c9e2ac872ca64b0b7c7b153238c3a18546e085fb09ea0f22990c853111e187430a8dc11b8a4c7e2fd8569263b13d426d527787e210ac93b8483111e214c988531b89060fc2989c4fb09b14c4621c930d8ab21372985c879260f206c19652778c3a18541f883ef1b8a370487684a1094a49dc2b484f509ad0afe15f86c0a60b09347814b6d8c06122c5b653038fe60f7a97fc64b0f7d10162029266a5fb0c8c5674cbb849233a421a84830c9635ac3ec81d3040a07fc13382390fde227465d8662a5f7058c0e181830bf54be63ce87f69b1f223c6c7888aa5ef0eec02f92f38f2e))) (q (ReplayFast.packedGroup 6 0x10dc33185390b0e3ea405f82970b62231c3404d1d9dbe11641e291871bfe347492b87f710aa3f5291cc4590c960c8c395872f2472199292bc61b047208f491cc23f1e6e438491c913ea49f037403c5239864611643258b6f2472213c21a8437090615641f883ed0e56136c28f85a30ea633a4287839f06c607840828225246948e613f91d1064611643258b6f0856227482b872d0e4e07842b4872f044a1d4c32f83630cee19b424980dd08ee01f268ecedf08b2192c91c8d1d18c148e630d913f1bfe493c11e4f41898a4a0a76fd187226537fe7a08dff04de185444788530c061f7c7c18edea35f08fc91c4edf878a07248c38615111e214c8ce889324c63b7c74f91a51e613b7e95092a51dbd37fe1338615230e192c8c28dff21b53d067a091ae9f4b0d441984f41a30e09bc1e2861d111e4674429889324c6180c3ef81c91e823e0e22c8f829e833d048d28fa4a35f46bc325918704ce46148768dff9bfe4a528d7c26724ae347611f861b227e0f140e4864b0c1634740ee91ae9a3b07843258d1d09261b1c87091d10406088c941901d05d934763388d1d07d9495e30d913f230e099c32592570476318422c913298c31fbc44e87f710aa318292bc267249f0f1466683230c9619d4337872d0e4e124c2b4928307421d4a8d7c1ff21c1469e2c0872ca30f0f1485dc1c90c961844305505986b20a641d950578e5a1c9c2ce8ce8a03b192c13e866ea0371ba431d5019840a469a80bc6e90d492fd6447888d233a464411c823f17ea07926b3c6111ace0aa41e58fd189964a0a7b6c41504653da62f785f90386071c23b80769ecf117c22c8f309ecb154409b4f5f911e180c42987f307f91f9646187e49ebb3e541fd8e609eaf19dc31c4f0f891610d2785c55925f9397626283ec9b4f495c3ae4d6d880e305a6b3c6110d0e0aa415281e49a9319c415580b09a3b0aa43434cf182d6018265dc4e7234532d611f81e4984b093402f48db849a467a3edd2f110ad1ad616f92cc87b311646b643c58fb60f640e586c7078a003c009800b0d6a180c3f987df11b632d49868f79184a396a65ad0192176116465d8d4891b7192c30187f3111e214c3df88db09fa397426e85811a3a3f449868f5691b7136c6788cb4878b0f141ec87db11b61ad432586030fbe1fcc6b384df1b4e4c348d18f791de309fc8c24da7a34642ea6b3c64b0c061fcc447885309b6156421b918508b209fc85d930d1ef132ee2c080e520b1310682c80e52031236e1e283d90396192c3ed87bf0d6a223c301888d233a214c44987f31112498c62084fd1976236c68e80e1254a3bc246dc1cb04fe46947878f0b0dd2236a68ec7f301c641649868f6899773f44772930d234a3d5a620c3d90c961f6c1e286b50c06136c26c85590b0214448c2827f0fe6461c072901923ee3d7a35ac61b0c2a430a1e2c3d90396192c30583c50c26359c4478853233a1f6c62086b519761cac191823d04ce4612620c88f10a6136c2ac8581086e116482b80e5202d0f161ec81cb0c96182c6b3888f233a214c44992630fb6369c1e383c5197634746204da79d82192c26d8559086e10e4228848301323d6468ed32d1a39359e30a83d90396192c30587db1ace42f43098da709fe3d726d3c4591b4e36a426d8f590ab2124c21b83ed109e0fcc8d98c169acf18546d38da91d823d941e383c51acd3d9630a8da71b523d6626d84d90a3e4c82760c49325ad363e1248d8e9d3f3db4749c0e51ec9397632584d50a8a14b42ef8e578e5a394e3928db786ae1d4a674c35d0ea532ee2ac84d5263610e2654c3130dfd31ee937807698db382c21c47db8c960f6412481cb0e0a1b1c3ed800f0026002c6548c7b111e180c445919d10a6224c3f991df249e11446368cbb23363b049868e6299773e94986916698db1fcc12487bf196a13f4636919b1cae4c3473a929f1d9531b63f98e9f261a31b48254cb589b613641e485751ca532a630d8615227d31b60708ffe8fb70f641248d8f19520f6430d86150fb6459c22c8cba8fb7185430d8ca90c960f6412481cb0f7e45dc6748cb50c2a186c32582491b6e397426f84d509fa3ffc94f82b10fb21f6c8ce8897047631b43544e5d8792114421b8e0b8ab2136a6dbc61b0c2a192c12484d909be13f47ff929f05621f643ed919d112e08ec35483230e5e1c9a678c45124b132d632581cb0c161b1c1e284db0aea394c26c4ca9849236dc1ec81cb0c96182c30a8ca90c2633c41f98cb5226533c61248ce907da0fbc24184930942147c67884391c1a382c2ac85fb1a6b13dc26d4cb5849249fa654c1cb0c96182c1248ce9196a0fb424184350872114422f8559195132d63258f67082610441e183c50132136c2ac932118fa4cb422f8d34995331049968d349883192c6b3876b0e4930961fd8c1687fb122c1fe48db83fe08146124635879a0f3c26d84d90a8e3972179c9df05df0bcc1cb82ee87fb32a41ee43d99eb21874447885307b2116421b85590c3a180c3ef8d4887b30ff48558f590c6a0ff41ec864b0006187444688892322180c3f9888f10a61efc620930d11b60b7c7af80092036407473c86e907fe083c31d48db8c96464464c91af04ce144446d84dc988318748618c4105be4062620c1f103e6083c1378e8f00123dea1eccf5907fa499430e888f233a214c44992631e06) (q (ReplayFast.packedGroup 6 0x33743138b4d0c7e17b42f2839d10de22b4446888b19a6222444e85830cbe1984228823f187631c400683ef07da1354252866b0d7606dc99d884102a62c4c0408a8098e308fc22883f3075e0eac11982350026487c1f68cfb0cd608dc4204c3b8ed61db43b78cdd0c4e0fcc52383af075630ec581921f046930ee3b7876b147e31c461d8cbf80124a8261dc76b0eda1dbc66e80270bee0ebc1ce931701b60a0c54081f500ae30ec3678d3e98e346ac9529315262d2d363b5876f147e18fc38283f30eda17dc2f985ed0bca46c436e860b191e31ac43788ad1116334c44e84d50cbe0f3465f83b71c2e2c0c703845f23ee4bc48d58d5290bb0a443b7876b10ba2d3466988ad18d61c146474b4d8ed61db43b7829110ba33740138b4d1c761ba43668e391996135435d4b4d87e61db48d88e1f0dba0fe426a83cd1c1d21767148291004e100c3118ddc8807185c30a84031c3d188e383870b0c8a1dbc988889509061de442e4291969a0a443118df898a7180c42a88950ef231ba311c62d0c461964398865718e2338c3858cd70e0a0e941ce83330eda17dc2f68c5319d71ecc23b4ce38bee17b415a84770f66335e5fc8dde98e31c143b683a5073a21bc383833318e1330e3468403a36238ea148cb4d0c5a188c1f9876d0ed617dc2f6935119860a4432d8cab08ee0f3426f85f70bda1dac3b68cab08ee0ed432287b308064d1c44a888b111e220c3bc88530d46377c637c6450ede10d463e8483115a2176908867288071c143b6876b074a0e7463786dc85231db43b5862d14862d34322862307e6335c1488e3b2362387c30586dd07f20ffc2888e0f1a0e0f2c8d5845124263562148c3f30c5a2d349a88cd700a2188c66182910eda1dac6718645097617dc2f6868d0eaa224433f88971162100c6558477079a1ecc26f86a31c71100e42e8ceb0ec2118c3518e390f66383c20184571109335e3b6876b0bee17b423e8d3b257232aa661c76d0ed62f5c6618cd6a5730f2c22d8e0e99af1db43b583af074a09746ee81d917f21a2c95c4cc38eda1dac32285f70bda330c655866508ee224c1da83cd111e1c349a38cd709aa1b72661c45108b20f2c3b5876d17ae0ebc1d28cc304ba37545fc81d90d161afc7084bf98c8a2254447877910a62fe4221c76f0472110c21c5355890619ca661c64509be330c708868b0d464aae441888a99871dac3b68bd7075e0e9435e8c3d83b209725a6c62d0e0a0fcc3b6876b0bee17b41d2839d169a385c7048477080e340c00683ef187a32ac1db8cc318df135466b88ad066631ba61ece290eda1dac32c87310cae2f147158a17056a1c2495584d5187a1afa5a6ce2926aa4d5c714863f0c5a188c1f98891112e0f3426f86a316994d5e3458b4ca6ab1cc45a652058c921dac9024dfd8d1637f29a9c20d03dd481639287270ab20c8c9024cfb9baa101c67d535187e61db43b58a470c6218b45bd534f9bb620146f14b75844a07925b9c2b103a92d3e123929e87734acc1dc47db8c921f6c21a4b4d8f6638aa402cb4d100a22b45ba4b4d8ede1db43b58b4d115a1c246358c6f0c5e2d3a5a6c76b16fe318c3178b730e162d32631c76d0ed6335c3858c62a68f1a2c9a3534da54a160a9a5c6151bc118963b7876d0c52189464553498c2a223a622c76b188a32243858c86a68f1a345414e238c2a185c71153458ede0ebc1ce8283093e19b29a1c1cb0c154d060ca808ea67f1dbc24c866c8feb23543fa4bd18d122f4299ec00d07dd350e6a1823aa67717dc1d780db01ba011459a4c95992a2a7c3d0533999461f0a7b6d2b307792e2e5c587f697f322b411d4be78eda2fe401383af075618bc3168b371eda2f9a99bc0130455406e30a901aa66b23949155333a412074a997c88d111218ea996c0490365480e9018434a657072c00791a49c4f223c1958e26a64f1a2c3f15323994623b298fc55906461ca298dc22525994c4638387092395389e8ce823c9c2f389c70b83f91c114c368ce8693111d4bf6383888e8e1b1c34389802aa5e30ebc1d583a5073a34dc69883f91a554b461fc928aa59b002c0ff4bd5848e2f52961d1f503a5464e8c981eea57f0fe45f1527fa5be0f725f1cbe307b949de30b87c899f349dc682820d19f149de10582191b8949be0c5818f06b6042a932c5510a961362931c355031d49662cc8582a4af0d7c13052398026080a8c3c037063604ea80cc54d0a8a0faa6aac893111d354e6a98d550bf50bae18882ea9fab0a7406f4fa98646211a6bdc38305d935e66bd8d7907653b7e3cb88569c374b2493e4e1984de2fd26ffc437029201826fac5110c6f137c26c42dd9bfe461c16e83c50c9618544478853111a22244458883233a08e411e83230c6e2dbc6fa91368c6f08fc30a86e90e5a156463e865b0cba18dc80c90169beb116499384369ad71a8c68ec51118c3137c26b48c78b02137216ec8c70c3a37fc8c3864b111e22348ce88531126464411c823d0486092c191913308b24a5421b85590e561cbc32f84b103e60b7416c8df52449231e6ff9187078a3b7c22c88c7111e4a548ce8853112608f421b92630ab2120c325845906461cac397865f0cee19c491c848b21c209fc7cd48c79dbe11643258dff0c363474126823924fe35ac68987f70fde3184418931f1c32386c3ca8855113a0efc13f8c25086a) (ReplayFast.packedGroup 6 0x36f436f81fb03ea0ccc9a688048c4b37640398df31bf219040a9876d0ed617dc2f98483086a213c429889d0b2638943458731111e197c33286190c4208fc1248dbd1922368c5ba84268b271dbc325866f04ce2b9a1fec073071a37e46f981530ede17dc2f6847d0b26120c3648dd91a620ff422f824d0c9618943ed46c98c82185c90186798ede117c69186c90cf23502364c45f1a46190436445938c821dbc339866d04ce192c1fe86170b26117c3f58d230d931a2c4468bf91112487c3b0459387fa185c32085f70be619ec21385931a463504313c68b111e47548ce88ad0479164e30b83af074a0984320876d0b261cc46f1824d178a4c3411c45938c2e0ebc1d282610ede1db43b583ab073a32ac5e38ca70c5e09343b08de316ea1a2c3f18db487fb0ebc1d282610ed637646988e25049a117c3988bc680e737cc6fc864100e6054c71086170b2617dc2f98627084e37cc0398e210c2e0e346fc864108a2117c69e8ddf1c421dac364888f111a4674429883b07fa356c02180cf00f208fc66b823b08864c7c72046c98bee17941d783a50d9212a400480430e53033c03c825d03924692364c76f0cda192c6fe8e408c4f01cc7108617071a37cc6fc864102a6307c2c9cddf0b26377c71086270906480a313c76f0ce619b4133864b1c8221bc38687fa8b271dbc4479195233a214c2418c6f0cda192c720438d9be637e403981530eda17dc2f985ed08ee107c2c98511071a384422c82b518ea1b349538e3e871b17dc2f684770be6107c3b6867b08b21b247038dd50c2e0e3434486dd1c590e36320876b111e189c8ce855904760c8c45687290719164e0a98df90bee17b423b85f3083e01cc6f985930cf611646f446c98ede1dac3ab467b8ede1db43b583af074a31cc63b8c750d921a743178bb70cf630122c9c5f30bee107c320876f0eda0ebc1d28e211c22185c22c8c7318ea27fc3648caf0c5e2edc6ad8b5304c2010c2c9468389fa1362039cdf91be6054c3b7876d0ed617dc2f985ed075e0e9403986830f6611dc6ea841f08b231cc63a8bb70c5e09745a981d90d791a0e2fb85f30d0601cc6f981530f6617dc2f684771baa1164364407382a61dbc3b585f70be617b403987b308ee107c36487578cb6197464646c98ede1dac639865918ed19e632592050c4b099c33740739be6054c3b6876b0bee17cc2f686bd00e6474c3d98aa308ee107c30586790c2e1894703845911b22d4c0ec8bb68cf31904447919d0472099c320876f0c962fe4339838d23c901ce2fb85f30d06054c3b7876d0ed601cc33c8c910eae323233cc76d02a637cc36487570cae19e463a46c98ede17dc2f687b308ee381c22c8c7280e7054c3b6876b0d7a2ba436486911be61dbc0398757191a1c1c3b78a050c1619e4639864b15c91d5e0a9876d0ed61af41d783a50c5e1d5c5dd8c3d16b11d5e3b6876b0d7a0ebc1d286570cf22edc33dcc3d16a519e62fb85ed19d501ce2ff86410ede1db43b583af074a322c5dc8c910cf219ec13087070cae014463a807300e22b5c53c8597069e1cf446b88df11ca1dfc3ab80c90b7232ba364c76f0eda1dac2fb85ed0d92322c64886570f6611dc63a4ae9875e0e9456f8c3d1779054e0a9864b23f92b9e9028dd895cb38f422883cb07192a8600983ee948f192c9a18a4685230a445764a478ede192c523866c82a7054c7024a8186f61d72523c76f075e0e74252864b050619ba42ec3af07560e941ce8e3d1b6209246f147619b5a1d846d0824d1a3d1d8612482511a451cd60058225007d1cce0c8816085230ebc1d582908c4f2254301877910aa110a1c6ce2f08b23852148c3ed02b30034962415387e61db43b587050522009c42e863f02a61c2c38487070e661cd43988159071a189c3b08a4723aa1aec7154a478ede17dc2f68477111646cc64e80270eda137c26a86dd19361b341df8e128ec31ecc8ea8e2a871b009c3b7876d0bee17b42f28cd118d232942c1815d02be11f423b813d15d22c4402883cd06f617040bc84fd09aa1ef49568cc925ea2a8408a81a282b3054c14880270e161c143b7876d02b2323c634415982a60a4401387090e0a17b42f283a5073a056409e8583066a2dfa0acc3f3052211440a9885d0796189c398863f004e1db43b581590b7a1d8422c838d25d238aa3b0c027262238221c6c85d07e60a4422881530cba0f2c01388490c4e1c1c31f840708b2118470b8d331a062e24022800d25ba36920acc85d07e611440a983cb1092291c29f84b50e661d844128159244e0e32523cce508b2339a424c8491b210e361f9829110ba009c0a987090e661cd41c687310eda1dac523840708b2385c7158d030d76003426a83ee948f009c3b7876d0ed63824708845f0d7605e426a86dd15ca1b34716438d88a21dbc57383cb02f2118422f8e0882b321740a987330a7e1d8425a88850e620a441c6815310ba114414880270e120fcc3b785f30bca0eac1ce8a4702b2057451b83cb1c5a1b3c3668c35198e0bc4920852c948f114442e81530e620a4401387090e160fcc3b7876d0ed62dfc1e58e2d0d9a317c26a86bb18ba0edc708438d919a23bc01386c70dda0e34915484183760d2c02c93008cd7068c12985dc82a71dac3b782910e0a0e941ce8153066631aa0a9c76b0ede0a4451f860b0e0a21741f98a470eda))))) (q (q (q (ReplayFast.packedGroup 6 0xc00080a3002201cc3f687fa8a1b38ec1268d3e82b305640518001000614343f6d31903c907ee30f81ee82b3028c28681e5075e0eac0ac81fa8d270034119450d8a1a1a4c0fd8d4b00264a8c00688591b3a33d41378da9041e2c62349c0a3002201cc6d4450d9be61924051876d0ed617dc2f983af07560e941ce87ed001e00440048073246608ac2138cf91af237146828e1d163e2ca45938a8b0246187c5818d650d2630cc2868e328fdb17dc2f985e5075e0eac1ce81fb00264a8c0068859246606dc06e8cf915162bbc52d8b190102043c6a241fb9be61924051876d075e0eac1d2839d00e64c5c133828303f608e46bc86df0fe2355c70e8e351076122c30d8b448fd7028c52343b18d1a180a051c3b1014637ca3e9c619111d02a69528d948147028c8f38607254a18143b7866f0cda0ec42fb85e5254602a425446798ed60ad4650870b1095100e32d87ec814718148fe80a284cb18848ca41dd8ede1dac3e940a3814607743f58b0b0c1a099471c845f1a79099634582651c6237743b0840317f110c630c87e284cb2c2c1d283af04ca18143b7866d09061db43b5873108be34dc3b08bd317ae188433c41dd814618143b7866f04ce19b424181dd1c6236a469b82510fb6376a0eec0a3076217dc2f6847d0862077456b4431874a0ebc132876b0ec22f1a0eec645076217dc2f6847d056a18143b7866f04ce19b42418709161e10c442791df074a0ebc13283b10bee17b423e876f0eda36843b08bc3178a18bc0e940a3876217dc2f6847d0c0a1dbc33782670cda120c308860f16160ad405181dd1c7238cc720864110de2c3c6ef41dd8c222c2c302876f0cda120c5738e311c6e07743208731047e2fa421a4ae781460ec42fb85ed08fa184458582b50c0a1dbc33782670cda120c4378ad7183a1cc45878ddc95af18143b7866f04ce19b42418e3d1bc6350433dc24d0fb507763088b0b076217dc2f6847d0ed6077471840a38c222c2c30783b10bee17b423e876b03b6028c7188e3303bb34dc71b8731178e09346ed40a383ba076c3088b0b076217dc2f6847d0c0a1dbc337876d0be62c44051822503ea10a436f8ae7183a1a2c33d8ad696170ebc1d583a5073a2c2c22f8b131a5519ee302876f0cda120c33d8e3b0c2a4652573c7eb1c7a2b5c33dc67b0c5a2b9a589c4591615028e302876f0cde19b458980a901464b72589c3af0c0a1dbc337839d05052c46102860f0c2218143b7866f04ce19b42418e391c22190422c843510a2213c8c891b31ada34241128dc70c3207ba585ce0f08b634ea576c24908b24a2a574c8550fb91ea63d4840c8d271a4c34e888b23be0752573c76d0ed632ac32c8bc495cb116c8ca4ad78ede1db43b58ca7194a1a746064aa3a4d2209a53cc013040121be3b7876d0ed6329c5b0862f19552176022817d00f521661d783ab001a4cda3fdcb151c611f2671d82491b5d1eae30b83dc8e530fe493b45939126198a015c0270cae00aa222c20b01290ec63d587c9253a1ca42228605076210f45ad85f70be60ebc1d2807f0ff64d1424c885904ba184420f885d00162c0c2c9485d8c0e001a42cc6070bee0ebc03c8a7d01b91fee302876f0cdd1f2630283b1087a2d6c1d2839d0f560cd43c083af074a09842fb807f01b617b40c787fb01ca365468c87c91b0d1fee1d783a504c235f46b78d170f93093441647ab8c0a0ec421e885c8e5318141d8843d253a120c5ad876d0be617941d2839d089a012c26e833509324c5c2968267268a1b7c3c081f5269e21bc3fd443d809a21621d8d29d0e52127c2fb929d0876137421e86070c0a1dbc3b683b10be617941ce81b70f56058c94983e90a5a49cc36f81fb26891ca694e843b090618145ad876f0ed617dc2f283a5073a06cc39483350f02217403f927304ce21bc6f18d871ade06543e4486f90de38f46c18d9b0c86065446cc23d25f2023a437cd770c8e08f43f891fb011e06546c6485da53a1fee3fd929d093e03946a347fb893e35123e4cb0716121c2458547298c0a4cfa364c85d065636541248d848c4f011c237844a8c4b196c32c8c548b271e041d2839d06661dbc3b58c471892310c1fec6571bf10e3600d930e80e7054c3b785f70be637cc6fc8641071a01cc1fe85930c2e1b24339866d04ce192c31384510796189421387291bc6357c24583dd107220f4440919d0472487c42e47298ede19cc1d7839d05061904345872909161f22394cd4d17f208fc1248b751a95189e3b7866d0c9619cc13386170c821ca43ab8d4d0c4e357a3abc48b24051ca63b7866d0c9619cc13386170c821db413f87290c4e372c3ab86891c864a9c36f851105aa46ac5b880948eaf0ebc1d583a5073a2fd45f787e28e530ebc1d583a5073a378c6da868b0e62223c3f18893040a463c65a86648d93164c30b83fd071a37cc6fc864102a617dc2f284830952189422892028c4b010c2fb85f3075e0e941e5842700121ca22c9c38d07fa01cc6fc8df30bee17cc2f283af074a376431284510796109c36484830952010c2c980cf1c4a01e4345823f04ba2fe430c8dbd04fe4c6a364cdd90c821dbc33686c90c963894345888d17f22224124921f1b4518966ec83fd00e637cc6fc86410ede1894336864b1c4a1a2c62986c98ede19b43258e250c1219cc3b685ed0bca0e941ce86191c46) (q (ReplayFast.packedGroup 6 0x9c03991b11bc202640138073236200ac9a580a302a637cc322876d0ed61a346ef87b30d76375426f8459077102a610781ee8133009c03991b100564d2c05181531be6191434587311bc21ba444688911112225c31d9017040a0ab40f3876d0ed60ebc1d2825d1b42073c5eb402b9bb6009e6fb80990c2a37cc013855f00e61dac2fb85ed075e0e948d88d9903e600ac23e82610a1a0ad43848bc6805737cc013855f1bee026430a8073236236642ac802b02b24a9204ccdf71be6009c2ac802b0e1a22b42af80a302a61914382815903ba223c446919d10a6222411d82650132201410286390152196c6374265804e17dc2f6847d00e6028c3c18265075e037c1d282610ec207a41e782910ef6040c0c84291874a17dc2f6847d115a1c141ce870906661dbc3b58a7718d6015c3128d3a84cb0e9445685590e0a0e74199884a83bb009c3868df30c8a07745858c5283bb17dc2f684771bee009c2ac802b115a37cc2af870502b2026442592a51092365204cc159074a0e741f3402b8e0a0ebc1d583a5073a07240e58333045a2012013cdf71be61914382807302b217b42f280270b0646c401581dd03e61a3444788530872120c1328b0b254a182404c4265804e1c1403981591be619146fb85ed0bca160c8d8802b03ba07cc346888f10a610e424183f109aa114405183ce83e707742288df30c8a01cc0ac80a31c76117c22c8e2d1a7e4d1c3c192a51116342c0e491df233636ba0eec1591be6186430a8dc91c76072c22f92a51a7d00ae03991b10146054c6f9864502b210dc42791b3113a232c8ea86190c2a372471d81cb07762a0c39892a5196e34fa013cdf71be619143b7876d0ed617dc2f6802708ee00ac21b82b5193e327465088530c424bf2015c0271bee01cc8d8802b0c2a4b62015cdf702b21c146f980271616028c0a98c8f100a31142f985f7085200d45bf8073236217b423b81dd03924a9401581f308b2196c9a38bf883e701cc6f98cc303e60bc2015c02b18ce07ce1958d9483bb2c2c38280a30bda0ebc1d2825d252201f40c691d31bfa2fe436482f118cd009e6fb80731be60ed401391b1268e077413283231bf2191422f81f30c2a34fa132c3af0bee01cc051802708a21e0c0ee80df074a09843b585ed16fe0f3c27e81910ef6100c6fc41dd80e6028c01384510f0637dc38281590ed60ebc1d58c8f100a2dfc93c92a50f020ff463240278e0a05641d783a5073a37e401381dd0cf2284c1f38260804f37dc01382650e0a17dc2f683a5073a11f41e0829106662012132c0a302a637cc322807302b21dbc3b583ed190e2c0464184830e0e0992148c0271bee37cc322870500e6056405183af07560e941ce83cd082a49e41f291d505220f9e952833487cb028c3b6876b07c9009e0518df702a637cc322876d0ed6009c66c82b5191218841e091d507cb1aec6fe42f185e219144478623243a1c7a0f9c1f3111d0bc638283a5073a0ccc148cb7f0c42318a0f9d21d233a08ec32e871e83330cac11e4073814601cc6fb4159814605640f9819902b20ebc1d583a5073a004c6da41f78a2e0b7c04a419982b2028c0cc81f380e6376a0ccc1eb02b237cc2fb85f30bca0ebc1d5839d001a004491981b701ba08cc0f983f307ca0f9c95382f103ee06646a28cef1aba083c16f8af116820454547419987560e740f592a705e2066458b8291041e2d1c685429195ea2d9c0418a5c833318641d5839d03d60bc42f9923303320a446be8cf31b02190410786d30da24cba148c2df023e045c685820f151106663b7876d0332309c59f862f185106660cc876d14da1b346f041f787560e740f592a705e217940db876d075e0e946ab8d791c6a2ccc16f819914d61b3453641f383d607cc95383e9075e00443b7839d050619ca0f9c3af075607ac00682330bee004406e815901460e7417881f307d2376c0a9829115be2cf46f085e5073a06dc3b682df0d9e2c346a241f3875e0eac0f5800d046600442f2839d036e05646ed83ab073a07ac17880a302a61fe457f8b3d1b02342c08f820f15e505663b783af07560e740fb84432546003400881590ce60fa492e8233254e0bc40f9826f1aae2bfc6ae41f39b8a2bfc6e441598886003495181f70ede0ebc1d581591b8a08cc52d8b2c82b337cc0ac823f0c9208e43f891910886003495181f7075e17dc2f983ab046637dc5238b2d0c32144421481ef03e64a9c5f3820f0daa342a221c1f702b237cc05180730886099c70e823f0c9208e43f891910eda0ebc1d583a5073a37146bc8c9905aa0b7c36f8e3488871a4c051807303ee1dbc3e4866f0ce6192c0538443107a38743b683af07560e941ce8dc51af2187c5a283e123d238d2221c159047e37cc324919d10a608ec22183230ab24aa43c047c98ede4d52349c86f03ef056411f8df3014617dc2f980130016003c0398e1d084e355c718848b262e099c3ed845108b20f2c706415981461fb4349801302b207dc0f2415981461a4c00980730ff605620fbc1f7262d1a4e3f6815901461dbc1d783ab073a0a0c42c85110d2632b43fd8073254e0bc43e48aff14b70f9433948598d261fb40ac80a310b201cc3fd4859875e0e74141876f001a21643fd867307d249743fc4a47965a0f9c5974693875e028c1d581e50d261fb4437c3af073a0a0c98b47ed82b2) (ReplayFast.packedGroup 6 0xfaa679c29f050533be449883099d7192470c402b8d1200aa641c1bd190501ce3b1807298eb06f463a4735844a1cd2411c1bd104531ae30b8c6a873b06e41ce48418b2a210216ec64105b9339e32092948a1b01142864ca586d2329264ec1bf19392a8e0de8aa298bb12bc62e4b2d844a2cb2589c61116252c46588844a99cb1a2480b46a78d121a9a1e2c641078932de3208cb6916b0d3c45a467f852e19fa661c61b19852dc61878b709853072461441758b2a05d2660c61926a52f4630a8bd08bcb181c2f24cad8c8633020b7c4ad02dd32a63578cac993f0c746544bbb8a86327a118c597177508be11883a7045d338e325866c97f3012c5fc4c27808e309a66ec311026d1e06327878099b309343834cd78c9210d2669c61f07bd15862cb85609057165c4154c5f870a317a359c54f0d6530160258c048d930c7c364476b8a921daa370c4d30dc11b6618f86d899a315548c34ccb8c220f2a3d3c5ab0f4d2bae0e48aea8edf1dbc31d4cc9880e0ef2663c399074e0ba233fc4bf01922a7c33f4cc38a2e0f7a657c53f0c5a1bba656c35d06321d3c2f4870299570a641414ca98a9e1c0a653c28b0d01329619e82f7101d07d614d838303ea0a0a650c3a707420b2264fc3090ddd327619f828f1861326e38b836f0eb532460a08acc991f222c44186a8991b011c226402b8dd200aa40dc81b11c5322e29484dc9913127c9844c878d9e2a9233fc2970cfd320e2a192ea978713ec26d416582262f0a09fc1c10386059409f8d8898ef02640664bd3841a4b42557c63f17a5208e184854310452aae99c8176827f2aac0a8813e955704fc0e081c3155e051c5554aaf829a04fe557813e950317045404b0799462d82557c1450382070c0a58aae95471d9c184854315461bba09fc1c1160e070c09f8ad498eb044c17d92c7034d31ce30f81f098e3167c0c64c6f848e074a635c3f9252d016e0dd81bf00b531a618b810118cf154409d4c658b460d8c07f819098c7055c2cf818e98bf172c0d94c5d8a6616dc2ee4c55807e0372359c3190d661c0a280c5010a0e0eca629c3f111960fb2628c3ef09860fc2329c6530d51312609a854b0aa2135a623d2e107b5311622684c1089d310e2cd847c987b093422f8bc49877101c10c8d970c7222243eb41978c22065a61ac415267930ce26f810c9853097c4ca4b158b361ff42648b14984f11bc2244c1f88260f323d9c4c10c4613743d984da885f17f41dd842f07b9303612881d2980b071c0e08bf98022126c0574bf5a41a074a5f7c3fb04164a2a5f3c0030c152f4e398868b178f35543324bc598fa192491b4bc382ee068c97a87bc977b17041bd81a497770d3c39e4bb986d60e4a020c00b04522ca40204b47862a0c341004263880e1ba41de8b470c7502d61fd81f6816702cc00080b484bf097c1d0826296ff116c97b4b71874e0e7c186826103c12d9e01f80390a8e13441d94b61852e12fc3404b5b88a6115c4134b59861e0a6c0fa8232969b15342a283ee84af095c12c83388baf0d742eb4b478fbe226a5a2c04b0936112a589c3e316260f2c2d087fc96831a1c72e9282967f003c6bf4b3d88b63c8a59cc64d093e112a599c20500412cbe30881e6965b002c39a8b298622080239ac0390d8a1cd2593c59d0ea10eae005921b061a0eaa58fc66d163319d458bc29f25052c562e183b30a8e15143fe4b1387fa17243fe854507652c463088cb9089a0f2c2a685c50b32130c1d948cb8b86232a587c45b07752c3618882e89617003474a4b0388b649d41df4b018b52064257fc1e9062a079257ac79711452bc620383ba95df004c1f64ae781760082547c225151d2b7e007827f04052b5e89f83fb22652ace2d083b28daf0b0436b4a8f83ca0d640f3447f80260fc223dc47f0bd611ea546cf671e692a2e018813a95131b7c3728a838a921c0a53bc78b106d29b61fd83ba94d7048c01147eb8fd618ea52ec5c50b92137252dc57d09b9291e26c925909b9232e2a38402917f0e142e581b6915b0e040db486f8b9a19d242cc7f30ff1212e15083530671212627383bc900b071c0e2800b044a00e23fdc33302c11fe630d83de8fdb185c1fc863907ba1fae3f9889a8f93172c0d847b38a8a1e0e2e483b28f0315f4226477b8702171c0af81b28edf464441d83df0da207c23b6c66d014219ba3b5c6db19511d862a4870082eb01540ba470d816a02c42e5838526591c1e32182388dc30aac06f46d98aae04da36bc18502091b262ab87028d272a3459c80f7156519e62be84da8c6b17ac000800f0c461884312c59f0b4a136a311c59b0b42136a310c07b00ee0a8c06e45fb8bd2061c2fbc4f90be7043408383172465009e01390588bdb009c36b45e5804e18d2286c02725f5119e0138f588887009c9904403804e1b821fec02708cd0f9e0138d2e8767009c2fd4339804e0eca19bc32b1f810b4619b839506710b3e168839f059d0f9622880a38906112a013c02701461dbc326866f0c16072c9a243b98d524b0445e43af80160eae1128200874b26244c2865912dd0e762e0837b251901ce2e0837b1051009e01380731c090bc6472875c856b16040b142918c4a3142039c7eb00e50996304872502be1c9a0f9c0cf00750776070817682b305e40a9c7a101331dfc3e1402b8c2a222445f863b24521b62013c0271bba))) (q (ReplayFast.packedGroup 6 0x14b29aec33d05fe30e29adc0fd0319200e40188f0a6b31364306933ea3db1b748f686e4a6af15143c153538c961c929a8c5990a8a170c1d9533fa67e0f3232cca191852196450a534f88b610da9a6c2d126970ccc1c08162a68f00140be8162a68b185c1ef533f879e232c26d533d938227141e989c895670f341e5854515654cee12889929bc3378460b533982c2171c0b353378396433a996c46f079529f60e58a7ca5b70b1c96d53018c324c02967c17d1bb111161fd844498eb0dcc63a42638c2a098a39ac00b0e694afe30b92be873b1d8c1ce4cb98c3a4b3a402c00b10091e063278780965b0e9c5964b15962a32e245ac76511692f0630c8bc08efb191c3be51818c8646026bfc1cb1afd0666323819883e700240f94d378c9a34da990c00900794c7e0be8160a6330c5c165531789be232298ac6431b4915ee2bd844ea1e3190c878531185522d02986c35306612b9e203821915cd4c061069332a5fb12641f84ed58c863b525a2c5c90dc9126e025849b00222d120e8c1cb03a14bee2a286e2a5f3079c0f4822304ad1c763b187650e394bde326860a8e3f18fc38f52f18c8e18fc88952eb807e00ec153822ca24f460460e9126a303191c3249180a497116c1238bc4a3270a8c6ea4cf98656483a602c641106e215c9254b4587da2d141f8462b8c560eea547c89d0cc120164028a8e96eb48ac0d3825311e12d16602849b19f22d125a3c2c715d6079c11f820523252a3e547931b044a2dd410081e705320e0c5a38338a5d31a348ac52e5a20a1a3488352d99f461a2c7cf4027968e009a95cd2b920814b46252827f0ce54b1e36186bb06321d82962c461077d314e3268c52a583193c30552bda16e1a3485c52b98d1a410a956d0e90d1a439a954d07d254f1a3483f51bb8c8246ea66fc64319bd4a8e1a882cca53b0b7c7f952978d120b7264ec2f919394a5616681e095371bbc54d840ca5274854331528d8c9249fe93f8d0ca50f092411c527f88b2239a436c7c710d949de2518495076549d647387dca4e70e6412e525d89420fc266fc24919bd4946128816d88c205b48c783bea483164c1df523786c21c9a914c64321f948461338483011d48161c18282a3fb491410f51ed86261c0a8f4c38103652fc62458bf1119d479e6718b190d0a1a1a8f2c5e1036d370e33b8ce29b7f1ffc13a421d9b7e08746e192af0bb9477630b8e38a3a71e543ee51b1849a08ea8d5c24d1c79463e979806094cf120c533518788c2094403050599e0618447985017841a31ba7d7d0b30c2244d27c4d1330c2242c25fac20d17ea33027c1c26719b13d66158915a9cbb094494f4e399c72222a469c8d30e3d390e15292829c83091c66d8c6e9c7f11844104e3d8c8608ea71dc23303c138e68d988208773139c15883b89a33139c158868b1a3138de37986dc9c5b0fec7164e35a0de18fc8364d0d84923432051c45101460f72719c203061e07fa718c2e5040538be3028b1e9c5b49fc5364e2b87f23a4211ac1ff04060c3c11a4e29a162083c8474e25841a2dca68fc2191a3d388e1fd83dc9c43101c10c928a9c3f140c70ec41d0791385e1fd88489c2b47d45b94e138c2e4942708c54b0269383630f8617212936c67068db116e5164e2c988309c1f0a7419c4b198c0a2c646714e0d87fe08645354e09840a2cfa703c387036538162e292589bfb037403e4df987e6120c5774df787e614445504de99bd237ce30e86191f5d37a67c386151f1119fe33f86389bc705f40834de18c824aca6efc607166937766cc82ca9bb70a9415580789bb301d48ee807a9bab0d6412e4dcb85960d6c0834dc9862e371e2a592329b7b070c0e380749b330d6c1ac8d991b79371626d8db509b936f61d0835b06b2037403a4db58a8a143a6d8c7890fb936be1a882ca9b5b09e40fe4073837201ca38fc7310e3d36a60c381069b4b075c6d1c66511261f626d0c0d700f110d61ea84349b3b17c4296462188ee18826cdc15d1b29366603d84cd00e9340e1be8338992311ac6814afd87f61fe257dc20323da07fa563c39507420e7c176823504012aa65638afb1552052457e4afb829e3242563cac71806050c57d4d9586aa06326c8c51f169a13626c6c64107f64a1a622c55f23a91e0e2278c450f05361e2ef85e10a1d36162f585f10a1d360e1c386749b03171c0d84d7f80164a9268cc63f1a3135f603b835f00f118d600586349af30e1c0db4d77a57a48aa6b7c4f9030e04326b2c1c5038604126afc5a10b36135a6aec29d01b9351e6a38f9e9ab7136426e85990a1d356641b83be9aaf3d8c0728f6a9aab468c3ba88309aa7131c3384d4d80f60a8c03b4d4b8b3a1d2a6a3c2b11eb5314e24c844f18a6112a6a2c3fb077935062cc85a108991f9610687e49a7f192421c47e58c3a0b7c0f887e517a134f628f84d89a770fe46694d37808e1244235844a9a670fec97247818afa1e043d9844e9a63153c26c4d2f8b320eca695c6e70db9348e29484d89a3f075434f863a90672df41de46558fbe2154329c6411f05194611f885c877334641dc83bf106e20cc8fa88970ca6075a1dcc6550ca20ee268cc891112a2de444b91f50d5219740eb4d178c8243aa685c5110dc9342630b83f91ed9341e7cc84591f39341637386e29a0711c41d94cfb853a01d267cc8cb089d33d691992350a96) (q (ReplayFast.packedGroup 6 0x61c82447a183920d647dc86070d760c6416480e90d2205ac3d08a390b36412488e47a182d6449c1ac85df000a072441587c30f8a097c6ea877f11c241241cc82a305320a94118859b121e26dc51b87050f420ccc03f808102ce06d44b3512780a244760e4825ea18f412412f50bf8b6212b49be5049800a072403b919300f5407e0e48e6b1a6a0b3a7dcc1c909ee13e41674ca1839232841238fa5a236116c8854ca1a17e116c8634c3b839232823d8c94f0cba2512314c3811f4910660018607039607242f485e1169a266420c85490a8e152c29189a107da264c48d82ef094a263c88e8a5700760a9c1168397062a06dc3d8898d0d82255434f80f902263ee220cc60700062d3460f81cb0392266c1f78553083215544d0822f123625bc93b86e3131e449c36881170c5e18a48248e851876407a93bc00307de154c8ffc1cb23e31b7417751278aaa246c2a989a113361b8c4c786d1022e414288ec1cb039208bc4b78633003e3ada5dcc28b17713da614b80ca859b0e841d382cc9c830c5c0994e0f89fa01aa702c83723ea20c48ce80011c81380e23f8c511bf717141d9406380c600e26f8c0052459379e12381d69b9f058c1aa83329ae7185c9c94229844e08a419c4d618f7e1d4a697c5ab06c60632693ce8b1a073aec1588e70992317241e584c11565322626c8e0509b9314e8c08c1d224e190488e4bad8c3233aa46cc26f11b10a461488bac80d701ac26c4c098c2e47da5b3c61f23fe07ea59cc4c3099e338a58ac9ff0c1501ae035933e804f01ac0134b1380d6383a559c06b1565140e0358502962301ac9c24b0380d64d5a3c1c06b0f052be60359358955b01ac9a84aa780d6340a54ec06b25f12a5e03592768f0301ac3c04a8780d6324252cc06b18a51406035850084af01ac12b4a5780d62d9a465c06b1195292e0358b14949301ac58947b380d61eca425c06b10951fee0358b108bdb01ac2f645e580d61792233c06b08cd110e0358442880701ac20143fd80d60ff21d9c06b07650ce603583388e3f01ac1f885c518a213646c88d2e8c9f18fc398868b1122225c69586a28bf31044234844b00020fb22fac04b1911077e30a8b78838f180458141c583ae04fe8e9919e80d704fc0358f691ac1070e29488c6838318fc301410f8d161c7a035c06b1812193a035c5f91bce01ac3fd810f038e070c0ef807d1a4d043e6b981df038217d408781c48beb116c6f841c1838217d20e2c1c3038a2a1c0e381c5152e014c52441c1838e07040e18a4b155a014c52c4a4b838e07040e1805900ae292a354c04b167117d60e381c103862be4553805514ad0ea638586a88747116c63e439ba3e2495209fc0e11ae501ae1d1839b0666379c7018dcf0c8e0ea4327813f0ab2070c0e28c0900d637c4693810708b617be26f91b88753379c9d08dfb074617d41d485ef059a143c6b084e7153a193c604806b1be2116c69353a19ae6070c0e280e11ac213fc083539f90ae335a604c1c103864e7a54ec1c3038a302456d80f515394e7e2bf804d02c54e6e1f987fc89db13b40d053998fba4b52561c64115854d26941866e97a3477c5b948c3841607523f4cc990c3e1fa241fc83f11862f426dec249178d01ae02281c7038636f403580768ff70e8c1cd857d027e0cc43fd83a3073601341984f698386071427e8106999f18546674d898d124d226b2c68923ad19ee22f826f0cf5179e22f824d155d0eb63248238866b058c19841dfa7360eb419a81c90c96182c0ef8d6527310cd62f383a30bde0e6c19a43ad87460eb43fd804504c11fee0e081c307460e6c15a87fa866b0cd42c1813e97172e2c11c4bf584de2fd22fcc5f90bde11da5f1c3fb0c3e2f8a327cd7301ca3622286c26f03f501ae03581c103860e8c1cd864f1ed204fc286939d856a0cc2286c13f0bea179c0e083a30bf20e6c2864f69876a3da42bf93999ac2038c6c4464f80d64e6c1da8f690c9e07246b281df0c15193e2fa85e703820e8c2fc839b087e193c9cc539b87460eb412e5399827e143628683348a07140c28483b2826304c40855397863a0a84119529980124a629cac31b00cd4e4e1fc92e2a723116c8dc538fa4ca04da9c6c5c309b51d8638087611a614e2e3a68b271a6a1d42080c55102014e2615380de83b307640ed86c2a70f0cac82a53858a8a168c1d95383808a011c2c1525b8b7a1d8c14b925aa7030c5c07e8136a6ff03fc03347a98a7e007431987a901954df62168589104a4dee43a8564a6ef171c26e53238d024c8c3ae4dab91d221d42b1481b90360cb269cc92326ee001a68dcd1b1b56091c69c4dc7813a371a9bcc1cb05d14dde48d82371239248e4918006a6eb144426b4e0f8706383a9b9c4cd08f1346e124824d1a354dc630881e4a6df2574003536d86aa0cc2965d2cb0de14dae266806f0b5211f29b4c4ff0215495e2d587529b8f07fc17448098542495a3f6c35b03210bf61888dc6856f0c4491941f1841a18641fc92bf0fda4da41ee8be5096e20e442191df110248040ea863b03e207bc1a282fd0d3e03cc15b88090d73328c35c5369a57e196c3f651cf841e0ffc0fb4d03861a340a13bc277239d4a4e9498238a6cf1e243ef8023077a04849b2c4df0215483610581d5241a07ea080c101026d4d8e6da84daa6af35049ab53618b3610ec2c1535f8bd2) (ReplayFast.packedGroup 6 0x1cac0b381490e22421a285c6090cf914060e482a106a6096a0a3c4210a1604142b087b1018a17ac2ef80050c120724443826d1a8216842cc850111be01ec150825d06a634840b380ef028d142e3d880c5084217ac2ef8607000a182447189770d86142c2808d410b4225047fd9003129a3bb24bbc7b1018a10842f585df000a1824443826d1a821684281894111bd2536123845b1851250618d800500f601dc150803124f1238e062831b0bd203a409b48df9e72091c5468c2891b33fb4158915490ef0c0c43b869d2595158606281cb0392158446bc3a1073e08b2443c6070d860434136456188421ec44a788d7021a16644a688870ac22504388915e91af108449e87b1129e181c304826d0d86166439285990c1200146a0856102ce0d9c0a340c58f62031245cc36103920a9412e47b18b461e862ce84da84db3d647f741479f8e400c802855f066e27d2062c4210b0a001430487a10f6235042d08599028e0c8c13689d1127a25cc4e189cb069e081c105888705a2158409e816306a6064c03d898d18a6091c7a68179085a1f0c46c89c50efe0314770809f11fd221e304872484db051c3d885990b4209b40e78741133a268c30489a50e4a1c248af4741800a07241a9911d00ee1cfe151825c84db182413683490cfb0d4c3928561800a4d321a4c00500f63ce2136c051048e44744b741478f6216643d080050c121cac0b38147131224dc4bb840f1305051e002859902ce182439585a10842051c03d826d039e268c49c8991081e2672136c98d0413091c79c41478412081c2cc84210b0a09b40a389d1127a26fc1a78348828f09b42cc8207041200140b3856113ea051c27c8fc0828f051c4a045618b32161419e8349800a059c304872b110e0d243b285610e7e25322b0c765037649f496492270ac20cac0bb4349929e28e40dd81490716362c922426d8b32081c1048349000a059c304872b084209b44e8894f13f628e415884f7203d09b6002859902ce1684210858506ce06ec1a7826d137e272c207c149081d09b63b2820d0412081c0e582b10e82235c46f88e3242e328c618826d110e27d44f689ab195601fc33e89f70cd227bc2d8848d895a10b42464887864e0ca483f43678b32108449e8941129a0ac438884f722c50d26304872b084216141b3911d00a2221c45c876517f224f44a0894d06920ac43888e011c361d025fcc765084216140dd834f24fa4b2491387410ac205e4487c2b1065626fa45cc00502ce10842c289d1129e27ec51c8347037605246c5924502f1221e00281670c121cac210888713a2253c4fd8a39068e05246c588b8910f10842c28765110e24f44a0894d06921cfe388873f11c6380461847b1884204347f787b108420ac449e80f1138d1ec621086070d86456a3d0c1cb21c516b627b86c28843188c210456f800a0d449a64421921e3bf43d08fb90bd6181c00283cf0b5a01ec5fc8e0b132a268c49c89910842015447d856f0cae267c15587b08adf3c4c89a845b2202457c8a5832b0ade41e2789c56d11c22a3689a845b22952386230845f226110863d08efd1c16268c4878939069e2fe44c88fb913322654303800500f616b41e784210d761a442c28a8d0e0a08c447087c502f603a407b86d912352a3679c8f231e0a15bc5464f059e7e0cac77c4ef783923bdc1248f2508b23ca277bcf0508b23c22705c7a1000a243c03d81c91c163ce488082472165382e48780050f4201ec0e48f1304a2093484c432f82f20cbc126824721992fe677e890f1f7216b45fc856b05a12fe677e8fb9121e15a42d6490f9f721192210cfb9084211962cf84da884307241678efd1f721824083831705960d4421085690e5510862108e0b03923ee41678107062e0b2c1a8833b07420e5477e87a10c0e00142329281237a28e40b3899d13ea1d9482d890f00a63ce477b8bf888cb188c232505b837603a42f585df0b0a072c06f803105d206cc4c189e112ce0a341b482f9028228de1c987c502ed119621081c91dfa1e84002807b08ca28dc789805904a2093450c90a50e6242a2789c1c91e4609247814ef78e623cea5fcc1c91e2609247974a3788ca1e8477e81c91f720b3c083831705960e842f589951346195c941899e8f63265402a846108be23ec06d86a9226111963d0800500f610840e48fb9059e041c18b82cb074217ac232899513323ce402a88fb01be00cc4c983b7226911963d08efd000a01ec7dc85ad084207241678107062e0b2c1a8839508ca27b402c8f3888cb177c79c805908ca04f40a081b312c1108670581c91f720b3c083831705960d4419d83a1072a3bf43d08607000a24e44a6894f1282166c940876500f61ec421084658ad61192210c13d084111960e48da920b510864a28107226a3bdc4a1842119423ce2210c42b128a16140e58a37126e0a34863893503720db4210803305d223d449f84b900ae0be4232885b101d108649a85eb0bd2072c06f842111ea2fe402b82831dc2020449d50c78bbe06ca705cfb91c15407e0a4907a9dfb167480f4ef792920edc4a24da99b520944123906c9b533bf41248ef6946f00dc93c482b80a601544ca47a1839220ac3d085a70b56431a415c3591f7207241679249074e0c5c6d4825a8f433ee470587a1105616a42cd894c905707241ac8fb90c0e1aec18c82c9223a)))) (q (q (ReplayFast.packedGroup 6 0x284e39f83b2939b24640f6891c933b0d041a58347172125de0e788ae929b0e7c64049118552072c0e492d291c716ec2e08a3490df14bc2a8855713ba279434f83030dd91d0e12487da8cc3072c177423d94ba238c330823d06461d0c820894d01ca15dc83e47438c12171c0d5872d1221198600180050c12099c43780b6847b000c33083f1228a44143a1823d0fe2464464c90410bc2178c001800509ba15dc22185c705a227cc08f936e8cc3238c88287430006001430481c90b86172c05b8267216e2534191894f047a1c943f7866d0e5e227433b915d049219824a7c00505a20dfc6e748e38396182447185c30b96237c336829f05060dfc4a6c6090e5a00140b48911a20a45942b6907c91c7238c00183f12289238e30f88df12223e8447184dc9223072c3a180050c1214442e185cb0cda0a7c141837f0e5a05a4488848b17e2258c51189ef0e2e053c8454911a20a3ec42b68f7091c7122c13385af220a1d0c0e585590b8e481c69f8a2312c60db442888570ec648ac17791fb23221de447889db011a07ec64e925491bf182433a488789e61362423ce8303651ec64ef83d313ad1e8614d82828eeb031400183ef07da17243a4c49307651d0e324864122491cfe9c684d88cfb000c292925c8bcb14941d945ad8a9a4ca22d5c0fb01f224522b0ca4314521a7c4e84509839607247e48fcf1cda3f4c203820f12f1141e4c289870c5a25e2232c2a124f11086001803b0c0e072c0e48dd504ba04141cf83610456244450486bd13a2262400e8d26828f0d5c19940c5818a072484c8507018a072485984650842182400281471a82168406281c9049a265422f90ae8a0f051c2d08465084200142d2807b018a07247814465828e166406281c908ca141c284856d213114260a38609000a350406281c9215d141e0a385990c12168c39580c50ac111960a38599000a16940b380c503924152210c1470b4a16843a041478f4207242108465021a181c36180c5028e37021a4c1c9215e42cc22c90aa828f0d240a380c509b615ac2b482d1081e27ec35089f0881f07242d54349818a072484c4147818a108430380050c1207243d8840f0692051c2d4859f0b4a270c1e7844d2136116484f41478f62103c1a4842113a2031430381c9028e1b0c4e3810d214a3f2c39885092152179484d41478f62103c21085990a0e051a284c7b1081e031421086070392137c27386c32149103e2078465081e14242d68569081e136a2d6c2d10ad6136a284c421018a07244df85090ad215ac2d5d3870ac3072485c4509884226fc49e89d1018a001430481c91396059c39581490e224172207c4210b32169420785078842274421085a5127a16844e180c5000a07243a0898d00f6197402c8f0c830f29540bb40c5818a108400286090392061c28385610b4e16742d185ab0cfa1134086825f21fa3fac12485ac8a0f188c0c380c50842001430481c90a0e167433e844d04be43f4124898c8a0f10844e18187018a07244e886570cba27344c682a504ba0d7c1a9893d081e16644e3810d01e2159c7f54187818a10840c385090c46270c283845f131a3c8c32e867d13a114260c380c5084218240e48249131a141c228859b0b4e16a4207832306a6211c12e848305320a9433845078392097c2108607138619f422c89d10cae2734152825d06be0d4c207859925021b0c89b87310ad244ea207c9bf127a274400286091396059c395840e830f03143038623030e0d9c791824918523d9c1e785070a123cec312c2b11dd10d9e128845f1851061e3118005039219f40c386250b4a01ec03b82a304ba0d4c07783668adb157c2b643678c12166439585a506ce253a33ec005039216ac03d807706c21cfa312c6230c0e0f3c0628421030e1b0c158913708b2283c07d8465128916b64cc80fb1271158631181870842181c2d685608adb0cac4fa456185620014304914d0ace11320c3c0c50842181c00286090ac21b0c2b6810d030e16a42cf911d079e11343128f672262118479a46259432283c4ca86a10492440a2b6c4210c0e158436180c503923f8c7f882490cfa1cc43508ff51332097c8de8fe70ada3fac31284590b36283a2b6c5e90bbe00143048a870ada113233ec6070392268c12f91bd1fce188c26d8a190ace11647f54561818a001430484df1a8216842cc8561183a13e47f18feb0cfa092422c91a31432284c41887110ee9189632086091fc63fd47f382490c4915862cc8609000a350426f80c50ac2092432184f91fd63fd4395832304761fdc3ef91a30cfb13d47f346258e560c8c6aa456189f23f8a285d10305623f8a062c0c522010d262108607000a18241a4850b021a061c2d4859f13860f3c2268fa51e55142e21083490c0e142c89186c30e861d249c5450b88420d244e3860700d643e42738fe28693108400285a10b4616942cc89c3127a051c285898d00f601647954147939624f44e880050c1226fc395816702921c4483740c58c4a10843038005039203142b087b1028e0d2408689c7110e0a8412f825d237a0e7c1a992790cfa166c4e18077128200d448f89c101ee0edc7fd48878842051c1a489c7021a181c3d886c3131a091c3118607000a0f3c03d8f431ea2139c77643498ac21ec421081470b42166433e850b131a091c1a4467d939627440028609137e) (q (ReplayFast.packedGroup 6 0x16542c58c969fa7044c17d81289f9f0c7c2ab92329f9316847e3c4c907653eee1e5803d265a4daa7dcc6d50eb53da60de854311093d2e25f8f689e0f3c1c7a5911304a23c9a783d0c51e0e093484e4f4b8492091c7a54fb18a960eca7d2c4c124f53dc608a81289eb3149c26e4f2b86a229e61bf8338804f004c0ff8a79165e4dc41c180269ddb37240834ee583aa0ef415693649d0b13bc1d94e79849a32dc69cc71104751fee326846f0ff52be627d8af89903131c9c4434581c63f32039c34514ba01ca37dc1cb0df624564a68e948df724845fc8e7e863b154c26183b280e70d1403980c5063a0c7c48a83b3098e130c37d8a55993a23ce6e08a5511e52d1629386e4868b0d145ba89cd874e4a0a4a6c94d1cfd262600180051a71253616f8ebc928f273449049158a9234c2384c8ef0fa22ef237bc5cb26ed0d1637b831f063a0d1437dc0030072134401f46f7922a01ca295c8c703650d1664e807380e60d1437d8947063a000c189831f0a92154c01f8b44868b251c18c831d12e60c7c48c80730006072418982f5073e0e9c37b852b068a131c26184c5098212ac01c88f912f226147148d270a820a5c12d80e900a24c3a295c6f7018a320418f8003063a39e401f84d1076625f418c897312320c4c4ba8073000a18244c586e50a56172c2e1841f12a6113c4c18113207210b44bd894d07822624392810b12fe1c2407c8fba9cf3320437b8947063a0314189831f168a39e429383b29cf318246c5c4d30cd9320618e86f7128e0314001860706260c7c01c8eb7168a2dd464085cb0766132c26783cb07da3c4c4bc4c8191f2000c01c897d123225d40028953015e044c0418e58968b24646408e7e928f0c7418f8919128e28a45a284cf16eb18243364b45923228a4001860707da25e400d88f9099a0f2c56b4947928e01cc37d831f06260c744a380c5076616bc00b891912ea0e9c36386e50a56172c213898b12a625e41ba8113003623e406e807f16e90d1606283b3168a0d124a3c017063a0c7c48c80030c0e0c4c2a485530a9e32044bc83ef079a251c1fd83ff208d0d1648c8975018a0ecc2e685c913162fe44c086d5208101ce062831d063e1be40398d8b12320d144938a29898e130c47c86f5803625e21a2c31d063e362c1a2807314521bd437c80c506263a141d984c71cf13a1648c89750b9a17245fc89810daa3a1273ccd8b063a01cc51481c9073e0e9c26284c104ba38a64bd898511f2001403c896f00ae196c7284e01839607247004e1b8396072448a8e019d6e39e41068e7a868b01cc37c8345018a249e52e83b2868b28a418e80731316131c26183451b8232721a2c0730982131c18f8345124d01ce18e80731b1625f42de898a9b1728a46aacc9d122b072c0e488079c52082c10c90e080e7072418f839f074e01cc48a880694ab00744924915863e01cc52a8345124e0c7448c8319123e28a437c80030c0e073c48a86c3248e0fb47008924922b0c7418f8073123229544798345124e28a437c86ad193a031400e89250992284a45acfc9041e3f4a1a2c31f063a246418c891f018a00140e4839f074e11441a286ad021624ac48a88b5123601e40e781910b563b9245ac1c904b90d1647981c9073e0e9c4988345100f097448d434588a200140e4823f039e015c32e80791e1901ce52a8a290df2072418e8319063e0bd41cf83a7100e22d44b9897d11f212cc6aa825b12de0d14147807312f6015c6c586ad1312197479c4d8b92e60314085897f032214f407c858d126e344445d4073818a000c26483b30852109c1e083f112fe232c2e5853d1306254c4c5858700e5355618e88b514aa201c51486f90c0e35546c5897a9aab00140e4839f074e114477648b5916a201c52a8a290df200140e48319073e0e9c00c8d551c363bb612e80789c37181c6c5c4c908520f040354d5591fe072c0e4825b1b1623ea51cc4c908f922d64038a5506320c7c9b48a290df20c7418c839f074e22d43568c9d12e625fc07c8e70916b1a440628607000a18240e486c309f628e426484cf0896097403c8191193a25cc4c4897b130a25bc49b8657194222d2403c80700060fb452a8a29063a355477688f90036386a789ceb107f23aca74cc20d1d2e0fe474c4e6f841a39ba715ce8f1c563a326aaca2903920c744bc8dc11aaa3a2a77ec97d12f20f4c4c04dc18032007c4824a5594521be4001831d063e29541f688071b82249448c8eed9c022b5c6aa4dc183920e7c1d3825d1b8122d607a88b49b830c6418e8a290df2295400183ed100e37044b989c1003e32726aac1cb1aa937066e089791d032b5c70dceb11d660fe475b4ad795ae382e1ff8407225d38060e48e8b215a0ffc8584dc18396072464e801f1326362e0e78e28993b072c64e8d559d2a34861068eb6993b07247454a55818a134452a8426900f181c4034c9992ea007c4eb4947928e320400f8eb2990325d408b89809863265c1e9899a97f32fe44ef811312c92fe608a811712b5251e822904b080e3a024a1c94312960f4c4a3494981f203d44a44a298df2000c18e831f007200fc2688a2917f213ec20f4915818a0724028825b0322246c02c8914985302848c54bf9818a000c01f803909a2295633e83b29487172433a4a39818a0ecc33e841e94531be4062831f00060c7401f803909a2) (ReplayFast.packedGroup 6 0x158a0bdc3b30b5e0db40418b9707fa17145cd8ba5173a1d8c38b856310f221cc40e8253102223bc0d185150eb5026e5c88abb076606bc2d787bd11ca21cc084816515ee020c5cb85c5013505962d785c7173a2e941b786ee82131ef443992f517222aec0d785af03ba2bdc2e3809b973a2e9438b856280330d741b0802914c20d8c55d835717220cec1d083950bc214bc2a985470aaa026c5d08b9b152a0c24084807f003204ac3db81338efe3d2c9418b9e8213030c0bb87c118420b4c0db8af6818704f4099401986ba0d842aa8a950aa62e8418487670a8e2e6c1b18abb013614bc2f081bb06ae2e441cf833b07420e5403f80190182030c0848035806a05da084c7c10f8a489c6108393104a0b4c1b585b715ee2e040558b968033155454a80191636005c2a98ba10612151c5cd809b0a5e05ec3de87c10ffe30840938117171e2d641198b8103d60dac144827480530d8c1b0835d157606ec1ab8b9106760e841ca8109152a00a42f0852f0aa6151c04d8ba117361d9c1848165002e037c06e805102f61f043e287c718420b4c57b809d013e2e045cb8bb90b6e2e7c2ee84ad0a39059618482b9006b04f40a081b315ed00a61ae836102122a5401b836315760d5c19d83a1076600a436280df00fe005c01a8b1b060a08740748165153108765c88abb035e0ae40bb85370f7a2e6c97a840c835f05040a48af70b8e2e720b2c36106ba0e8401480df006a2c6c00b86c5001200dc1d98109152a0d5c1b1839f072a059428783c1172a1c0c5d087670a8606bc58d830500fe16bc55d81bb1022177497a87bb081a04a45cd8117022a2e3c6e38af682cb0d7401b83b306c60d8455d81bb073e0cec1d083950d5a13ec5d0848102ca2e520d7c4ad094e2e5a0b2c5430ece0c142d7841f2506128c2928b9f08fe12dc14a862f05d2087455192b1171d00a601b83b306ba0d844c68109152a01440b28017005200d40678b1b060a4a941b0835d06760d8c55d889f17320d5c5c88395026605e43de88e525ea12c40d78af6896316bc1b0835706ba2e441b681a3022a29bc5cd4165806e0ecc2d7835d06c2042454a836315760d5c5c8839f06760e841ca80dd008612c40078097002201ec1748af719262e3c0a0836d15320592258c043131a001a206c5af1722172c2e18af7155207761b681a482130e7c0199234806f0d8c1b0835d15760d5c5c8839f06760e842f485a70e8e168c2ce8b95173a05240ee87c10f86489c610877f006e0424019810d0275042655d8b99152a042406f80dd008601ea084c017006a1ee458d403795762e542068b91173a05245cc81bb00fa298402a84b9006e042454a8ee31dde344429e88250aba3bac326843c806f48d400b8037019a0a4c58d440d81d22a6409d8cd1002e00cc58d8a6100aa12e414980cc83bb05e40bb805501d22a6453080330275026e2a68555153101961b0835d03ba05cc5cb835717220db41b18abb028226341d085850baa16442ca858b17322e545ce85c5155a0ecc5cd85510a9a2a545c981150612068c3e68c211ee2005c00d8a6101be0374032809a83bb0d841ab835d17220db41b18abb0282178c2f881dd0b2a162c5ca8b9d0806133426584c1172629845cf8b970c5a020c0d28b070f9d0776255836106ae0d745c88363157605043b381bb073e0cec0ee87cb25ea489c40881770a6a150c074830789622e6a0eec4ab0bd62e441b681410ece06ec0d281dd244e209429f853517262e6c1fe84d1172e020c53041dd97220db40a081a3067607720b9c36106ae0d745c8836d06c62aec0a0876703760cec1d0817317360c1c20687bd244e239497a81a500fe020c53080dd002e29bc5cc853b1132209454a84af00662e4a537c36106ae0d745c8836d155a21165ce8ba50ddf1c5c3ae430786ba0d840b98b9b06c62aec2c883070a8a2e62206c35d06c205cc5cd835717220d8c55d8141073e0cec0bb80e9081a019c54c440d86ba0d840b98b9b0ece0e7c5568b9d174a10342a184b180ce2a52206c36106ae0d745c8871706da0d8c55d814106760e84377875c82e70d841ab835d17220db41b18abb02821d9c0dd839f06760e8429a817325ea103440884b1095a2e7c28ecfd1172910361d0833b073e0d741b0836315760d5c5c8814106da05cc3e688710a6a16445cc83070aa2153454a8b93022a0f4c7fd851c860f0d841ae83631576162c5ce8585060e0eca0b9c5350ece06ec0d281a300fe020c08a8a61152a036c06e803100a2005c0198b1b172618cc25783d3081a2114537922710fa05cc2c880e91eca2e62377c1bb11d223bc91387d1110a05e40d284b300a201fc56d430786c20d5c1ae8b9106da0d8c55d814106760e842e18b9b174a1b343af88e911de489c3e881a5034601fc041811f022a29845c78a9501b6337402880e902e506d635686fe826705040a48af7173a171c0da40bd97220db40a0839f06760e840d181a500fe04dc09986d900ce17c4297855517422e6c5c9811f171e02f4530803101b62c6c02883070c6605e43e092690dde3fee3668ba4817b1d9c5c8836d028206e419d8081097a2e04412922702f202f44148307114a2c6a571c4b5104a489c0bc805100aa2b6e06d8a6095332a6454a80f717312a6607d80f51531161e7fd8ae315b6161c56e4ae38b1216345714ffb8b22))) (q (ReplayFast.packedGroup 6 0x17c404dc0e9026e2a62033cb990be2174c29c853b0a7a14c45c98ba1152a2e6c26484d1172a29845d2836f0136087c074806681371ef4472922b0d8e1c02014c01906c60d841ae8abb03760d5c5c8839f067600a45cf84cf09a6132c5c98a61172a026c2ed853f0a6615045d08b9b152a1ab43b58c9f1eca2e3c58d80e906d20a4c17c91fc81370d8c1b0835d157600640148b9f09962e542ca84c5172e134c53084cf172612ac0dd833b013603a410f87c30f8e1dfc084836306c20d7455d801900522e7c2658b9509a6298402a84cf172612ac3b38391174203343568c9f003a2c6a04dc36306c20d7455d801900522e7c2658b950b2a134c5308055098a2e5c2678b930be212ac1ab8b91073e0cec1ca809b017e217c092884d076a102c0b783d3018d04961ca833b06ba0d841ab8b9106c62aec00c84ab00522e7c2698a6109962e5402a8595073e17c42678b93013602fc2628b97037636143568ba10ece04262ee8c5d0b62031e5cd84d5173902fe3e38c3f02f2031c03f80c28137005c00d813b152900a61b0835d00522e7400c809b09822e5c2d884c91726133453083631576162c3b484ab037602fc5d0853f0c5a22144588b60817f0d841ab835d17220d8c55d8029173a02fc1c580e90032026c2608b970b621334530858b0ed217c425581bb073e0cec0da86c7174a0dbc9c7925b251e049454a40bf86c20d740148b9d0032026c2608b970b6213245c983631576162c3b485f1095606ec1ab8b91073e1ef491388e5104a14fc5d081b50d8e326c5d2409b86c20d745ca8ba506c20d5c1ae8b9106c62aec0148b9d0292162c00c85f1073e0dbc38b85b301362e840da86c7017b36ac3ad409b8b660d841ab835d17221c5c1b783631576162c3b48019095606ec1cf833b072a026c074875d11de22147b48535060d026e2d9871706de04cc3ad86c7021100a600c836306c20d7455d8357172200a45d080bd0e0a2e941b780bf172a165404d84d5173504ce2ca84ab037623a44779227110a087c29f8a6109a22e4a05fc4ab099a13242608a6117262e5c14b862d0b7a4c8a05ec0190bd61d2c1b08019017a13342f185eb06c602fc2c184fb24e211ea05fc36106ba02f44c6843f0f6902f61b0835d00520d8c55d8b950b2a13541b0835d17422e6c5d2809b8a6a1da400c84ab06c60d841ae8abb03760d5c0998b9080530e7c00c85f1006d00661ae836106c62aec1cf80190b222e640148ba100cb153c01bc6ad0e0500a61b0835706ba2e941b18abb0032162c5ce859117322ab42ca8b950ba216141d0806515ee171c1d9854d0aa22a54014830917262e6c3668b9106de35dc65740299fa22e7a00cc36106ba2e941b0835d006e2e7c0148019172602f41d9809b0a9e2e843168164813700a405e83b306c20d7400c8b93006e2e7c25d809b06c62aec1ab8b9106760e540b98ba10c5a02fa0b9c52f037615242ab8b9b153216e401ac5dd0f8e00d205ec09b06c20d7400c8b9306c62aec1ab8b9106760e842d385a30b3a2e545cc8b9d0a7202f205fc36106ba00645c9853f0052026c1b18abb06ae2e4419d83a1017e0ecc2d3859d172a02f45ce40bf86c20d740b28b9906ae2e441b78019172614fc01b8b9f0976026c1b18abb03760cec1d083950bd205cc5cd854b152a2a640d785bd0b822e5c57b80bf171e1b3c4118bbb052e0a2c4628a611702489c05080c302ed06be18481bb104e320c45d8c21052e01440958a61002e037a0b9c5b90d9a221447788cd0eb61bac38286910e9505961b0835d00322e4c01b8b9f097600a42d18b1107662e6c2a885b90d9a2a8c54a413386de16e4366928e82131b3c1768b8e817f22fc62f809f027a298400d8898817b12d40dd81490e2e42fc2d98ae3172e177403f87c704a607740bc8af700aa027c530409b86ba0d843b48b9f006f0e84941402986ba0d841ab8b9106c62aec0d785af00322e4c0dd833b0052298401b8af706da026c47880bd017e17742578b970b8a211205fc35d06c21d8c5d240bd8bc216bc1b0835706ba2e441cf85390a7e14cc5cc8ba1173606d42e186c7173a2e9438b875a81370cec1d087c704a605e40ee805100fe036a01bc1af037602f2014c35d06c20d5c5c88363157606bc00c8b9303760e7c19d84bd005200dc54a854101362bdc05ec5c70b9a172c5ce8ba5172e2e6c38b876306de4c1c62e409b8b5e0db404d8083172e17245d28b9b0ec60454335409b834a1f3c97a877f10220e44065403786760d8c1b0835d15760d5c5c881af00322e4c01b817701d20e7c01484bd0b5e06ec1d080bf15ee02f404d81330f9d02fe2f085af0b8e172c66e8b9d174a2e6c5c787170ec60dbc2998cbd1f71026e25e85af0376020c05e8b9725ea17245d28b9b0ec614cc4084037897a2e4455d85af03761ef43e3810911ca059457b8083172e17245d28b9b0ec614cc2ee40298bc2005c00d9233152900661ae8361174a0cec1ae836106ae2e441b18abb037600dc0148a6100320ecc0d7809b02f201545ca80bf0b5e1d8c10e85c70b8a232c57b8b9717362ef40b984b325ea2e8440885310a6e2e6454a86ad0d9108761ae836106ae2e441b18abb006e00641d981af0b5e2e7438b856306c20d5c1ae8b9106de20740bdc8ef0eb902fe1d985af017e05ec57b85c7173a2e941b787172616) (q (ReplayFast.packedGroup 6 0x15c5298a51149a1c5c0e790c881930b84064836f06f22f82064c7630ebe23a4064922715aa300c62d8a7501f6067a170ca7f15c230445b48cb103db015c3ad40c991da1dfc47284ad03da049455c8a5f01922cc20f6c4ad159a29a45ed80c980b202140644125839e4d7468d8d9e817b1d8c36380bd15822ed45ce8b25179606ec1b785bd266a4d7205ec6c70b6602f436d812505e20b82092ca63175e2e9c58e8b83010a0dd40f6812485c316cc1b78717245623a44758875101a15942168b9716462e1c5d482ff03da0b8205ec5b30ec622ec1b7871705e202f245dcbb314c62e4455e8bb10a6212e44ce805501f622ea178c5b30e2e052455d8ab1149e06fc17848af957210b455b4237846e1b6c26b46fd8dfa3ca23b8c2ff039e03ec02988ae8eb703ec17f89768dfb3d341248f08846f07f419986fd00fa1d6c60d8c23186e2eac6158bdf046e1dc42168f288eb701f43ad8b6316562d4459b8771046e3c8a3adc07d0b0e1d6c62b8bc917d608dc0e790988eb70bdc3b8875b03da3c5a3adcb8d158a2fb40e780fb115d1bf603e8b3b181e30545fe8bdd18261dc40f6842d1e351abe35789cd0e0217a430592830742192c3a842f18ec60dbc178935c8257007c09546af8d564a0c1d386fc8b4f169c3a8431986321abc165457986f61d6a201c4030af2138a45ec52719c6132c1d94433a37e10ca353c2b10d4e083470a88bc9be3187c99b860a9b9711a41d94dc787f221226d5cea7076a3a2499b81cb1d5608bc211820d1aef0fe44bc4d5d8c3208342ea4d2d8b8a171c05b4d2382e2383a224c04d0ae6178c2ef848108910ec630d83b08bf3123c2fc4d11858e2bac96d93970d8133761fc8cc299a305f408247f9877a4b7c3fc4caf80961e0264fc4dd09b6326e2928c9389ea0eca641c68925561a9a0b2c28f02c92c263988b089473193497e800107d63f2422547fd94721ff263fc5ff25c531de1fc92e11a75318630286c098bb0e5c1cf8332988b0b7c5b54c3f87f212c469d442f87f610bc1ed84390a22156463083bc97ef15fc0b94bbb8b9622b25dcd2f3077d2e963208bf0973f15dc7ac47fb808e1fea3a4c4a10e912116263884497371e1c4178a6c97270b9c5444b8f98fe07f20e0c68b03812c0691f8b009703157c5424b09832a2c225acc5c30b052c6e1be838502c12c1e795838702c12c0e13e918496032a741608338878319041e04af788be484a571c5f124bd2b6e294830295530fc462885c50b322d341d944798aaa15442f885e9012211e2553c28f0b2e0592551c37f10952a7e1a88aa68a37204490c851a952b171426083b294df011c3c04a618c22201252cc54f25f5292634483c491e30e541d0828284a71a2412948d388c2093433246f989160f72282c63f0d16234a15fc6f90a0a0afa466c4df273522162e487b690f3136c26c856710e714841d9485f8afe11bc234846d009a13f427783b310be21a62e58b4290bf05a40b18355160121362308a6c908b02846ae48278c2a1a24374932e9047091c1d6481d8c8a31120bcc17903dd200e17282e704ad1f2e3258ce3163e1a147e847c787fe2fdc6cb47c184de083c3ddc773241d1ee622d8cfe8f6f0f2c1e684c10a051dde5778aa1098229223a3c10b061a176a378cc790b524b740f480690de11c7e12a87aa8de30d6c0c746ef95fa4b7c536466b88c22de2327c03f0072134420f45ef8afa48822edcdcb0215175690481d48ba313542b1458589ba13642ac84df2375158e0b188ad02cd14ee022817d159e470445681628a3b12cc301451589161dda274c61922f112de30c8d1689671fcc3ef83df0963144431b83bc8947190c23fc24d233110fe288821c886b13642ac85ee881b0e841d382ca88171f7c42a843507750f96320845923b90f0622c875687231fcc3ef83dd07ca0eea051c88d23ba20ec051438b8f0e20ec1ff817907b905c62bf817109b90db626f864e860f13f469143038e3e1372169c4fd1d0508761fc821d10410ae627f8e82852b49bc08342538c36180a119c60307fe1fcc9a241718c0a15fc0268170843f0fe471f821da5be4d120eec54b020d06be30b921282f30214010417389ba05c658184da82df117c55741338b661d8c0dd8341026505960cf805318ed054e325866e827706f42c880f702e104ce38b8da6824b48ac40182748213111c30283ce818f093432081d70fba1f6442a919d112639e421b40c38c1637c40018a58817f151c1d9409b96c22a7c7a540678c0217fc909403589fe1362014c3030de100661b0835d06c60e7c55d80190be200a404d836106ba006401a8a6109a22e4c0148b99099a2e541db84d3173e1da419d839f06ae2e441b18abb00ce164425581bb24c20d841ae8019006a29842638124806b00a400c835d06c20d8c1ab8b91073e0cec1ca80bf006a030c5c984c30249030e1ca833b073e0d8c1ae836106ae2e4400c8029017e00d455d80671732164406380c302ee1f044348109172e13045ca83b709d104261ae83610211031e1ca833b073e0d8c1ae836106ae2e4400c8029017e00d455d807f018e04965cb81098b7a2e92063c4c1098a2e545cf805502a6087a01acabb00ce2e642c885e3095606ec0638b9f0ed200d2063c0b915762e642c884ab099e132c5c98b9500fa0edc02a88bb079234b205fc39f1576) (ReplayFast.packedGroup 6 0x28f40c7874506aa1c9a51ec60902ae05543964a298bc61824337866d092e35e2502c0030986131c01e8a2912310bce5f981d285d7072c1c282ea834f0bcc0d38a3085e70bcc51a86cf13bd18be3178a3d0c62281a317c62f0c662812514c4c1145238a2529c1c9125a2494529891a9273261c47c891912f6260c2a18ab680b3196c02c8938928b3eac7d3845b1dc1196e4a280530cb5251647a805712892ade0df90be94eb18240ab8a748cb7016448346578cb6195a415c1cb03923c7c786820b1ca10166415805911f50566415815894e329c44834aa791f6006c48d40318396072415380310455250e0e4893912863c1a549c1c9130225bc4be8a5312f1268e00181cb0392268a53ac1550e55268e18d803b045d195e4cf8657134528762698a1c94a70f4c7834a1d8c12131c50e809d0ce128760e58609098e15e43384a13891a162494d48f7892e000c00286090162134c33841878462165c0c34087810e255c04288f6810f021c04188fc936b01cc4da49e18006134c267803c936b072c0e4831e90ef425c10c90f490df000c00280ad098e02da37fc58b0b122512330c62d10ed15e614e82828aa7000c0e581c925d512865298bf9122d0e760648e89041e428218ec1cb03920c7410782191ee50c760e581c91efa082c7c3417b8c0e07241ad82c9256e0b2a0a0c9fd0d9a27e2092c14114ea05ec092851703960bbc17988c709b2069c807854f00e61bfc01a8a12824b05ec0a08aa714ea072c177812505e6069c0d184dc85e71b3436889e8834f291436a89e4824b072c1779037034e294c4f486cd024a27920bdc14114ea05ec51a80c50006072c17789df0d9e069c51883ef07e2128418e41a7839640dc16f90dc8347000c1f78553152505ee52d8a35028229d40bd81cb05de277c3678d31146105ee0a08a750396069c17789df02f6072c9928f8082f71c145538a35034e05ec54088ef0fa2050430d837b11c618241799039205a068c3248bf1027a156455b872c85e729d40e582ef13be0464553417b94ea2a9c4da8a3506f6238c06281cb0e0a05ec0438081143a243426383b3150217144778a2d0fa205340d1811905e5069e5538a7500fe05ee51a837b11c6072c38282ef13be04640d387d102f5050e18a8a7a82832a9c53a9041023229d40a088c720f9050653a8aa70cc241040a088e30e0a27a42bc88eb24d2277c529813d032a3e84437893f028627843918ab913ce45142cb8513073a12ac932844290df0314001800506aa4d6c0c78331137a0e5c1bf886f183248ca0a0c9df14a6182439389d5118e136483e8141127e03fc6974ab980062ae255dc23d209d2ae61f7855515252ade0e58ab586fe23c41984aa794ea2a9c4b64ab186a20b22553c96503960bbc4ad811d8daa04748204a93818a000c6288dfb07e119863308a758dba01cc3728a9307064de2298c53114ea280a549caa70dba2a4c0a984c501792a9e3728609154e0e0c33a4aa78dba01cc9bc86e495271b7403986e50c121c9c51fc37d26f119760ae936c8cb7196c32e8a3e84db072413690b294ff131c01e4a7b839236ba53ac5390a662892539c49707651d06986815d0e81067e30386090392118477b819f003a23ea538ca19132a2a9c4a24a698ed21d9c51e4a638392072c11b8a630432082c8764a638396072445a8ec294bf0dfc39348b59d3238aa333c8f31c01078e0f186671169294e0c9851117f2047c4904301837e14cc1804a518b36170c1d94a4f8aa6107a526c0e32021284e0718fb486f30de41d949cd8a520faa42cc8590761267664f89778aee0eca476c5c30a5a17a42c148e987f6334a472ceed09b122ee2cf9262915f3b5c1268f7e82030c5c08040a387f2185c051487d81c6403243ac2c70219216e561845f0176213c8ed8c24906b00441f648258c3a46b240ace17106a2dca3b9c26f0ee64952406c17d24e104863c291df2366008c0908ee48ee3038c77c475f9dd20384779475b815e381c0584717a3b646cc03083bf02d630ca357c25123411aae12483ac8ccf082c10c8fdc8b4f086446c4301897a209207ac301068e03d492681768b0f40ec07290768acb0ac481f44638ec64a3a18cc35d06310de62a484d8817b02f41b7c36f1a620dbc039803709b10dbe03980c50a9200dc509432f81ea03dc4e3431f855208b2178c609163d08de11b8e2b080e0fec86142e1801200fa11bce8d217a083c84841ed99861fcc1d841e39cee39bc736419f9c8e393c10693431c9105263b18da6826714e42a08a92824b155c18f870081f7163429c887d10b6118a064c20b041a3aaa05ed28307420e9c05e87030bd21d4a05ec0bd0d5648b205ec0bd25060e843a640bd99521abc36386910d561ab49418dd30c160e6414283a1054a0a7c15585a703c61e9c59392f70cce01f411b8763017a03245c28b95157e2c845df837903760d1c17f92888193161c36380fb0666032409240fb8b0e2b746058b5f192e1dc453d40c981f60322092cbff16923134568877114e103ee3b1836f0e2e1d7c47488e5244e20540a48ab5024a2b22064cb5d15b2301c62582ff06de04ca05ec07d0b0e078c3638333017a032407d842d033e29cc6008c5915a607b45a5419f885a16cc3b1836f0e2e48ac47488e5244e20540a488af024a2b2a0a4c33f02920cba07dc6fd00b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c00281c910de02dc2e483b30a8a152c0838acd01ee078c824832e81ef041c30383cb126e25fc48c897912f603dc1db8ff91ce60ffc2528ff685330a8c30484251aa60372043c037000600140438267015a049414c85470a9600ec2f88549159a1bd436c88ad1c86141a456ceab04de399a36cc1250532152c2a3800300762b3437a854903963a7428382990be2390a283c62f0a0d021e00181250532151c2a5803b0a9200dc0028acd010e22b436c875b0c5e19a4057889e915b000c09282990a8e152c01d8acd0cb9021e09282990a8e1524001854b00762b3401b8005090602bc44f8971010e1d6c132489f839618246558a5f108f22e4336475b935a26ec31989708db325f44b886690a0d1ade3248b8a85330a6445c8037018a000c0e580050c12196c3148cab0cdd197637a8eb68c5302bc2538a728af339a47d684071f4d0a6688e80c5000a072421083b30532132c6ed8c7a8533031421083b3006e000c0e580050c12196c14c84c1015e32ac33844bb8c121c9432e8726853300140e4911d00ee0d7c12e829902a5108609286090b861c921c6c08712c6242404089b084cb0c74733403784ca160409280370f910bae1d9854b01b603641538a56850b072c2bc4265806e04943048bbb0e59014e4a38052806f00dc04f809d11bd014e4c49336806f24e409285cb018a2874029854b076600dc45682eb0dbe14b201bc1250b960314029854b0766000c00280370f92125c3ad403783920494029854b158a0c6436c8073147a00dc08640538c1207240298265071a0a1449e83190c510e361ad80c50392040c0c682cf0d6e29d2142ca1d0396000c01d81c904ca08bc37a805306b60014142839707320b2c55b865b00f23f44152cc9d0a0e3ada142c1250b96211a132c053147a014c13281250c1234bc142810b09aa1cb2132c053143a29d41c68264850b03141c08ad11b290996001803b018a181c0e581c902161b0c0c683a1073e08ac4794053943a0494303800500a601dc03a8265050a0e343618421054a3f42210c32f020a2a0a1c6c1250c121354392428584ca0014029807500ee014450e8939024a172c30481c911720d8412e828505420a641c68b11098219c21c6c105000600ec0e581c9065e078c48c8975130a25e447c813305f612ec1c64265800a014c03a8a1d018a0724132872f063210846b4889f187509961328b2a964b181c0e48b2496571824314c6290e4d2c9608386bb059d2a0e4a4807315052526001803b0396072456681e312912a9e001803b0392264c4c68aa71a4d2c8e93381769643000c56cc03b1599014e0018a1d00762b645668052963b07247748fcd048e3f8a570c1c91d163a8c1238e4c80a7000c01d81c912f2246447c89370036014c12f896e80a7014c7264add93ca18cc4eb4ad98006287401d8a54860b072c0e4830495ab16c4509493d83920c64132489f8d6e041a197c89f065e24f2538c05914e2195c79c4ad380ae3bdc4154ac1818a151c1d984cf07fa2dd255cc0ff026922b609285cb0c1206c445691a6943b04942e580c5143924e609285cb018a24e450ec54716720eca49cc12518be072c1778a3d070a0ba418880030b960c3c0628a5715720e7c36d813d198e00140e487050a420ecc3c085811d062b0427d825d15a624e426284c714aa281249cca1d14aa25f4935893895a70014266807508f52b06062875285d7000c24a83ec824b231c17580c515820ecc092860909b213c40d991e9072a24c63a98726833b450c0ce90ac92530724167892d125e247c492893112521a741e9914295a30cc41aa835102092b360e581c9045d2b2e30381c9059e0b243a286ba95931a7c7f8427b80060014304827b1a910e964b983a504d90cbe44f832f123d2b069bb812491e72af437ac8f311f21bd448c4abf8396072400f82370b4e247a55ec1c91527349c64e897294a7072c0e48ad7100e25e2514c26f12e12526001803f123225e428388f900363ada2d5c6e30b562524497891f12561a7c44f8ff0929325244f289bd13ba1a7c07c90069293045c82045ab946228944e4869f0b563fc24a1c4f10765227e2d5894912551d060e581c91a4e048c0f146258aca3ed2295cf3b0c4a3c0a175c1250bc60bac1cb852a860b39249988e4685d728a43428609098a049418282eb0e8a2afa175ca290d0a000c26984cf05d600ec93c84cb0c1200142628c51024a1c9c39283810cba1d0403b805914a62a4c6e08e4c860b28a4342800309a6133c175803b24f2132c30383cb0c1217c409280c5060a1c9c392838114f6197426c81050a1d0c1600184d3099e00ec26586070796131462880c5000a072445c875319d201e419d836314a62a4c082805912860c146e0889f1b0a349c4e342eb9452132c2698125018a2af45608ac911721d4c1b18059099600142698079099e13140018c510396072418f86c913c22a4c36e82eb034e3d3c72a82191e212b260928ac58c121c9c3bd872495832af451481cb0392136418f803513c2319a55fcd8306712af651484cf09a6132c262800318a2049406281cb000a07241d3839f00e60c4418d825d0dba069c03c8a9315721d4c55b80591e223c841068f4e95730e7c1cb86090e4e1c940af8330945328a40924a5394a624a232dc1c9072a49ca02cc65b00b2265255bc0c50c12) (q (ReplayFast.packedGroup 6 0xa6e0e48f79115e3dec72d83fb13250a36142806d039609241b3896f1db2082c726428583923dd47c78f9306ce3b6a0c6c267006e0494062860914860ecc0c684c50cdd0636304867109a60e320a4c24704a23e4a067c037024a031400181cb000a18240e480cf0b920ecc19a84c50cde0a6c8c5822c82873b9c0718ef4819f00dc3048b1f0c1219b433a80c50006072c00281c9066a462c18f407b80f6033c01b814302920aa417a4143819e0314142807b006e0a3203dc1c900f603a416781250a8a152c19780c5050a063203dc07b050a033c01b80c502860a360a4837d05e90a161ca84ba828703143a981250a96151403d80cf018a182439287271b36050c08541338aa62b32095c1330ac21a6c4e740f78a8a136a03dc07b024a00dc03680cf0292050c146832105520bd42a386070be22acc1a6837f050a152407b8545018a00143c082b506620e7c095407b806e0524002807b072e0e3a03dc6090cea01ec24f8125006e01b4067814902860a3419082a905ea151c30385f115660d342a480f70a8a0314095d27903e64dcc095407b8c1219d4092803700da033c0a48143051a0c8415482f50a8e181c2f88ab3069a152407b80c5000a036c03d8409072a1d4c210440980da00140678125006e052415482f50a8e0c84146854901ee17c40a1860715660d3406d807b0c1219d4062840906720d5c210c725087611da204c037000a0e3e1cf939c869b151c0028075163a2a9a17ac0c50006001430483b3066a1dd40e582f4866b125c6c5862886430a340a480cf006e0494062800303960014304854b06362a2c31489110cde0bd61bf87a08553049430485c90a120c8419a428d82920314092828d0c121354729428d820e043418b8a7a83bb15140ee4149819e072c0e488d70ed504ae002807b0256001403d81c9059e2c744d08ac9131904ae58e899881ef0a9c1548948819f04940e48003006e03dc16786d902561824165835d14f61cac0a4854b072a0e3c20680c5039600140678522829313542ed40cf87fa151c06783b3015e133c14186708257000c07b838f018a049418b8a57006e1b6403982f503920b3c07487050292174c146895312d225b44ad89170d9e16f41ba875912c623ac1fe8c210256257a146c3170b82262c4f48933034b044c70d414981ee0e5c0e4840d039618240a4807f050619bc7a0867482931c1407b86d903920b3c07482f500e60c5c0a4839f072e18240d2813d0662415a0a4c0f7062e00dc36c82f503920b3c036870512aa254c4b6895b122e0a341ba81bd02920d3419f834b12d6257449a87230206136a0d2c409034a2ef41b989e888131f343e88c2111de2a0452289e91266044c2a18126871f0314674842086f70dec4b08a1b0e122a0207bc0c5081203da1bdc38f06f606943e787d110ca23bc3ae8a23091a28ea1c7c96312ce1624246842d26f6218a1bdc1b9071e0dec1b98a23148a28ec4f484ad14260c442a1893281ef049456080f6856f133c336426d8c0e195c1368e0f151a3ce2099c6a10ac103de062813307420e9c15b875308420ecc09280c5039215142a580f70bb6063215bc133074e0adc2f185f10a4504ce15b81250266152c222839f0a12148a3bac66f0edb131433a4445856e1114099476b818a18244984445824a152c3ba80030c0e11141cb80730dbe14b42e18421066a1cfc63280ff1b0e3eec6244335806e049400285c30669111609286090a460ce42e4808706430dfc33a4133856e049430481c9064204cc2ed85450a461724043850914f219d2099c2b70642049409983390a12148c28f8133056e0c8419c81250a12000c29180f706c6181c01f85f1088a0f3403681cb03922af494183a503c6386c55f81231249148e0928775151214b2284c42106ae021a25dc36309750c860398320888b049406286070a8a143c3ba83cb09aa1ecc45e852d081310846db8086826704940628609072a04cc26a87530e4904ce1cb82b7151204ca1bec753084104ce1cb8395006e04940628705250a04cc0c6ce8303190ade01b8125018a18240e487050ed60adc1ca839707060df4393866f0cea021c39684c50eda2ab427281331d0631c215bc1250812111417e82b70215111600181cb161a00fa15bc1250a8a102415b810509aa03149a983630ea5102609280c50c0e072c20485450a1e0f2c26a87b3117a0bba204c003024a139401f84090c0e1dac16a8511039607241e6852312e6261c48c897f1a4e03e434f85091fbe40042228ffc8a47049427281cb0392078c1978e831a5e12ea204c1cb0eea148c17741338c0e0f34001803f0396072419781e30a1225cc4bc8953131649ac4bf89371a062364204813303721704540859119790cd619a80868edb0ecc588854b0bb51b6630481c9081a0c3454f82cb06ba1c9a14cc03d14ae131c7d840f78a8a152c0e48107059e0cbc28881cb0a4203dc7f840cf8a8e13441d94087824a18242e1872c80db04940628609010e01b41fe854709a20ecc423842080db021c15181c900da033c2a9839f04b903de7f98fed1f9a3ed43f28fd8819f4474043806d01ae033c09280c50c12152c1d985c90842227c45c867080e31724336406d810e01b4422889f0c121db488e808700da211444f80d105464a0a036c08705324474043806d00e200dc09280c50006) (ReplayFast.packedGroup 6 0x15cc2b38e8509b120ae106861904de1f8a40fc2670d691fa60ea811197e6384a011c11100451f4677980e51df11f3e345864711151b169328d5a853b07c417d4093800200fc01c8093053a1b123e3c6412346116467647b38c8622323d4c68d0f43191c3504775809a1e023b7d31317861dae288875d8ab22fc23acc03724591d363038cbe8e8b3354411472b88b649d46374725906e194a391c47307911c262a88ab88dfb152c52846f1899a29422dbc971000d146e2db83d30a66146a29bc5410a6e2d5a36cc049016d08a611492cc8d4318748f592ba8d37011498f45d589fa13fc30945d38c0a395a2e0c60d163217c48f645bf80260fb444283ee8b37104c28f83ee803300643a6459988de1aa22bcc49d0765150e2a18579179a1a845eb45798d3e1a745e7454397462e8434d8b988a7b0c6c5944235840638cc11a839905d914c690883ec88eb11d41e4452386c6495a284c803040112ee3088c691c820aec91a83cc89272394086448d8ace0eca222c68b103910861ff820f0c3622243b7441984161752205c59b09c6160a204cf051e450a6e2cc8b4d0535075610c81d4871f003c778438b8bfa102a1bec6110de104ee29e813a86f7185c1c5436787322c1a1a6c6051ac10d263219292866b1a246674321898a281218ec49914710bfe32091c885f7185c3e342f19c163c4a15fc4bd0f5104ae26f812a830f0d3c0c342a98c864a1a152c64311a50a6e0098e0282630aec098428589be14c20dac54f036909ee2cd8fa484ef003c13b42658b8a4d82121c4a5106908de2cd8a94824b15347e440cf8c1e2d1a061c6431a1902a612f82a118f5020e137848b03f648bc66b407b84921f743fb81d303ae08ec38382ff050e0abc1b5881e80e31864054406f84a24b5201bc60700060314092807b00e217842a285490a96151c360806f006e020c5658669062a30a42838a570cb9020e01b806f00f6049403885490c0e151c2f8854b057e154c4228acd0dea2b34041403780f6049403885490c0e15142a586c10a8e00dc18a813280db0bec18489e4806f00dc0438071024a01b430385470832000c2a585e1018a295c2f88ab3000a182494180c3055611dc37a807915c100de038806f0be200dc0018005010e4a0c15580ad0f022b8a043c6090cdd01be46f8003018a049403885f1006e01b403d85e10a92181c2a286c10d761d1404380cf00fe0bac2a383ed055a2acc2a580050392099c8c5829d16260b2462a86df03ba05f4102878100de08dc99b82650fc2477c0ea8243266d09960fd81ef0c3a445211bc2370c8619248a542378392099483c823720a909960e581af048608dc125c0e52079090e0e48349216e405416f89d8846f4a1c8f781d4835f039481140cf824a00dc036807100f617842a486070a8a1b0435d872f010e151c2f8854b019d06360728f62819f0ab43038ab30a22031400180cf14ae0c542a940cf80060fb40e58005039208bc06780b704ce2c5c5348507031a45d476990f3241a432a0c6c1cb039208bc00183ed031a25bc4c989991236298c11b83b7003e4c546d5418d8392000c1f681cb031a430c7489095214242f4125824307f6257c50089250fd216fc63a418d84924cdc888920d1d55033e0e581c9045e109413285071f223eb41248f7c810f151c00183ed0bc2181c2f88ab30a96072c00281c9015e00ec11786f5010e0e341328e691cbe092472d4087839607242a38549045e17c4041cb17054901c60368037024a14440018607000a18240e480cf00e2063413d82850896021c26989e1099e01e41f683cb05523c1c0d7808319421bf4415848b12f9020e50689610106241a0d7c1c91e0e1824002844b05360944126909f2142190422f81ae855325544cb808311f50a6e3048005089607247838ef70dfa122c506408784f601c403f8125018a18241d980871486072c18e428584f6063426582f084f7338c0c6c071031a033c03681250a2203141fe85c90766181c26083cb098a000c263803d000a01e42418493092209ec4b7899311f6267c4ca8a63003a18c40cf8ed284f7181c001803d000a01e430481c91e0e0a1413d93371be20324851909f1e02190457b4285800600f40028079039625e447c8e2916ce02ec1ff8f1c84f707247838607079609ec4ff8ad3120909ee0e581c914c608dc1fd83f9048e393a038c0cf00da049406280030c0e00140e4807107fa17241d984c7098201e401e83cb0926124424b8265051a0a12038c037024a031400181cb000a18240388b7509960ecc52880870552290c3c1837f26d60a7c314828280e3338c0028037000601c405b8281018a18a413d81250e0a134c1d985af0b86021c2848331067204f4039837a80e3033c09280c50396182414d83b3010e01c4521831d86fe33ca14dc06d0c120a6c336428d851a22ba14dc609000a112c001860713c2133c26983ed079601e4142829b04ca0a360a482491dc109960e581c912de264c132831d11690636067806d006e049406280030c0e00143048267031a0c8405b8a430ce20ecc4f084cf09a6132c1f683cb00f2112c1464321831a099c0678125018a17241d980c5024a0ff430384c10796000c263803d00da001403c803710de18242498491051b0a1414d828d128a15e458a428d850a01b40e58249051a25bc732820b1f09))) (q (ReplayFast.packedGroup 6 0x944618442d806e000c18984d91552267c0e4888709e20b3c285933c883f00dc0e48a87143a102412f933a86270194002860902e50196521803705a20194189841f085a322422990730ada43ea229c4db0a8a03143a4442d806e03142e28582883f0c4c01b80c5227a19f42c1841e86270c4c83a83a981ca40e2189c065018a00dc64483fd0c0e17242c184db0a8a0ecc26083cb098a131c26f85110906290c60e82d108ae187c1f08839107a46cc8ce885316ee41a48388d3f19ae31dc8d1831308b6240c4fb920f192901964df8a43183a00dc168800300ca29d426d83a9083e115c22989ef13ea157c216907313da19f409283ec88af290c01b82d1039641842b6933688a7137426d854509be290c01b80c50006072c0e4899f036a19f41f68619041a0ecc1f984171eda08bc38c8982883f00dc16881cb21be44f420f8c8b20720bbc8a782df13a90ea603289bf09ba144426d84df07520c4c20f8a43183a137c01b91b908b2287220fca4320ea0cac87e43139486307438c83130c3e180c5bc87f307c210b40a890748753019426d84df137e290c60e803705a227bc4fa83a90626187c2d88a431122223c5bc8f6d11aa4674256842d0b120fdc38e8def21fa20449078860875300dc16889f514861c4c4fe43139486072c86f855f20c101961d48a43006e0b4406285590b06171c2e185e30bc219f439f806520ea43f489e832b13de107c4f9406589be26fc521803705a219140328a3513e61c544cf8d09036b290c87f832b20ed0196521864509be16bc2f189bf075200dc1688003000a06d436386dd00e60194527823d07ae1d94189936f13d606e41e985330a3221c45ad91b887af00dc16889fb14120f4c4cf4313948600dc4cf870f07ad08f64f78a230e1628820dac4df148600dc168823d08a627bc511870b0daa1b3451089db143e0c4c0da445394861a3432289bf03960f5c6f5907321ba37b430e91d51eda039422984570a350f5e1eb83d31ed908f60e5823d21cd26fe1d48a43006e0b44062891b20e244c487c89ef0ada160c2e185e30bc219f44f9912f083f0f4c20f89ea879f031430383cd079e151c7e3450b881e290c285892386562a0c19b440f806e07242079098921f07241678003000a26fc9b789f3124604547da856520290ea653c83a9121e290c01b80c50c0e07247078bc314d20b3c5458a9513961c443a589d0952b29a4521803705a20ac4881856d20f52a2e521803705a227d44df855f15070ac483d490f948600dc1688607039241d487e832b1c1e2f0c7f582cf150645321d4ca79148600dc16880c50c0e07242c185c70b86383c035867d2626137c1678a81075241d487e8feb121e4532541c2b1137d2a060e482cf006e0b444cf819d137d0ea61d48a7ba0d2038c7f143a9948619140e482cf006e0b440e58a7b06560cdc830907b0c3e1a2c158888b13a6220c1d44a7b83920b3c001800526de27cc4df811b0c4929e630381c920aa383c1a24a75948600dc16881c920aa42642b690ae94d3290c01b82d11f8215b47f14a5fa0fe29160718ff4948700dc51ed07f147703948214a3988be093432081d30fba350c3ca88551bfd2876880915f065641e2509c6430d41283693281348bf30aa48f7919a8827104420985f890f321e42b984da888f19342238579892215e2502c68309fa0ff41e444138c0a0f2a1f1c4fd0d060f2420a841309fa14941e4841107c6327c1d9859f051928062b3931c93ff13bc70e49bb8c9a112c22684910919104e2778413079126c612e8d7d04bd26867328e9b04de3aa22d0c5a11d09267e87d90730656451a166c2cd06b20982053c09f014e00ea24cd1e115fe4a8a247c5451925042628f852512aa123c4cf86050211123e28f848f19361262084c5250a3e2554084841107950426292851f12aa326c2468108933f17e4246844693330a84662499787fa4cb24c4c40b244125f630692c70b3a2f0a4b8c41512ba0f24311809092d709441588da488eb0ecc21384f508e925a627e85fb0e460eca4b3c4f52379258e124877292c310441e6495d882200341e484c125ad256e20d83b292ab11b46e54949a63a0eca436c86d02ed1c9642b8724886b14a421a8c8a8537136414d84dc927b322c294829b09b124e630e81c0851b043414681068863083c218491188c224422c9c4610b260eea47dc0711a1e23ea49bcb7d15e1126624684da863b1cc415242b7856e126480c893700024c242b984d506390ade24c864d12720adc1f68001126a112a15bc4990c9a0ada49cc93909b512362b9848c927315cc2b38d3d076524de24c864d07da4bf429284d5024a111a49ac4cb0cd924c689d891ba1f20cac8384917a31e0eea2d3c5a71a0524469058cd8921343e47ca826f21b523ee10786190c7123ce7518e6104de3a52477d02311d70394830428d862e33d20a4c28d1db605247ba48e580021e0246bc22104460ce2161c2210446183c54e82c30671234e12391f519c122f6123845b05c2208a45cc8271bee0cd2457c4590cc90b863fb87ef0f2a1f7c8ef805f077600740e940df81b60b8406f48ad88e64a4244fcd410a9a0eca442c20d16d5219632188638492350a14dc013053520fe16f8517107e34ea423c7df187d14c63248335112a223416a81190f3e00ac91c83f30a61098e10c8262906b) (q (ReplayFast.packedGroup 6 0x326449041a58526069208ac0df018a172414c83b30a920564566854b003601fc3038c91013e1bd408a83d1052625d414381bc8527072c48a41bd93ae27944ba82bf120104562a48acd0a8a152c03281c909b6055c0ee8115065e0b241ae8b248323056406f801b04ce019400180050c1202b40b083890cde0aac37081810671056606285c905320ecc2a5855301bf006c13385c900ca03140018005073e102406f81bd05320ecc2a58545014e00fc0f98161062a042c0c840df852601cc21d80df125e248400d82670b920314303829912660ecc36785451256056418a891f0d821a7c8b04159839607244a3891910ee3a8206fc43b074e006c13385c900ca03140018005159a0a4c0ac82990766151416d81dd1bc6037c05682fd82ae136a16dc1cb0392078c4ba80ab01410a662e485f1092a14b20accacd02b10a4e00d8267037b172406288f710e5056607480730396072405086df037a201c64c8159130d06f64a681a5993a25d20acc0e9014225344c58123085902ae94e8fb48143072c8118e9502463f6200dc0a1003602ac21d891d159a26b42e480c50006072c00285b702b2007c2a483b3098a26e43188e9c82b326b400181cb000a16dc3ad801f1d3904a62048a3e815702844d6807f00ca04f400b80ab014e24744ab854101fa0bf44d440fd86e6044c2768fd28157005c050807f0b92019409e80c50006152c0ac83b313560bf426284c1098e26a44dc89af11fa00f43b482971e9606fc9ca87a30efe03a49138ca502ea269c07e893a8037006c2e48511090603140018b67040a0a64288848300362d9c55280a1135a10ec48e80ab013e06944ab40ab803e15040de82f900fe019401b8003000a02b447e81a9097a0a4c06587a511ba308409482db1d7e3a8c67e839306760c9419989aa8143006c2888483000602840558b67040a00f421d8a54815702840e580ab08762b3437a8e9488771724062843a881300dc62e415980fe1724032813d006e0314001854b076602dc26284c1098e06a40af8155137200f447e8333136e24ec37f831b10960cec0ac40ab818a000c00280ab014200ec2a586288037072c204801b05de331c36d80d305fa126c26284c7159a1bd4229449b83960bbc2e480c510e50bf60e58cc701a6000c0e4803f061e08b2069c5c9018a000c0e581c90a960bf418883b301a608b401e401b8b92031400d843b8a9629ca00dc5c9018a29cc20490370006072c0e48549087626a44eb8921014200ec4808669045e006c229c5071d8d10ee21d80a1013e247408989568877000c01d8eb3159a1bd2204c0c507fb147c54b435b86ba0d6c59240b7818a000c00280b710de17241d943d397f2128449643138b9a06c2132d265076505060e58cc7240904966c087c909b904560e581c903c639dc73a8d771ce502f63d889da80cb182405e82670cea02f409281410626019401b82d1039600140e485c504ca26ec26c9265110e13c40d882cf121e142c4e4891f12b20454811902d04de3d8a092c065093e050418980c5006e02f413383fd09b20194304849b05a2000c002844b0162102409284cd13d627bc4f983b307a6221c2788a8087fb000c0028d2c828301941898141087602f413388de82830c4c06285c309aa181c03580bd00ca0014304844b07fa05041d992650a3e1aa428d8acd0aa60e7c18a810b18e2114a28dc0c50006072c52b8a5311e5114e19784528a3341a422bc0e52059114e0e58fe31fb20f5e1378f5a847b000c0e581c9007608bc0d1c5070cb9050600286090922112a05ec31300ca00dc16880050c12072405e81410b86068c225823d0a922a1c1eb423d817a00dc16883130282001403286090346112c46589eb0b8607244fc845314a22a1c265825f13ee2644316823d2161114e0a0803705a202f40e5852105de27f44ea86cf081f41f40729040834700dc16880bd0626050406285c309aa27c4303806b0a2201940e5848304ca0ff424889ed13fa27ac1d98879076e147c2a490db225e44e464389f882830c4c03280c50282068c2e28491036b34c41d941a3806e0b4405e83130282068c03280050c12112c0da84c9149e072423783d784be264411e9099260a42ca11ec209220209447914209849208220dac0bd006e0b444f7800500ca182422589f3062605040d18a4313d60f4c83990fb03321fdc3ef84d908a2137c2a783bf225e11a42464141806e0b4405e89f314861b740a0907d220a06643f891910396439c0e490b71982455a05eca430396114c0da8457017a1b7417781a7081d02f600280650c12112c20485e314862dd414f8687017a000c1f8803705a208f401b899f0a321c2c1eb8a328a3328d41e98a0a88af237c0dac4530369103e83e832b220906d652180370626099430380650b8a031426c840f0796246c0018aa9133e072424883b3110e13c4167850b036a0fe44e04453862601945218037018a181c0e585110b861354035891b08a6120c13283fd083e12441d988790a3e15244cf82ef036a19a41fc862f1416275c5038b670d9e439a229c03700060c4c00280650c12112c46583ed133e1144521860709aa01ac48d8511043a06d2216c6cf2081107e4d789b3076e26b2207c0050c12130c44f4409806e000c18984d91552267c2078065039210ec092842d150e107c50e840904be) (ReplayFast.packedGroup 6 0x25442dd811f1a2a2102054c5010dca0c6c018806501521b5426e815d00b23cf2054c5b90ec6181c1e58065027a001430489d7120227644c78533096a06fc02b8841127e034c0ae80fb089a3bda053c03d00aa00a418d8065018a181c00284c1014e04dc1d982370b9a058c07f83cd09010156014803d0636019406280550982029c09b83b3046e17349a340a7a4ca00a202ac01f005200f418d80310006006c1f78065000a18244a0929102aa05740be8aa3015a11345718136803f00a401e831b00ca007c02a894102fa4e3a00fc01f00520314260826480ab006c31b80a70036021c372805513b2047450d4055814e00a401e831b0062019409e8055120a244c481890b0a6612d43b185b902023d9407f88ff01d223d419e81bb0b2a2c8a02ac01f010e00a401e831b00ca04f406281bf019a27a451589fd0aa204047b280ff06d20ecc4e980e912a2131417b833d00aa16545208d2901510336053801b010e1b94014803d063603342ca811d01a7277449f80ff1ec9033605385b90ec6021c014803d0636019409e80cd13ae27741808f6501fe489c0748175127d0336053801b010e1b9408e40a7803e006c04386e5005200f418d803100ca04f4062890d13be28d450889f3037e1d8c1ba80a7144a15440808f650766272407480ff098a0bdc19e894b145e1654054c297146d029e4868a03097a284430383cb000a0724142858d076e029c054899a814f1d8c0df80370396015c147833f1e8a3c647a387552561021e01e801b0396182417788a50dba26d4337403d805203140019265007a04a4188801f010d00f600d86e50052499400183ef0c0e00f491981350812007c3db809f94a6069201ec02924ca019401b80c50006001401e84c7076617142e6801f02c610241aa8137066605f41cc84a701b5021e1d98a7f2465014e0e58abb205500a601480cd00a6131c4d14053813e006c01480cd061e1b8c18a805309ba01942bf84d914ba000c1f780c5039212a41d9888709e2029c1498086814f10241cf8065018a00140f980a70e6503360998028816f069c820409f80a600a4001801b006e03140028073136a02dc26084c7007649e423283a100f21d4408a8eb880a700a400b8acc8053014c014801b013e033403980b726f20e0c43740cd803647fc029409f8036014c0e582ef005201940d482e900e61b72029c02900fe000c01f801b00ca04f402984c7013e0f4c70d891912ea254c29b80fd019a02dc37140cd803626044bc800307de033436880b7130d033682883ff209902de0628a5d0369014e00d86e50dea000c01f81a48053000c01f801b00521bd402981410cd21b9414981131d6d021e69389bc80a7014c04384c5000600fc01486f500360fbc06286070396072475b80b70dca0f4c14985cd12ea2b744eb83b30a9e0f3445a40b78dea000c01f81cb0cce39f473d8a291cb1014e04384c5000600fc01486f50396006c06281c905de04a400f83b30dba01cc2a786f30bb60b3c54940298006006c1f78065006e001426380dd07320e84199801f095206dc2bf8168803f019400285c50b9a05a200dc065006e031400186070396172400d80b700520ecc2a4854b0a8a00fc066884505d603742128de307320e841518cc71876141c0db833300a61b0475b874f037a007c1d240cd8396006c05b8003018a172401483b30a9600fc2a486f5047a19a475b88f30eb500a605b801b0c0e32442e48003000a07242f884c50982131c093803d01a61bd4014807701bd00a605b84c70b92181c648801b0be21314260812701a61bd4001803d0956019401b81cb000a07240ac805102fa35f4948823f019a00a432d825d036e32ac19983a7187605a426a86c3083e1c0c69389a10a0e270c22c8ed2805300dc06280290e9d03360e581c91cc63b0c74b8ea517ea3a32014c6f5000600f464e86910dea00dc4bc8919130a25ec47c8541052e0edc066897f0f4a175c356926912e6141c014898682b302dc26385c90c0e324400d85f1098a130409380d30dea000c01e81c901bf097c64e832081a7000c01e860700ca00dc0628005039248cc7e78dc9026a0e5c1d3839f0812141c0db81610d361c2412d86c10e9e045479c8ed31f5a45f488f90cb14ca45b205bc01b0c0e32442e48065006e03140e580050c12072405b854b063600c41d984c50982034c09380df045a0e641d082a1036e0ccc03c81610f4e4e0435f81151e72056458a89c3141e286450b8a150a72163c3304159994209b44c640df863648cc00b813701be4e0401b86070f4e1b0c3644127818a019400286090afe1e0a08ac6570cb1037e26084c5095603a418d803103922504086831924a629c2069c5c900ca00149bf85d0816f17240628003016e0ecc2638ad8816f04cc00d918b074e17c430493488037072c0e4801b04ce037c1778cc701a60454187822b014e148405b41158396037c17786db198e034c2e480c510e6000c01f84c5098e068a06fc5c9018a037c2a48a728227275c4ba863113c5037e36f80de803f007c70d811312bd03e60e58925125e251c48c863321da0fec87740df81be006c03f85c9018a0a641d9852f0a92152c2a28159159a04540c881a5037a0dc407c8d55123103e656681bd00ca04f40e4806d1aaa25fc4a9811303421f34610812701d203e45588972837b)))) (q (q (ReplayFast.packedGroup 6 0xc973403f88b210d201ec48311f500ee20e895a8073190c93640378dba153c8f640299f7a0384805401f9086480441c88810bfe083c5e086cb0c75007663983f91065006e2d48069031d001e06a800b044e00e2002c0070007000c01b803e800700a400d8607000a182401f84cf0996112c1e5803d00062384001803d005200fc26984cb0d0a00ec0e481cb045e25ec4ca824d003d000e014803f09a600142658685007601e40e481cb045e133c30386090006241c4bd8b15003a0c12001c03d005200fc269800509961a1401d80790392072c11784cf0c0e0f2c00d86090896000c1f68ef7132625bc0cf8a62807b00a401f84d3000a132c342803b00f2006c304844b0392072c11784cf0c0e0f2c00183ed007900fe00d8b74807b35544bc897b12de015c6508f0707f63d0a01dc005039226c201bc0290006072c0e484cf09a6278401d831b063d00c624592068053028401880370052462c9c74037807a00a4018801b0396182409680a111e200dc1c3866d053e0ce201bc0c5007a00c409783b3006e006c03285770b9d00f601880c5007a15441d985510e1248cc204809e807b136401bc065018a00c42a583b30b9600142e181690036182401b8086805300c400d8065006e031400180050052152c1d985cb0b861b644a78168805301940148031018a001493283b3035615dc0b44029807e00f4204803100da006c0328037018a181c002860902521b8c33a81a706fe3cac19986bd06aa0d4c029815f0356027422783b324e2154423c802900b23d52029c0370036182433a803100ca03144a7926512ed00fe018801b00ca00dc06280030aae0ecc0d586d9129e019406280310aae25da01ec037007900c601880c5007e00c403985e100a61c0201fc3b30a9e00fa050c01b11bd014e5cf8064807f019406284db0aee0de2018c06d0036019406280030c0e072c0e480310142029c1c282ef05d21b1c187830d0d7a02dc0d583b30a5e02f401485450a9a2d3401f80531252078c70d81230e82273c4e08633016902f630386bd0036000c7f880bd0a8a15345a6803f00a624a470d81230e824cf476540bd80ca0bf419740b783960bbc45f86dc816b006c99e89c5139e270418484af1535029e050803100da01940628607016a055c2e383b3017e1af405b80bf018a028405a85c7076601940ab877b006201b405e8aad065e029a05ec6070d7a006c00183f1034e16ac2a68929208202f408b8a311466272434e9160817f031405080b50b8e0ecc0328157006201b40e482cf09e22c9205ac0a1016a172c26e40b794b200a41978ff0816b03141d980f709b9028600d8065006e001430480a1010e05a2050c0a1155a01b40e480310c0e1aec16780291fe201b401880a1155a181c35d81c9059e00a4054c0e1207d029e36f81c90c0e1aec1678037014e02ac4f289e713aa27a44de869d0e164022053c1cb1fb102860e591f1014d014e0e482cf0036000c1f889731dfa0672018c06d00ca031430381c9006202840ab80a900a61aec08585db061a029c057c5c3017d014e0548065006202840ab80c50a9a2ab402983b28153019401880a102ae05f4036801b00060014054803f016a02bc37a8e61071a462c0bd810b155a050437186fa816b006c032800301b23f5436c40a980ca00c4050815702fa01b400d80030c0e072459082a701b61b640548aad0d76042c18a85da81532294053c3d30dc602da050c0a1018a029c1d980f7110d029e03280050dee05a2050c0650062006c01b860902aa0574043c94f0ce900c60328037018a041404383b3013e00c42b781ad0b86014a04fc065000a4ce2043c4f3020d01b6043836f018a029c06680d301ba172c1d985470a96000c00d83ed0b960f3c36f8065036e136c0ab81070152028403680df007e027a036c1070006006c1f686df00ca04f401b80c50c0e0724360832f0e9e02ac19d836113b624844f289e913ba275c4de893f131e12bc03687670b7a1a7c0ce8591027603d444c81cf016a3ff2050c1070396028406f832f1fb1037e0e4835b062a0b22050c00300360fb436f803f034a1bd404e80a101f102a605480df039242da06fc10720823fcc083800303920cbc1ad82c9062a00fc0d281230416246206ec4d901a703341b780a701a6069c00d800307e200dc2eb86df018a072c9bb83b301ba15342a8874f06c6041405e9145267a439c0e480ab22c20ac485b40dd818a250a05ec01b00060fc405e9144819b029c043836f03964de406691f101a7172c58840cd806e0314303839f061a1b043a740a7810e00dc0028065014e1e9c0b040a98396439a053c037028d021e01b80c5072a1d42029c1cb0dba0bbc36f808707a6069c02940878036019400286090af5015e7288ec508b63b3a014c12b0052271a02acdcf02d100f61cc83a1066500c601b8351066500a609585610d3a289a00fc1c9073a4cda00dc01b0986031449385ad0037019409e8607003600a401e831b0062021c00f80550a02029c1e580a91406243451a8a11133612e43b180570b8a057c0ae89651296238c420852f05e9015e18d8031121a284402b8763097206fc0028609089a28b477b85b30b1203ec512923d1eca03fc00b80e902ca252a054c501063600c405489e91436282c48989a5096a14cc02b84dd00ca04f40af815d12da) (q (ReplayFast.packedGroup 6 0x49b214cca6f05310bbe695863a85533304154915285d73a8c105881485d3002475b4299995e0a641748e9301c617bc7ad42e985320ba417582ef01c617bc77442ef84b6038c2f78fec85d7038c2f78fe285d343e4798825b22650b6e0718f5a8073092401c42c981ca39fa14cc29901ca296c33c851109be31dc81d42c589be136a15fc619041a0aae3218962854f187427442a38c86313a004c00900090a8607180e51f690a7e072903a85330adc147c0e5206d09961e384f5088d096e1238bf483bf116c0ef41c984ce19dc9aa41a5804602720c5c6490c061fcc445888123be1e1410c83ff233600845ea86f90cfd044e27d92ee81bb0dcc1bb40678d1203ea01bc3fb0225006e00d907501ba019c01b900f20e6062c0e4907b0c1a383c0d2418ba0ee185c0708fc11c1e4884302855920f20e3c8fb8f6a80471e243f983ff0432008c709401b803624f401b40ff89fa136491085270a4215a4221803b0e450376834907500ce006c82a803701ba41cc80790770c2e03fc421864b071e03847b58fc10316233a07fd07720f209248fa877923361aac74382671b264b3206ec01304c9006e83e80dd20ea03fc01b906920aa006c12d92a720fe41dc839900f0a2e0ec442c87f307fe0f844678e8709063dac13f8b3f239a08145ea8ef88037037483a80ff20d200dc83a92a700ce41dc30a888f10a6069400983e302ae13f40028451158e006c66b8483051903760339075051e0a6414980dc822304446cb42998c1a059427d9313178615d4390852d0a921aea147c06701420a3c149c0d320f90a3e06e907483ab3b0464d846681bb037483e40f580264b449888b3e80cf41c40ea8067006e41d407f9055051e03d483b906907f217fc089848b1ed62cfc83c820515d9044e5f2811307b90a3e0da907280cf07548388037051e41d4149864b071e019c83c4293927a41ca147d075006e24f483980f581ea185c83b406788b216147b5851100cd03de7228d3e81eb03dc07a42878ef21c920f1c267046907560f1907c813b08643ee889b013a0752142c5691cd5078e01b907520aa41c40f1907908b241dc80790730a2e08720f1c0f703c509b68398cdd201d096e30d8615210107ee009928c83c7004c83c927f20d106b671e87f5021d00de01b9060820b041426c41558f562f94089c83d09be214c63640d9a32220ec3258c7303f60b5413386e514ce19d201bc1e301b200dc11e81ac806f096c0f180d920ea09b401b80ff050a41548398155002e41d407f820d20f641e40e4888b23be044c606922101aa15646044285a0ea03fc82a9077050a41ca053c4fd244213642498527014d0a1683d8e8703922234445883b23be384c089818b8a221a0a01bc0d903c600dc0c581a583e63f020c5c4fd244213642ba85690a4200ec1e482370f9500de0f180d904da08bc82a9077031613d401b84d5185a4d4c3ac83570349062e10684d909b614842b4844316720a1439182cf1c22062c7e08a830d250a1626c85210a4e136c70784930c0a148c3938969117509b657c81e284cb14a42cd8c510886322a12dc1e301b208f605085290459055683a908521064204345888d02aa20ec27e922109b2144429383df0b060fcc31183c8845b00dc26c422b88e60f2a113c7791c7907ce070900e83c7078c83841238246283454841e3a0ea415483c906904921c948fa81d3041a41da0e7c2511b46074a0e5d07b03931a2c83f41bd84160fec53541b58a52137426c8c8924b22aa44e690190bc6003421441ad8c3e18648404003800632fa0d3c0030a750696001834c8347000c97b41a180064a620cfc00325d9067600191c08323000c960417b800646a20bac0032541059600187be82bf000c3da415d80064a920acc0032349051e001860a803b083430c801d1aba1a645b5413b87f2208495f882f090622247ab8ce2820b1ac436e40d9a0c2036483e40db8276051a06cd05501b2036c0829074822741dc83d8e251f81041607f81050c3a044c442907682af0f8c27e8c35001a25746c8852514a225220aac89523ea42047e2908302aa14547b74155800646a477d8b4f20d5051e27e81298252488209dc3e309fa488431184d90a4a160a06dc0d90276036a073c0e7187105061078b6a827713ec9898bc312fa2d6206cc0d920f904d60068c35082a32441f640d9a0aa41d409a80d301b104de1ff8826826b000c97f80da8267082c5ea412b80064bfa050c0a1262504a647684d8824f116478740d58006035208ec40703aa086408bc2ad26cd045634690ea82270b7c80741058d121a34844410188b209245428bc70e22466207fc6450c9241ba07ec249260103ee22d8fda80f7195403d40f98d12345a043c011010e0fba07bc6410c9241b206ec0dd20d103d6445860323662154329907881b741f4838905501b6418206fc24925861c9206ec3c520f1036e83a907720f2403c16f80c5116d036630e907720f2403c1068641188903567b58e8723523be203dc64100f5034e344907a819b082c5b540c5a4021c9205fc777199502f6162810c816f0e7c91d40b5a566385a053c59f0b05028629485250a3e183427d897d12c20eca04fccc916fa01c204ec6950c75021e1fe83ec80f3000c59a407389e221e2036c5691a6901a600683b30e92105c1f640658c2e01661fc83c080a7) (ReplayFast.packedGroup 6 0x22f400981e280cf10ac0228023207603847f6815d02fa004c871824908b2019c2ac81a700df178c31040678c9210dc8dc884f09be477c46888c8804701142ef81830ad6158a010d1c519ad0076033861f003a0a643828081010e04ec106802107fe473c03780d90316008c3ee87e7113602748cd88b7198218ec31c887f0d1e0b5c46286b90bb21bb206ccaf9229a36c41e68fea80df44e406c87d7233644d2010c08100de00740108299027e0f34090817b01c239c2090ce4d0712048209fcf3102f63ac209dc0810339048e0708fec810f0204033801d053243fc106808721f22be48818db1079a3f8a043c06f027e0082040c06f00ce187c1e8801d00420a6438281eb076a020409d820d07f207dc0ea817b045e108c17f829d0906021c576818b090a008c04e87e711361a3c66086b90c71021e09181ef04ce021a091c1231fd50bfe1fc820d1d6a2bb475c41d587f208341ec8f3482770e4c8a4820b07f62bb48a9408180ce187c14c90fd21fe083409d8459220101be033801d00420a64040806f03aa405c3ee80e501c2008c00d80031d620b4c73841d58102067600e8299226603841e68fec810f192c33a406f80ce007487f83d31d46008c3ee806f220102060338087048e067480b8bf301010676043824700ce007401082992292116c5f783cf1d6d0486001801a810f019c30f829921fe083487e845b0275019e0908067003a008414c81d505fe00441b183c1050a06741e98e4d07da3cc491085ed1b22100c04343ed841a101c1eccaed1e710f4e010801d05320f3e0018110878303840ce8ee885ff07540908067003a008414c913d076e0bfc1e0912f079b0b4c08843c1841a101c576914085ff03847f441d58242019c106801d00420a6412380e501c24c0400d82df03aa00440e180ab229e0b4c1b7913883ab048414c83c12279048687d8067003a0a640708fe30222231c0e182b90a2244143f2910280cf00740108299227e45240908fed033a3cdc87f864901ca006c0e182d30572455c89991550c3a019a090c0e100390446072801a803b075401082992076007400d8581118e3a0c28884df0222000c1698e7f1a6640d2088cc77206a000c5e18e7f0c4a1fa200ed03b053240e40ea8021205a19241e68ef302f639fc150801d206a13f426c903d0a220924088401d87fe083417f8121207e20e400e88271c260b546859040879b40e41068a3920790e260718ee8810308341fc8081005d090e3d785dc83ab0e240109037002240ec1068243185e151c0ea9035205a0dbc0ce8ef28783192489f820d202e091c3ee87d91a8621548ce83231b66208a1dbcf3302f63aca1d2c0e31fd90e7644d88fa87273cdc0bd8eb6871b08345ea4389853240e21c3c0e11cfd0de6070903486ef3fa41bac0e1206d0dce1b0903886df192439543639e6a067489e4313847e2032179c4591fdd0b6679a8b4f229909ce3f987df05e623a20f7c3fb0416187c90681ef055a4d9c3f3426b8752006a09fcf2302f63a8a073c17d008a160446382b517762b3a06ec45b027e074a010c0211f160a640108f991f3a19047cd820d0492074c6a187dd0fb20c8c42a919d1b661c1a010c2990042006c189836301ce2fd415f820901ba160446391410a4a40f40d381f181c23fba073d1010b02231c741851106e6440c073910503e21d6427a85d281cf137c3208dcd1ba218641b7827304d60cd464186a70fca0b6415780e686e70ae41b8cfe301c240b21b7c6410c32083466087e324021a24392910309f643e21b1d14b057e43f2189c2990042006c8a48e8321fe0aa626f915304de0aa418987df234644cc27d84fd11b107c60e190f903e243ea1b0c0e11fd50466325923702990376245861f0e0a4404463826f0c9214444678bf124262a9441e85890f36023c08c80dc86ab082c75c431fa36e335a189d1f30d550bce28886371a890b2659c83c90e761f2a040cdf51a7500860c6831f027a0a640f582a1050a0b2430f82f304160d54245822f004213f49108e0f0c1a13642ac8511119e2fc421988390c8211448ef888122a6456c50283ff1a3e2d92010c48b0c3e0f442118ad716aa1be441c88430f0a480401081ef01020c4c57942f38c3e3ad475b81f11d6213f491084d90ab20bcc75c42c981ca0a8418f8299059240e4147903b0c321d641b092210bda0c1c306855908a2410481f8d6520790d863ac903b206a101c30982ff833640f42ac82fe86bb1a248a2435b8e9227321abd105104a40b21a6c64106990cee344913682a7192c3b68152863f0cec18f835485e714445d241f1841a122c30f83f903e20bcc37c431f89160c7a1aac29907510d3622c92130a22161219dc28f001a0cec150433f88b6356219ed0ff207632e48ab432f850a0034197433b850a0cbe6c883030a4a01a2190c0e31fd10c7e0a5845682a3192c3ac816523da2b8c2e0414d8c9630b4393859d0ea5052e137815123f6023c0a5814d240d054632487f110a2054490743198c822252093c641024d036630f9133041a0362154c26f0fce1fdc154415182a234fa18ac20b10c90c3e32083d8861b2b9c53b8af085330c343c0804d05324152186c299060b039480a4299995e29bc3ba8299060a3dac77c830984b641da182c29920d10c0615b907285fb190c44a42f787f60e4217ac643049a))) (q (ReplayFast.packedGroup 6 0x8f67d0842b18a6100c85b823d22ad092e013861d16d6092c3508f9b041a3dda125d09916d6083487f423d90564412114c61922ad06d67c58f9d01023dda034cd5f00d101e639888ae80d311dc26484c107d5019e19c8279045100be11e81b4804f00bc013806903e6055c0348013127a0a6c292851f08560a141d98079088e019c0fd8429023a006c60280e523ea1de480a8cdf08ad07ee2078689052602fe072903e80f30f8c910823725ad019e0348013127a019c0fd840e80d3004c49e806700d202fc03c8417087501e61b88e8309be24f4009807904961924009845b077e20dc4698ccd045f3f34070901480f33a0c26f815d00f102fe1b88649127a04042c0829b0a3e08bc21d8c9f082202fc1e283c2845f24f40808615002608bc125c15d0ebd01a674184df002624f4169815d057201a419d807980f21a247d091051e7a116c1df88310f224674429841f22b901e67cf8f3b2206116c1df88310f224674429841f22b501a615c82d3002624f4033829b0a2201a481a8f95227244dc87c86150a6101a60098285127a019c14d85250a3e144403c8fa100d210b203cc2b9002605741428e8309be18541878f3908b608bc1df8649105e440c1be83f30055019e81d915701c203947f69077057243fc8aa868905ba454a013c02f00ce009c0f9807902af0a847e04079927a009c20780790852092c0ab8447a06a0b5e072907082af004c30881570b360b5a125c403002607ee30a830f023b092c83c4079927a10ac00d80e50542405482190410c8a1a342af861523aa11441f18457206a07ec81e4027927a004c209807902ba0474080809d0ebe1854346822f0876028401380bf040a0fcc41381c3a07e03847f8411d80f224f4214840300f2047449e84290026057420981c32272111c798411d8c220472223cf9521f2111c89b442996de13fc15e8428888f36243c8919d10a6107c89a41c380f2004c0ae8413127a070c7d0842d08670894596931b040209f4176442d927a4414009815d1e7a3af420380bb16fe09348ae41c380261854187842c80f3104c49e801300f2040430a809d0d1a10cc21d80a102ba1d7c44591df0386038480a903f169e40b20e1c68d0c2a0284447919d1f9a3fc40e1826710463f8a21dc3791fcd10ce0098615061e0f0e7f781df81c240f203cc01302ba01e41f1811d07862bbc13d922080f324f403c8403033615640ef836fa2721a3489d41df80260574209836f0d1a42dc0ef8f3c86df004c0ae841321723cfc0efd34f10ae234c972407980260574209893d085601e489c90ab1e621854447919d03be44dc0cd855923aa3d9c54641df8386099c41190f880f3004c0ae8413127a10cc85b8fa11e7a116c0ef830d1d7a01e4882836f1c0a18aa219c0130c2a0c3c0ae842d83be109622d8f3880cf00bc033903b1f36073407080e51fda41dc21291331f120472212c42521fd10a6163876118c11096009815d1e6e116c8ac86451a26004c0ae8f3723a210943028b4122a63e0c33744258026057479b845b100a3adc0bf80bb06fa0fcc1dd8b7f105e08fc3c38b3303c90df65508aef0a3e1d2216bd23f09fa0f8c919837d020d0476009859b026a16fc27e841102fe0472117c45b03bf222c8d991951bf20eea0e1c013040607fc16a8205117100be01781df21ce070c47741dfa1c200bc043902301ca418474182b905a6039c26f90cf21ca436c78b86490d12077a017c02f0a52322c26c8559010e137c18382d6805f00bc87092ad21ce408c0729061010e109486d8611026a08ba212c61521d2191444591b321c60c3c6b68b0a845f13f40bf8c1f12c204762f284d8805f10ac033811d0a522b6c64584d9001a156404384df09fa06d484790e91d2a436c3228807080e10d49c8802f08a2194478b411d80ce438c95690e70c821854445888321d2423c08e90db01424394374873119ca1a8c15682b109be3f640ab91d9021608bc74a87a70d92201c5bd411da11e222c8ef86030856021c81180e50036109408e8e94884b00340ae88e708b63c5a19dc33b2271107e561845f19b20214612441d8c92440207dc0fb1db9105e7608303079e119a20ac0231b69104e3248645220d10263248eae8807100c345868922c9100e8b0868d22c50ff68af868b22b50fc61f8887d1f650fc607080e51f7d0fbe12487dd0fee074c66a86aa87db184424c43d9895a2b520bfc5e902fd0996277826485eb186417a418b8c2e062a1e9c045259d031e22f80c686cf0e5c1b343cf89de326a0f9c0e303e5044e3068112854f187c15343cd8c1e41521e0c469082500760e6801c86c7191473c41bb837628da188c60f1a210bfe1cb8b9280cf019c87f42d7a1b646ec871429da02603847e541f784a205ba0f7c0e52041078e072902883ab08246a1419d9d8226742b58c9e82ff05fc2fb4183876615ac26b85a50ac5019e858842b00ce0a7c00d413b9ec604860708f5a8203410406cc0e11fe5027682180e11fe9019e033893d21c1019e2158067001a057404e8c350b3625c47608c9a813b00340ae864921c23cdc899845b06de344c3a2406780ce3ada040c6490201019e03380810c92028479b90e12076091c009823501c2358c563827904fa3fb419c84fd06221d1a040c15d00264382033d13300ce0202043d02301c23f62040cf3721c2) (q (ReplayFast.packedGroup 6 0x103c15b80a101ea0adc28c828d04c60a6c32482b90d1a28f215cc2630c3a180c3ef8855088e194c08e429ba1ce436c870906121be4ab487486150abe2a14871428d881e0adc47580a1051a003432584a50c9207ec30e88952402207c33a428d803a1d6407283cc84c7003425280111d8238bc0068c2f00223b041e7806a849718546f04243834e427a084c559269d03d607a800c813f1de41d6403f88b62072017c6892205009e3448eba80271a247cf400d856e027c0139039004e003401786111c1e0d82006c03f0026009c0069130807f009c01f9038820b1a348a8403f804e004c01f82df22a21ea487e403f804e40e4013802f199a004c0ce90fd05be284c8a54013804e437c49e8027229e009c08490df0d8e00bc08284030026009c01f9131229245448a68eb521fa18543e784070c8e46cc44683bd1bea00aa082c027207200bc01386c70209042601390df004e00bc66686c7002600fc14d8511033a44c48a4914d22963ad487e86150f66101c015410588520d82050c0e520e9027e0138f98805f027c0848027215e027c0848105003a027c013802f229e041404f80272072028430e82df048630d48a68eb508320ac43418fea8487028428891490fca4532084c3c1021220d426e4105856e04120cec68922990416082802721be027c009819c836b21a40db41218afe01340b9409f804e0adc7cc812121be44c40da800da29e14a456d84d9001a137c75a9149013e09bc87e41b5856e009c81c90af0242437c00e91511f321a3416f87a121f9048601382b7036a43f4898893d229e004c8579039024245443468647048618548a44243912a234c0ae8f348243009c15b91491d06137c15b893d229e0d8419782b902423ad2114c2d91fd506d601382b700360adc1d441838c8e389a0bcc0e520d10486131914c820b006c01383a881f30e7c91940c58c821924885402f805e14a456d8c8b09b200042b5857709de060c208835a807f00fc00680c481b313fc18840c5900a089498d8ddf00c708041c182ed075614f4031403f801a10ca013c03f1ec600fc0138f9d0a52038464584d91eb6156426f830723763e52013c0d9007e031401381eb0eb233343088de91f423e747cf80f91f29036601f810501b104563088e0e820b19147d140d9807e031406c86111c1e048206cc0d9007e3e8c7d08f95022a3e7206cc0271be600fe01f810501b204d6324864122010366062803f0eb21844666802701b20a848209035207e03e481e40d9818a00fc3ac8611004e04d40bc832f01b105e6114840f22ba455c89c8ebd1d0611641078725080e137c882831f0f1648040bc4135818a00fc3ac8611199a009c30e82df026a32e40da800d065e0c0c0898511066a440a0dac03f018a33343ac8611004e18741468135a3224804446868922b61c9489b4069949a3eda01fc069018a009c09a85290496410c01f90350c224c4c81f903b205a1a2c5d6413580d2031401381350c1e410c820902d0d1a1874675413580d203140138413080635c46ba9043207e40f482081b50e6218743ef888b1102220c12190350c2204d473f903b0dd2083c35188cd2035090e22c8a8519ce468c40e83bb0aba156c243853909ce090a0dad043207e40f449c904080d301a40da8529061e028401a843a861f03140da841300d2009c187833d1c1e04d404e80e106e23fb47388ff104de18641079326867b06d401380c500d20c3c89d913721f21a2c675861922650c3e29481cd0c223e247d784d9227644dc30c836c85e7079c40481e8836b06d401380c500d2104c0f580a1227243e4484861d019e10ea0dac027018a01a4201837d036a44e4882861119d506d601380c500d20df4201841305be06d4308813523d60a3616f81eb0d6a0cf45e088f2836b44d450990f880d3009c034852915b6322c26c800d0ab2137c8dd91011d72454c137809e81fb1de492a4069804e03140da910501ca41f4080826f08260ed4215915d0e4a1de492a8cd9047e3cf407e806910b906d6209861d036a100c972868d04de033c04e41b585be18742098d170d424402088c689216904163ac8529020a08b2062c027018a007480a842b0222009c062801d05e6031474185d50eb1069e32486452151048e091912b0d1244b2091c68d0d1644a207ec52502ba069c0be800d07d2135414640c581fa031429493130826048c0da42f381c23f320dad035007f00fc81e41238a524c4c01a843b0a5200d407082f30869044e091903a818b03147d08fa30d1a1914013861d1eee03f47b182df019a398408981b51f2906762cd819c818b03f42098027018a42dc85c90b30c3a1a34447888b10a646cc32980a12155031607e8413004e0df4187820d01420d5c062915d057e4b92062c68d2086457c89d80c510490d5e106888d105646441ab430f861e4ba48ab430f861e009a1bec61d04510c3e81d915722b20b7c32286a121fd03f607e80271ec640ec81e9015205a186418780388543187430c9050849719043229052847b4564345915481fb08f429480fd05aa1b9207ec23d0a52009c1258f9b1f3a3ddc07e8f8a849710ac629824b05420c3e1fe82a9057e0b76881868b220d0aa685a868b21710a8630c889516d6480410692bb2131092e87f90b10552136211ec02704960b7c11e424b8856314c20180270496) (ReplayFast.packedGroup 6 0x451c134912f04e209940be84a1228205f48a184150e620f4c3e38dd5262d09c600690fb04924502134d0fb06b6450c8a0824906da43ec8a39073133e157c0d64193883e011c81b80e520e605a60be857f02ce058c06ec3810405031e25681f1001a451c87d8f971e6605a489e80dd1d66002c0638109225d031e0059141048e031c22f83ef055a1e5467891d881bb091c3238deb0176064c897845b16fe22f418180dd05c2467c200826904e2085411d8795064a22848a092250cc5064e1ad91432282191c357845f0e621e54450844882d30034257864d001a43ec7998247095a07c48a386471f2e02ec258857f1a46013421e887b225e114424182e1233e08ec3c7832323f6064c0b444b1801a0992257ceb314fa013413244ad801a0dda255cde3263223221b6c04506d912965618edf0d5d128627f849286db05f457c836c89371144328449982c621a42b1425d8afe05c45a1931d132e309a05bc25d1baa02da20ac3a7081a48ea1e6c61522f50e3e128846100bd0c862aa842683e307c415cc00d215907c600681f1225e056489f82b9064240dc0708fe901ca039c8394321a27a3e5c799830306423acc26f8e830693013c53e433f9afe0992190c64906060cfc0058eb28593120c6e18348857300343ba8265851e41ca0f8c00d228200340f8913d02b204ac3ac9143149245140a890370a4e14840708fe9050a175491082c9076507c600687750bde0c8483941d5918e105474141758eb215f4132867882b3003487d41098c920422058c42d001e02c40ba81591e4505d681681d121fa2cfc102909902ea43e422d80e50036000c75183fb25160944880417583aa0dc206fc04b21f902c6007817503e202c459f820502b20ae479880df1e710ae632481092276126489a4109867e234c26f88570212136a058c1f102ea003c855827f02b23c0c859845b202a1c941268797078a0f3402f80491d1602e41fd82b9016107c60ba80ad001e4cac13f8b3f1c62081412f81d5271e08bc1c781f1013a1d7c24cc64907de218c22f8855039e1c4463e438f8412410c779903d1f6a0fbc063845f0f2a0ab4312806109f62a620eace0f0c0a0e3a0bac1d1230245440e890af167e0814007932b03aa05d400d44958faa3032229c4dd08a6136a246d15d0d12456a217cf3d0d123cea056c42d015908d66c69100820b44d41f18eb8815b02b495e810525ca10ac6298b3f040a0df400d82350d1a0cac431915c846b003c8af8a3902b23cfa056c1050856314c00680ad215a43ec8a2913f0c2a08d41db8e0917a908d600690ad001e08645ea81591e6502b6082842b18a602b459f837d040a006c11a817b086622548fa842f09033c8c6069100885f10bc1958bd5044e3ce2217d165085e3cfa0eac32b03a902b6082842b216642e484c932b015a3c0c00d93870abe30f223ccf35048e336c5ea426d84da41c2233c3fb118e3a0c229c51109be31fa082c105001e09fc3258b0315f504160e8810508a60744629800d001e44f48a5914f21fa186c6c7446588ca45cc30a917088cb186c30b917e88a707448574105820a453a136c26d20ed113e1048238834b185c0d2818a88930924332443591a6116c9cf433f91a60cfa219c6170c36455a056d32b000602b2216c27f001e10b2217c61b17a910b63259184870b192491841d383a6169c0eb42278492089c17e4351a33a38f2056c27f0159080e1998351016d02b6007820315f60e14024800f0db202b464081fe846b09fc0078234885335b422c883110a631f220fc00b00a5106605380da882f153c36e44118d160f8a203c3f909624d121b6c4fd06da4762186c3fb0619064e0c9808a87d7210c42b8837085d0fa634490a487c70fec28e43cf88b647721e6c00306090f160729054878315fc26d84dd0a8a14b42e48448868b144426f87f8805315fc1a280288757120c2288e2c87530954711438389aa14b42e5816286fb003c0ba436d9bc60c5c6ee435b8c1a383a19ec7cf0e622a3a19ac57f17850c7e857908f063e0a6485c863f21650c7e18f90c10c9a0484620431f863e42ba01ec3ff00790c7e706908f067a42c414c83350c0642ac1fc864d06b60c7c7bb435ba1620a6419a8c6b0a222d0c82a888f233a0d6c85c433da1620a6419a8603111e467419e8f770bea1aa42cc857f0ace15cc234895520aa16840718fcd24ca0a5219ec7f3053242e4326833d20aa0d6e67c909886af27fc4dd433d8afe21ec21e848310be4dd41f04335a1721934154868d216e05940a390ab02e20f3485980731e06087c2888035068901ce32680471a6e05cc039848c865f12342798878863f012c1c8430787f20c1c635403d807a1eaa188c3ff0e3d0c3e1fc830d8722180a09cc48302710c161829054860f37d47b6408983260222181c45b0619028605083ee85bf1e6404642a188c20a8216cc61907190ae62418020854309bc30c824d12220d2431887728537120c69f423b848e08ea146c5eb0c0a2c642b884831f521cb2050c855158500461378198801b00340088adb014101a603480e101ca3f0a131c55f065630f207ac937178103365b580cd1a41028607a800d00220adc05090232072410481682a1051a05d482090430d1a0adc81c900f04c640d42af8a8520790a363ac801d202a183c81f929720790286006801102ea))))) (q (q (q (ReplayFast.packedGroup 6 0xfe40aa4217803212d4182417587c63a2a095c0191eee031c0ba90af215642643248217215604ac121c75903f640542c083c4842f42c430b82138ede0aa428a4175803242ac0638381216605d485c90990c8e0aa48588617112a1de41098e8b0016107c0cf8f03270e46c2109c019215642c4063864d02ea42e41c090b52166084c3f983ff0f56120c43d83048427070430b90b083f712f426d41f3906e210c20341a7870a069c84f41bb8916216a0d3c3850c82428a08dc1a70486191c86440ff81fe191c321916e81ff442c31f910e8083186c30b8f4e8033006400580ff00823e540dd8f9902363e2a0b5c0811f39052616d8f6a823704240f940c38eea355a05ecff50c8e3f8a051d1550d12455a050c3a520ed010607f80190016031c02091352202028409a914b091610d479c8d7f0239028625a811c808303fc00c800b018e010405080a301861f7c42a8127017a3cd46bf826a817b38fc8a440a3a1fa019487f40a1801643e4898848b01423cc46bf8446808303fc06380190016107c12f811b0292190c12480c30fbe01042ff84b509660fe405182d1147a1f4423088d314fa0efc45184df054a198c26d872f0e1e19dc22082908147107c3828679067e137c79b907724a20f4a020c00b01861f7c32182490c9a07ec051864d083e002c58180411e6d028e30b80a3009a0bea020c00b01861f7c3ca864308c2234c1c791871c7e0eec1df88a3017205ac078915907e6137c15280411fda40ec3988067096a039405e907a83f7107c3ba867909be0efc23087d0829312d428c411b896a111a062c0c52212190c8b540ff8236006407f8f9d03f63e646ab8d7f15f23b740a48f8b25b2117c3ac8581051a174a0fdc0ff003206ee005819f1aad004e0098fa08237031c00c80ff1f36185c6a88f9d02363e64320831911161e5c8fa8779113a07ec00d8d7f15f23b740a48f8b1f3e117c5ea882308fe2e2465b8e5d055e32b4030821706d61cdc0dd41fb81fe063208dc0ff096a046c7b541f39dba35fc6ab411b81fe3e7406380191f36185c6a78d5103d6107c7c58edd0292190c17e82a308fe2e243bc8213064e4d746df870681ff03fc18180190016031c08d8d7f15f207cc0fd83fd05ba0fac134cf3b0d163cfa0fdcaf9056107ce8a6868b22a240e4169836081ff0c0c00c81f300360c940728af902ae40fc0fd80ff04d10c960f98349003107ce18181a30c1a05d405fc1cb04d202fa0abc1f302ad0c0e18180190016031c1928d7f026a104c28a837a8827185c8a490ff22a63cdc1f5c48b01410dee447919d08f243f2192c01902360c0e192801b018e04d407290390606145209ac1352452452a192c019018e002c20f817502260c946d4907720d2185c17d43258226006400580c701ca115c10482fb0607185c81d42fb9b1e28748cc42159a8e075a108ce350c86191c843411b8016067a00cc303018e0064730811b04223d747ca82151f4619147ce8459182e20c48ce885311263e2c1248c7d1a72112210ac4671f16062c7cd42118032031c7ce82110c2e3e6a108c0c70606006473082fb02363e2c57c82491f4619146a78f9f25b22abc19e818b0546089c22a821504220c94194922485f704ac46382d30a22351c3f48f9a843303847b1411b80320c0c25a8f988033006406383030432122c1bd82fb226a0fec1f5879f083a1ee467f8f3908a201141fd903d01c23fbc0be849300ee137c05c8c470236022a17dc0c7003208641bd8641068a0bea1bdceb11d72019475b4219818e0c0c25a8eb5229643f410c914885f744cc10c90f8859f4534345915080332be400c411386f6441c31f910080330b3c063801909160c0c236811307fa0b7410c82fb0899044e063801909160b3c236841306060c4417d80c70032122c167846d0826122c18884c9022511b61818ea31d72092423642fb86da1292089c48b05f6044a236c4131d763afc75c8e7f0e620384738836d1c9a117c5f48ac2889b02741c3c68b03850b3e18182b19d0613d42c085d30eb107161c38e7080330c0c06382b10032133c0e282cf2296086418180c70562006426781c5059e11b48a542cf9a460974167825f04121132236c46d04ba0db41b9446d8492097c2368d23229111b61678373089b01342bf864d2612113424e885f08da255426b874b0a92150a0e2d14d009a15fc691825d0c9a11347f88f3b08a207140708564899f441c88190fd22021cc4026857f1a460974326863f089a3f8c791845112d5132687f824922a50c4630b831080330c0c75d8eb51d7e348c12e82cf1a06097c7268eb904a20062158c775118e0b4c8a68eb50a223fac15887e9229112968a984a51e6d131e1238f34898b00d43b5819a8893190c22444bda6a6168c2e944b98c92145225ac04d096319345fb41c5848e071200cc0190e622e8a257c047065f34dc0b9c32f02e510064268cef05490c0e1818e870a3241e40638f6b043241da1f7c64707c50f4e2be8a5b0cf2066c28884df1fce35cc7f643818c1a068a1bdc6470c86457a181c30303190d1624583fb1a010c0e28c80c701ca0c0c73f433f8c261d648ac4303823a039481d82198432466c2fc837b0fad0b8633c834514b509c631e83e284d31a2c51e41f18c0a383a0c9d2652465031e00690ad001a031c19f800d03e212b40638193227a) (q (ReplayFast.packedGroup 6 0x33ec141410b82a619d457184a90b9247b2016c02d003a13f41ad84d91c1e4884308805902160434088411b9c260ffc41c883d108622044299201053623ea086c5210886125c59c87cb0791042e016801d1c1e184491085750ab217bc27e84d90a220a140f8800d03d60c7c20e81a7112a22348e591d5240220ec444848308a20f241f9803b19a6430c47d8e8e820f0a6400e90ae81b722543bc91ab0646192c447889308be47544608cb68193112487e40c78c22187c67540afa4021de41f4850c814f00540cf402d822a00b2048cde30976232203ec1970c2207a463c91d8806728040f880c6805b0d6c27e800d005a02bc019807d08fe0e7c25580a7025101f6019802d015e13f40068683083205fc048802d015e00cc23f839f001a01f420e835b0552046c446883b0d06144427e85212442124c63180c907920fcc66990ac8193046c0f586f104f602cc133837b0fc501f6019802d015e13f4006868301b605fc1f5807d012302442a38291084d02461e4809109c6367203ec02d01b600cc23f839f244213f42498c6302fe02bc34185210a4e0ecc03e83c909a22814059826707e615641ad8c5301920b3c083826908be0ff2064c6830a22003408580c9111e2234445919d1076477c3558cd308a901f6016803308fe0e7c91084fd0926318c2ac80af0d0614841ad800d08a21bc413d80b304ce041c1f5807c820f314c16782dd18fa215c3bc844e80fb314c064888f1116214c8ef8c7d00f9036e01680af0d0614441ad8c53006613f400680a708060a9c06d83f313120f2206dc88f111a222c8ce883b23be334c87d899f1e6646ac22a4033805a05ec27e8003015e0d6c0068c5301b6043426c9221083a0aa42888527081622342c183c91076167c1f98cd3020e00cc0ad410d86b613f401680af18a605ec001801b001a136491085110a4e156420585830792167c1f9810d020e04b401982cb072a06cc0ad861f19a620f4421883b233a214c900888d059e10e424180b304ce33048ac868b033244820adc25f05a2267c783882d1e65042e2368255227902be0f884fd1402348c0d0847f015e031e2378a050c4d02be1cf8295031e0c5c086402d818e00b405785eb0bc617c4085836d0b064882085c1eb09fa003400a85f3000a013c0ad84da815f00b406380af06da1062057c4fd0642041c00681eb015e005400240af809e056c910402d818e314c1ad805909fa00343418511005a106c1e4872308a248842ac83eb015e4b641678bf101f311e48a340af98a6222c8ef91d500fb314c8a4820d1e6a0b64606911a805b031c01680f90d0601f405740f986b613f40ae8de3095623240be80250742375493840af818e036a03ec35b09fa1484293922114a20ecc1e4859f1ade041c2068dd5006601f2016c4fd001a00b434180db01f248841e4856b015d03e6271935f08f900b627e84d9244214842938c4307660f242b5859f009e041c0168004818f00340f580c701f2042c2f185f123f1042e6918a0106b613f419085db02160a541d38dd5008e11bc927432189fa0034190868309020f2207ccd23140213f400688792442124c00a85f1000a014c14a80f91909031e691835b00b213f4006846910f2100c153868307ce0b6c446883b091244fc10680c687cf13f423481f108de189c02983e72441031e15380c708c64502244c5111a4628040f884fd07be0f841f984830792189c14a84818dfa4882135c0e504d511a620d846907910b6e16d826a88ff0d6c27e81930bb511e6345914288eb19bc33a84cb09510f9e2e28e1f0a060f9c1e4802d020d095612a8cd288db186430f917088c700e43218f9b05b23b7222ec6190c3e444222acf0725aa3b22064c0c91116477c2404407880e3e2a224ce191f31110670c8f9c887f07a459782f31332059a204c20f07fe384c204863a886b117c40e441d8c32187c8614413a28645548b084211d7510262888d04880f187c7af43eb8c32187c89f43e9a35e49521e9c61103d22cbc11f82050ee501e631f8078878f003423a43c58e6a00621d2cb2d003102c60588018815b02b400c438f88b210fc2c2405980b23dda194c1c110aa1cc4323868b021e475c69f871b065211742448462870b1ba467280f30d4501be2ef806e87032a14785919686f7201c74542df85be34fa1b0ccd9242a0a9219fc63f0cd50c9632490988427122c8e5405980b20ae20a8c64d028e054443c85f108d226ea0a8c4ef078e26ea02cc0590856003400c831e80b301640068019064a069c19f861f04260544325875902ca144418f875d03f5084e19f801900b2003418f861f034e084a192c00d05f6069c192831f06c2429c28a876f07d10d8685b90b314921dbc85a4325834e0bec19290ae86933d642b1433f8032423a193d20103e50c9695e85148633191428a4059801a0164856415f8eb2192c2be867903f6057c9a943038ab207ea02cc0191c1a006402c800d063d044608890b680b342ac858805921650bee30f861b212d094e129851707fe4c0a0aac48b02a90b6e072821085631a2428a42af8be22b8c58f42918bc614b2135c26b0c8e190c829426ba06618fc8184217842e191420442179da2191c754412b8b8e06da063d117018e3c9c88992f10929031e88a86152221006600c8217215e04ac7bb80c72162019485941558c2e) (ReplayFast.packedGroup 6 0x22543bc83b70792156411f8d3f075a072419e4015805a01e400a8057088d01e60f580d9001a005404a802d00f20b248a18eb3228e40dc8a08ad70d163784072913d02e241ca164c605059203241fe823d03e648041af81a7059d0d7e1fd804b05ee127c1ce42c987c622343018eb71076211a03cc1eb01b2003404a80792286451c81b90fb0f9e1a2c301889d01ca21548399141001a43ec8a38731054a3ccc19383b7075215648c4913c80f307ac06c809506be01e416780c9046b0ff40d3c45914da20bc418883b10a623a4722843680f3069c193835f03d6036404a888f11260f8c75d8ebf1d723ad403c8459047e20741e48e86834f02541af88950c06223c3bc87df11260b2411a81a71d7e3ae4726836323c5069e1fd81a6846b08d475143a98afe0eda1afc015009600141a5c64d17cd069e6c68b0f1e7101c631e887b087a120c2288be280af15fc2fa4015801a0fac00a860f001a0254016811300e2069c02b834b21f644fc4cf87c11d650d2e1a5889507c61de47518e8700223afa0d3c00d1cc23e5c96c83e280e344ec89b868b034d015e00a8171012a044c307800d005a07ac02b83e9076e156420e826f00e244fc7599141085244f2038c0710a2a0f8c75a405782260034062805706970b74137807080af180c3ef805709160b2675a914b109a3cd202bc2c9232a0ea46738056859344c489e83a91d69033e2658672802b00340168015019e187c89740cf802a025401681eb21f244ec7ca89090c8e033c1a59136802b00341f58015001a0254164835f133e3acc8a38f97227e083c323832086bf0b240f580d9012a0d7c7308fa325b20fba1afc1eb01b20254137807102263862038c23d00e20322165c6471c310b2604a8ea30226025416581d989fe2bac96d819b059207641af8b268597003487d809505ba0f8a138c27105ed029e006842480bb02541db8559150a1924220401580ba05740f5800d002901760f580d9027a003404a80e9014e044462980bb00ba10140f580d9012a0b2c96c8f9b079e3b72165c1eb01b202542458e19059609a2088c00d07d5017616e800d00ba106c0884425802a057220ecc5321fa0b7487d82131cbe36347c94405a286451c7cb834b8d163862064cebb0d163afa05dc09518a60b3c064405d9b9a0b747c68f271bae445c753845b017647548ca88950c06156c2ae84870f2e1f7c8cf805d161e0d2c202817682230b7472f81111c95106e1fd80370c06122c3ef8b0f1db50bce16382f30591029e00680a6883344ec89a8505226d10362f085c323d9102e8b18f9f002241ea17ad15b1e763e7c17a915487d30e841cf82c104b238ea1f3ceaf0c7e3ab21e8c64908b61e349a743c9876e21742ac8866876f05f4022934b159d0c9e160825903d10c8613787ba850b0cac2af8bc48223122c572409582be0252062d0fb227e3ccc7cb82a12281025604a87590c1e0314142832100a2003430281eb21f6450c89e8689228a0c0c1db8110860700348a0913f060610a2190c285012a1d6430780c5053f003479990fb2282450c89e82870d12099c8a281fb045a054c2908442850b0254016811b801a44ba038c32700e1025614280950792046c3ac860f018a0c841f3829f1d06231c073874d09be144475c845906f50c86190802702f6004c032848c804f009c75e432187f218142ff8601003e00dc0f9915d0906480432a839c853f0f2406287590236025414283d10c1e18142ff860103d60f9c14f817b02210a7e1fc8eb908b201949018e610906010c3e58ce31632134c0a98d7d05020cc40a64285812a014408d80c5053e41dc0738467072502561e4811b0eb2183c0628601050a0e9c30085ff031e0fe43ab842f1dba480c2418ce31632479c04a84d3040a083c9908e4c850b1d64062860f050a046c1e48f3722aa454c87f82870d12161413391570a42149c19043c98eb2183c062819d22920f2408d87590c1e18148a783e902f60f9c75a43e987a207ac08843e7841e02521e4c7590c1e03140ce811b0eb2452430782efa29e3cd48a5821f0a2208b208dc7590c1e00b489b80c50d120f9c1e482ef0eb2183c0169139005a43e402883d10c0a07ac0fd8111045a156409f851102350f9e0169132879300b40e687590c1e0a1417781299f5e41647b3913921f209340fd822d025215d429082670643054c1d9401f87f20c8400f86d315f90e9e22d83f9043a39148e3419189be3a0c83440c5850a03142be819b0ba60644062437b97b234ea1b6cd7321fd0c861938bc0818b0314006802d225e44f489f84b722810316062861f005a0c8409a83e30a2a0d6c028829b1c7211647ce817b02090d6e30f818f1c72345c8a94321818a187c09a81e5860e4522088c1110215031630f87590c0a073401680c5111a20ec8c8888905de145487c8faf1f1207947ca42ef805a44c2143c28719b10b2e22d92bf1c5a3ada164c4ff10e90a6e1c98f9a8523116c7b083a28507116471c427b856e44fa12fc2b7026909567c581272201079606d803d027d06ce87c8faf1f2a416417a9132834f07ac4848eb1086244ca0ccd0f90c863eba0c7c4590849056e12b81e4825b07d4544412985921f6a04ac3f90c3e025416a86e50dbe144437387eb1a75025630f8c73012a1f84288888105dd0446478814d156a0dfc022817d1956))) (q (ReplayFast.packedGroup 6 0x187c0b94283849a213420088310e1e0d42140c3f90c3e116460b80f5105e0b5441d8889081109c622f888b111e475444e919d06c509b6398838484c310347ac42558d161cc431f8c8e8457139c3458b78843f191c195868b2331083e323841083b73cbc3458f2c807700ec11583b2833b135420b850e83330a042538672816b3ffc006861f0c3203848254021804202d2038c335049d008601081cd033201c4308860f00f200340af842308f63ebc82c90f922662b5c898824d08be083c5db81db16a5066600680710c2200840e68faf033244bc87c91330f660504210883b11120b54204913880e31d640388021002a067421d821f1fc6093c06f421f8226005410f824f02920f4c1669371040a1dcc1908a1d049a3c1210fc04b043e055a127c04d043f28042bf843f059a1fb41f68166833b00540ce8370842f450479985e7228d0676038819c818f45348a180c71f3d067600a81c3033a0dca0dacef920f2179c83f419d813a1d7c2f383c2826f083c09b407195f201c20b6c64d16dd01c601080150875008600a80710c1e00840ce800d1d4639347388ebb1d723adc75984e7049a11841bd816d0a22231c743419d804201c43078015042e00340ce8ee91e66119c3b8419d876a2b5c300821f08a606d42338559238e02840ce82ee843f180414f8caf0189085e006802100e20ed456b860f002a07a40af813483d3180c1f187df228621247f4402180e2183c00a80211d7e03247268e711d763ae404ac4e7067d0086038860f0c0a0054006811300420b747f1809521f500861da8ad7022607a41fe8403047a09a41268911041e11842c9877304ce2bc407a867725b220bc16a8671107622242048483093e008489e41e987c60dda0f2c01506ed01c60388173802a12b2038c0b500e200540b981e50c023cd40d38f3883cb0fec774810f0ee1072600a8156836b0fec2be845282e70fec0388601002a05cc2298559238e0dca0b9c3fb002a114c2bf8156821f15fc22940718eb201c205ec77501bd01c600a8071017a393410b8ea31ce23ad422d8eb90cd60bf412680f10f2e018205ec07118a60f8a038c071016b00540e24071816a005408780710c8e02f4071907e821f02d4087801501b2012c70c8148821f013406c40b59e463a8c00a80b500e229ea06fc0e320d102d605a910081b309c430140b5a566213204ac0b5220500f6887868b22190056088809503b200b401e801500f344ec3459136802b00f4006802d225e00f400a8095005a01e407f80d902f6037a06cc02d00f200f404a81cd2276036400a40df9f2a40d428a913102e20b5a06ccf311f5e43e40d984a30006246a03cc02d007a43e4016803d00f244c404a913b0c8a005470c8f950006111a03cc02d007a00540d08f95012a44ec16590f8807b00540068095007a183c03c83fd047a03e4201860501b209a40bd92d900ca12bc16740d987f2180410f851109ba15648e382cf02e202fa03cc03d002a003404a8079228e450489f863f0fa6467406c817b1f2e00348a3863f21f609bc907899f02e20e0489e40d9807a02540068079228e450431f8891112e183c8a1913f0fa6487444981c10fbe1cc46f68deb01d20734799866b08c20eec26f8aaf0cbe136c127862d0c621564352810f05662daa03cc03d0c1e005404a8113112a1de403c817b01b205cc28a80df21fa4544008907482e73e647ce82831f35037e28a90fd229249b424d8e3881b305ec089888f243a22543bc860502e200fc06c8f6b1f163e8c6a88d4f1f3a3e6c7b1832b0e5231ac71c810f0a260f6206cc047111a20ec44a87792402003401680d924da08fc06f8173036a00448b28cb9208506d6136907c81bf011c2358da081b3011c81690ff065e07a203cc03d012a044c4478893112a00541ad80d9034201e206ccf35036a43f203cc7790c1e02540b8803f0a32098402ecf3f1dba004477c403d802a003404a803d02f601e419380d900ba4b6416780f901770b74137848b0176052c0e540bb876e156416f86b701720c4a02ec095002a00f406c8c5302f600340e48095002a00f406c8c530c06215402e807902f602ec12a8e191ed63e8c5c08f9c80bb025400a803d01b2314c3018855064e01e40bd80bb00ba095206cc03d0696014a01fc40b220500f606c82f3012a02fc06c82f3007a025400a800901be0684629807f002e223c01f889303ca098651e831d0239079679f8f391e6a2e0406a41b58c0621543ef829103c900fe8b1914d1e7600fc83d40dfa20e3c8c834803f01bd00f606c82f3012a02fc06c803d036907a6881883f220906d628c8e191aad036617981b5002a000c06c809501760b7413492d904de0a1c1fe41b5812a03646298015000600340da81c99f2e386487d41b5802a000c06c82f30176025462986030fbe21540da8f8b05223b720dac60310aa33ac59e8f0e81b3025400a800301b20e641ca802d04c207a4026857f001a0f0426d810306910366026857f036a015203cc32703362c9c27f82c70d8500560888015007b02540894015801a025401681cd03d6036403c90f9225e3ac489d91370d1600543028f890f9e22544468881240220ec01e4015805a07ac06c8079226e025489d868b21f244d43e7888f0e62227490e8015226232dc7988327039241c4498855f021d0726345860310aa) (q (ReplayFast.packedGroup 6 0xc7a054c04b02a1008600a8021003a42ac04ec64b0eb205940fd822d09aa0432010c02102f6008404e80a9002a02bc89a90ab1d6224c418a40af887605f425040a982f6005489a912f215601e4758861f04160a8a04ecaf9004205ec04a809d005a02541f5889523ea0ddc1b981d30492454c0c58eb8813b00b42ff83fd0192092410592d526661f5c1bb82d510762224204823c812b00b4038c015045d00ee1ff81a4804300540108af9226244bc7989135227642ac30f8f6704c609c400d80031d62082c432870f039d00860109131225e3cc489a913b00f200ea010c02d03be1d7c0108071048e0dcc1bb809d0386187c0b7835517a901c600a90b9215a42bc859803b8c3e09c2010c75f002a17fc15483fd059e091c22f809d155e070a00fc74b1a9639aa00ac03b02da044400f80151fde0254010800d002a007c7f48fe708b23fb40328f5b02f639c407a82810155008600a801f012a3f9c07c80151fde01c4774401f801a044400f8ccd0075007e0f2801f0152314c010817b015e3e2c0aa90fe815f00ec30f860f01c23d8c0578082803f02a462980e10c3e39fc81d903d07c60a0400f9040815302541bc40838916210c42b80f7119d00860f281110c3e025401d860f00420a1c07180a922022a3483c80031f3a122c041826f040a32d43ed40a9802a055c04a8f67050e187c01081350c3e000c10c82b30916484c87c8ce71bea071a04acaf9007501c67f68641074d00ee00680a9007600547f1403b8152117405490fb007619340548071008e1fec87c8a6f05ba044c18790fe80e302a401d80bd01523c8c881803b05ba441c04a80150c2201c406f40a9807602a430f861904f502a605a803b002a02a47f78ff10c86031400a86111fce003453781711fd23fd4107868b066e39c48cb81a107ad02a605a803b023e02a40068a6f02e2044c06d888b2366038c839907b1b8e41da054c03b0c22181400a80a9191a136c26e84711b69047e05a803b0042068408f80c50c02044c12f864305ea45048a984e71ae6144452d40c5816a008401d81a1023e00540068171018a04dc28e83f9014104de0af826925b20ff4150823c823f184401d81cd0366057c03c40f9801a3fa2069c0231b89031e74380571eb902d60d1803a815315642bf857d1262106201dc0d302e600ec088408d8c92223c429888d23f6084c5b6848b1e1e023404784510172053c08f9291201d00ee05a80a9007605ec308800d0c920054063888b236604dc25c9143225e3fa465d9140818f05ec3088015018e07540e4403b815202d401d8649002a03e4675888b236605ec09bcf951eb63e7c65d8f9c81f300ec3ac80c7801a03e403c83fd018e05ec96c40c780ca08f201dd0bb0c9204dc448889719d6005c0068051002a05ec14d80c71eb63e747d18731070a00ec7d04137880600ee4b3806b04c213bc01d40a9815204dc308800d0c9200540a08ad7036a07a47f381c1225d06d6308800d036a0c0c89741b58c22003456b8015036a04f407180a100d23fbc0e5c4290ab2114a0dac611002a10ec23380a105260a0483c4141801a3ae47598eb1071e3ada09bc6110c92003400a8137036a03840828ad703d240d2054c759015200540a08fec8383180c3ef80e1206a363470b915a820b3ae475f8ebb020a3ac20dac015001a03241fe8079034e0dda0a0c0a901c240ea06dc0e3039502a605480da826f3fbc7f48ff51ce23fc47f3868b1b19036e00680150c923fbc7f48ff51ce23fc40e0868b0f9e050409b87f311020b542048ff2815302a4006864901b645048a19147225e041622c822a81b7003417880150c9206d4301888d0fe61f7c9a28511020a036c209842110923ac2082c6490c061fcc1ee84851122235436384dd0a3a04146ad85592276379489b852f065106d620180c907fa0a0403c40a9801a19240da80a90d8e100c448888d112e10842098eb904da3afa0dac00d06e902a60548015020202d432481b500d613bc30187f304c20f1c23983cb07e64d1428891ec836b0054345809c822300541b940dba2c2371c89c40b5822202d4069c01506e102d600a8373036a005405a8135050e034c30187df10aa036c7f386531fdd036e30187df01b644d4546918d22b5034e010800d050e00540698fe91fde0acc7ad81df8006055a069c021001a04d40da8287016a077c00a80e301c2034c1bb412986ba450a069c1cd0566034c1268f670eb204a41d3903a825341c4146812881a71b1c069800300250a1e00a875e836b42ec05ac173050e02d46298015058e085c0da82dd1fc6440c8838095a202025487c42c79e6a45447f582cf2262453404a914a836b00540068217058e3fd48a3916322be0acc0718fa3000606d2163c015042e0b1c22d838704e22de48ad84e71fdd0b1e03c829f84e244d210bcee91e7e3cec79c8f311ece08aa05ac0b5001a117410b800d05ba184462990fd21f63c8c8839101080e10d40019068842f003422e8020816b0a1c0068015042e186430f80b4842f0034629829f227a085c8a1429f801a00541638895111a1de444482c900060dcc0e1829f036a038c7fa84351fdd0b263088e191dba112406384410bce3e8a163c01504d20b3c1fe82b325b2000c0e5826314890ace245867a853f3cfc79b8f3b1e6a3ce477c8445243e1df2143c02102e7) (ReplayFast.packedGroup 6 0x131481c408381c6052405a8fea80eb00c400b807100ea08fc12483c3006a066c0be885d101a07743784075807e00c400b802100e201d427f88c9055a0e6c0eb91f503e63e6a03ac3730106187c03a80fd1f39020e22c80c517a63e6a03ad14b01063e7201fc031002e00840388095003a00fc01a819b0172170c0bd85fb0b0500fe01f808f013d00fe0bd81c4806300840388017006201d40cd857f007e1f440cd857f013203940c6825b207502661848f6a807f007402580090fa2091c01f809f1d7d00fe0258009007e0a0c08e407582ae01c40108017096a00c201fce7f01ca3a1a018c691006203a40cd855900ea00fc04c8f9904b6452203ac03103361564074869100ea091c04c903901ca41d40018eb5013f09cc9cc4099848e471c1e8924b27220fdc2c88341028a022643684ea80eb3cd41048f3908b2069c5e98392807f187c79a8edd04de020c104809e806300c47f58ee908b6091c5e98fec80631d7c01887dd0fbe21540708291207100c6123901703ae452422d80bd01e62ee200bc02100e2007430f803100ea180c44591df002e00fc04c80890073187c0508d5700720472050c04702fa15fc24c4089808e068473f80e502d23a1a01fc0710c3e008403a8031007e0224047c249078500fe00b861f003a00fa046c61f01b100fe023817b01b23afc75d8e711a323ae200bc61f002e0234047888f233a007401f805d048e49b47d1821f1ed5023e30f888b23be023c12381d7055a193421e84510e2d023e30f8edd041249b2046c04b00fe187c301801d076a002406c8ebf1d763934123821f0c9a031c1c840178c3e005c10480899116477c9368214802f187c0508017003a01fc02b888b23be223c8ce8089048e08ec0eb892314bd022677480e301a901d6018802100e200742018075011a022405f80470afe05f41a44089803a022405f408d803a0ed4046808f019a036a047c01d0112036a046cff50d163fc2044c10f02f60fec064407580e20074018802104d2091c044807525b249541cd87ef055a1c5c23083fc80eb0074025800901520322018c02100e2007430f80310c06222c8ef808d011e02ec8a880111f32010c00480991d69004630f888f233a004483a804500e902ee01080710062187c00e801501a6006c05a80ba81a70084038808d0c3e00c4047801d008a01d405dc0bb02d63e8a05dc02100e2023430f80311116477c301808f013200740bd8ebf01023ae2047c61f1116477c447919d003a023c8a88f35048e49b496a877d1f323ad40019074811f03a430f801d011e017c79f80811e71023601080710c3e00c40468feb229a0ee48a5408d804200c403880bb0c3e22348c8888f233a034c09d826f24da483c95d823f0119034e010861f02f60f8c01080710c3e00741da81051ce102ee30f888b23be08a405d808f8c3e22348c8888f233a180c42a879d0fe609bc936848b04261be4787920f2576143441182450482023c2c485b507ee0fd41b482f91a52349441440bb8c3e222c8ef86030f2a02ec05e805e8177187c00e83b5042d00c60108071003a0b3c04480df019202fc00e840301a609a4022817d00060d2496c85590aee09bc05d8031072a0c8c0db869a81bf007411a40d3803a091c22d8bef0192000c1fe82b325b102d6245814a811301c400e844c80e301c430f801500420c1402c800302e901c600a83050042022405a8071002a016405cc17d0006128205ac01500b20aa414c90af02f63a2c0d390b2811300540f5808908560c7a044c021002a3c0c04490af08b601c4182801500b200d40018511016a3a2a044c01504860aa203ac17d0c3e223c8ce86030f3a09bc936920f047e0c8c03a869b01720222066c57f01a502a6105804b002a0a6430f864d0d520bdc22887dd17de31bc12480a88197025c068897702c5026610583fb022e230a02fc61f1116477c447919d0c0621543ca824717aa2b9422d805f00c24d3c11d92d503ae081c24280cb028a162c1a3809902ed0316137848b0e8502f6123845b00c203bc0eb40b594da4b7c4744021802a008402c80b51f2a44bc89a861f0556083489940b5816a00b41bb40b5802a008402c861f017a02d401c802d078502f605a8021002a016457c801d07fa0afc11e40b5804202be016813a8157011c05e40a99ea61a2c7a8402988de011c1ab4021804200a41538af901520054855801d06de0254899838d1e6102a600a90ab003a0dbc8988015215602a409f820b054644d2054c0152156007414f913a812b193424f8d37163d00a60108015054e00a489c833b215622548fa92010ef2025409f820b104a40d204ac01521560074123823b25aa24c40018eb08053008404a81a1005216640168015053202a2014c015005a00a42fa40a1912a47d4050824725aa340c0eb40a1802a393429588c2812b008404a801d080600b400a80ab000605ec00d838905b20282055c021012a007420182a7112a47d4446802d019a104c05580e116e6083481d40a988060a9c0e2820b17aa1d7a010c0af004202a40258015053242ac21d819b001215fc75889310416219489a40af8042012c0048021009602bc05a80bd8c9a0cba05ac0210152005414c912f227642ac89b8eb11fce187c3e7820b17a102be01080a9002a0a64057912f00f23ac4798861f026502be00a842b03d6)))) (q (q (ReplayFast.packedGroup 6 0x2600a80092131032e3f98098816f44fc8a18f33228a44bc89e82f10d12185405b40bd801e006205bc45b012102ce00a8086815f3cf407b8f3680bf017c169808680bf10ac1f8811500bd029e57c80a701d2005c1f840a795f23e04245842b21ca003405782d309fa07c491084d9022a1564288801b014e02f406f88510c2e47ec87a810b04ce4d0481340af95f243947c080a71fc23f7430b8759045a07ec288855901bd029e30d811e814b045404340a19fb202c47f44097802243f203fc0e1204901de04e803e80df004486e4039a3ea0312012c17d008a00943ba857f01422b3c0b1800301b90096022817d02ba01fc27c84f3004a01bc03b809703560ecc26581a9014a49c400184ff02fa029c12b82bb19a200e4302866e814f105405b4097808a05f40ae807f09f213cc012806f00ee000c34d82b502c608dc059837f040501be02280ca804b01fc27984f902ba05f402280e700de025c0538077004a035c66883b306b215dc1db40a780fe13e427e809701ce11dc05384c1019d029e053869b06a60dfc19940a79af2178c23b4097808a01fc27984f9001a05f405783b30aee3d641c184dc80df029c0228a7d01ce01fc27f84f309f213f40be806f0766025c057c80d099a217204bc01902fa011412c8097072e2c6c13e8b8f247501fe4648de3062e05740be8045015e203442e807f099a058c37e84d8815f02bc0be8492815f3a0c4648359076e15ac2bb8de302ba00340be804502f60094097807707661cec265809706ce19ca04bc333015d01fe0be8045101a01fc04b8dd924660e648f2407f808a20340128004802f160403f4011802e0042004c017001104d600b82128267005c119412d802e0e9a095c01704e1047e00b82b0806f005c01b411d802e0c3208cc0170621045e00b85148227005c1a24111802e36f2087c01703d9043600b8e38820f005c28e4105802e471a07fc0170cd503f600b859281f7005c1d840f9802e466207bc017104d03d600b924081bf005c5f840db802e477206cc01718d5035600b8bc681a7005c5bc40cd802e4752063c0172445031600b88948187005c44540c1802e223a05fc0170cc502f600b84388177005c11c40b9802e0f8a05ac017049a49041df88310f224674612919f047246ac0608b6106d62fea057c16702560582054c00b044a142490d409f802e185c1294099802e180a048c0172569023e00b888c8107023c009800d1f2e39847ca8d8d01064b62047cd5701220264047813a81330244215813b0127065c27e817f0ff9024600c80af1f01023e27e80908107004c0ec813a80bb2be4691825d049d004e0068f970186017400c864b16de020c0478f9b07f2004c1168511268a20e48d98d071041023e7cd8083011b185c024408380ba00643ac86110106160474f40838042006203fc64b03f6051a02ec03f1f01012600b8306807f005400e805880730c5c18d81e6802f005c00a81350532017200bc03f026a074400c8039026a012403f863d010603fc00b82da810704d40e880190c7a2dbc3ac857d03f501fe03f8643026a0adc8a0407f822604d43ba851880eb006403a807f021609e40418019044604b2041c07500fe02041cf82e5029a080419886350ea616049a940819512095c0f08a9f20ad01fe30782bd0586056a03ac39904fa40740a9928280e3438c1288f1680bf06bc00d404980920054089801d064a012400a81070225017631e826b02420842024c03f026a012402e800b033e0b6a02ec04907ce191c76a404980923a8c3218eb8809304d401f805d0032002c112931b040229f402983a5012601242728a5a80bb04d40e8803e8093201498d827d0c1e019c160921b06a6046201fc03f009219248784049807e190c323804921ee1dd48324049807e190c0f1403f807e18f4023c1ef0242417a01fd0d30c82435a01cc611034500c6071906680431d6430781fa802f17f421e83ab10f500460068009801200440d1817104c90026008913d07d6004400b801d228e00840048081228100260088017003a451c3459143001200c489e40098022005c0048f97003a451c34691450d16450c1378021002240dc1bb80e509fe00d40cd90730a42149c2ac856b076600e47998de311920ab46e4839b01ae0c4a01cc3a32386208a004c011002e00748a3868b22860024018d03706ee03940cd857f20e500260088017003a451c3459143227a0024799903706ee039405c9072801300840088017003a451c3459143048e116c142907300920ddc0cd80090ab23acc1d18ae925a9005e00880152159004630f802100e2005c0088031007e011c01c8156808f180c3f9857f09b6137426f851116f201d41f0403f8c3e223c8ce801d0a3a0fe425a805d048e49b47cd40318042004400b804b011a187c28e83f900960ba2008c61f004201c400b801d006200fc02382491f3a14548a8801106e5011e30188550fbe49b47cc86531f3900fe30f803f24da1454263403f81f63e62018c02100e2187c00b860310aa1f7c1f1803102f63ad43298eb8806301fc00a80310036038c104861f111e467400e91990efa3c1402f91508063000c30f83e300fe07147268eb501d2017a00bc031002e01c401f8047003a01cc95480e52571011e02384b080eb114409c403f807e005c30f801500ea006c0728083031a) (q (ReplayFast.packedGroup 6 0x15fc2b3864d015a02242018001001603d42bc84f3029601a4219811c81eb19342258935163d03ce32686750cde124494140f18c9a0bb433a866f03fa12446e940ed815a32cc8e8808906fa03b45308225078a080427286c481df451c8a29143228244fc79986150bcd03b61be80ad011203ae201809b813605c2063c00d055d02fe880910704aa440a05ec43300c1026e080800d02820dda045cd67091e19cc2618c90811305b401a4085879a45da03dcadf0032235c6d6833880bb440487c80891e4500ce0b8805d0066055a030c117010500be0179104809b0224026818d00f6185c04584e109ce018466c80852355018612684610fee1fbc3ca889d184a018415280bf16c21ce4555408580f6185c044824d009a11840c6836b01361e443ca883111420eec15280bf07ea1cc439c828b010a1a0204dc36b04ce013403d808b09ce138430b861f01120934230818d184a0184144834102ee1ef43e187ff194609d45b088db017e22841c580bd0182437c25a809a81834c6c05840bd9d6a12d4743408b8c2e0224126804d08c206341df80f510621e448ce8893184a018466c91ab054a2d841a7836b0e6202160cd88a680f70224126804d08c20634557807b03d602f404583bf01ea20c43c8919d112630940308cd923560a94144834f06d60cb440b8801194609d425f8085257e329a045c24d08c21a5c27084e706c20a9445088a30f2a1de403091ab0682022a05ec089049a11840268aaf031a0bf407c80ff01aa1e5c3bc84e109ce1ce40308cd9011705dc1b5881880f702241268461009a2abc0c6801121d2026c2c08089011601340c6824d08c22abc0088db91b7601ec05e802121d1022e044804d031a022c04dc01120c1022e1268461155e0044874877521bd02260268691031a02242ac808b0136118406691bb03220b7204dc089031a026a045c61721fd022626d84df09ba14441b6404d80b6440c04584f709e2016c0c680c107f241ac0b5808922321374026864d0f0503060b5805b031a030488c84b520d50306230805b0c2e04340c680b588a6026e834857f21f9022e02d8461031a022c26d84d90ab21444082821d0111022e02d910307f2063426d810920d5022688c857f20d5016e230824d00b6022448b806107f60fdc1fa83f90f1e1e4c3c8879523f61fdc4508cd923560a9405f80c706860dac2c7828b0d02229c45888b3115222ac65187ff101621ac95792c924d213ac39e870f01f6004406086eb04ea0f54079814701c203b410d82e30616203c0dc81bf0115022602d8461031a026c15288a111461f7c3bc83bb23560fdc1a080888137026c078818681370d3c126846101d6309404d80b501f903ae1a784610f2220c4075409b869e118404d80eb877602d61fb808981e21644044409b869e16442308831233a46ac38780db16c222c43e280f102ed016e1268461031a0efc07a882f106220dc3ef883b0f22467444991f5184a016c0308cd923560a9414b84bf069e165c1b58197032a1c3c00880db16c202d491288a7116222cc455809b10161f149579269010a05dc07080ef01d60b8c6f3821b0f5a1bac29a853f07b506561a781948337204c1964197869e03ec0cac81b04610636096818d147504b6072812d02be40e2096c12d2075063622b832b01ca40f48d587f70fbe38fc81d410f87fe043a03fc00d00fd062e04f903483070734058800d02ff028447740e7805a187c00891071fc63a8c881820b01cd05f6707837682eb029484741738bc636720b8c00d027d05ae215803482d31a24873411d823a3a1c75181831d7d04be2f48583025d059e039803480c708940058a7d00c64c6a0b2c00b044a4c6c1008b711af5058e0ca8b048127430c308916680fb00940494033940213f403e803309760a520a9d0df195e43a20a7c61522d2332476641098afe00d2043c15320e101b60068cf6806b01b40a78163001a00d40438155215a02c405ec011211d021e01a8af9001a08bc1bb80150c1e021c402810901c210ec1e181c5017a3fb2084caf9206a00341bb83c32076071405ec3e507fe072a01ac00d039a00d41bb80b10022021a01ac1cd15f20034008803521b602c48974035802200d4288802501d2073400680bd0162028422d821d21c102f60e6800d00de3ccc05e810882c7053c0368af906e2009487c80350a22003487d8f2308b6087487f4161801a43ec30f8459069a3e2c0bd8ea3173606f20a7d0fd029e004486f414f829e0034058913c829f05541b9406d829e01b20aac60f0eb207620a7c60f029d054e89d913504c63cc20a7c75903b2055a036c06d0032053a037c00d00de43ea036c00d029e2cfc13f80b1015a0814036899f057202c400690fb10ca45020a7c01b01a7039406e406d80da1d640a98b1914ba0ecc2908e36811f023c41d887b087a15fc241845107c23474069414b801a0a3c1804149801a3e5a01cc039253d039e34580e6828f094407980f103ae474c8c341458c2e045a080c1010c3612b20a0c117027504fe81c8eb52292453c8a6809f227904e627c8e6b0b3e124a041c0831f39028678b8025014104de74a8e2121c104ce00690dc825f17a426d84dd09e636d208fd0670c360adc831405d82e20172085c617026503de00a90de81cf2f4406140af815e3cea06ed023002240b2067c00d206d) (ReplayFast.packedGroup 6 0x2e0038001004e004c0b38019003e200c13082e505ce005c0ad937103c20e8401586051b3202040104007804e007c1728001271e004c0b3801904c20b9c007800d001629844028225083e193c0038605010204ba000c027003e0b9417380190026000405482c100cd000601380130156059c00c801f1006098417282e7001e00340c985fb0dae490c46b8339029a056c0f0827923a2160c302800109b6040c23a8d4c803f0064013801302ce0ebc020801f0446088417f833903261b5a00fc0270026059c00c83af008204542fd80ab001a2d14007812503fa099c13e82791602181403a8e8105a2007c2c1803701e6136c03d84df05760ef40f08831047e467405d85188083003c0ab402180264e0c01084dc8057004c2f581890c4637f2010c0270026059c9c19362801f009c0098167004a35fc00784d90042006402082ff0092005c3718a590d662cbc6ad401785ca200c94a400f804e2e7c0098521005615ac1d9801715be09fc007849701a21c3200bc02b09aa14440098025001a00645258377004e004c0b3802500b612d400b804f00aa011421d405b802635fc0138167002e00347598eb71d6203240464055859e042c8a4404f87fa042c8a94045804e004c0b3811308b24b6406d8f9a808301141d082590081012600c80450446088446b8257008306046ec402b804e2e7c0098167002e011401082ff036e0152010d32b0027004c1be8013085a009c0e8803504c200842888a468043004c13f80210182009c0e8803504c210b401585830272055a015c01304fe008406081d1085a010402e80490056003474084530216161a024c087226101060098b3f004202c4216802703a200d4130827f0c2201ac1be925901161372010c01303a200340ac91411e6644f4216914704c60df48394013801a00640448041002e099402480131e6e01348a9401380920064020802702be022400b864b018e47b428880210ab2004c30b80df0fa204b483a40498032022402080170eb21844223404180320224020804900ba013c03c8f95226a3cc48998617028a128c89884b51261013e02080190112013c1fe808d22a5013e020801901120134134808d1e6d01260208019011218440d1804f00920b7487f8f8b028a43f2027c0190c22068c04483fd22a63e740a2914a809300643088e0f14c201043af80190c22068c70781c5027606ec1b9404180320034020861102f901060069141228e006404491430e623ccc0ac8041225e4c6c1338360808300348a38f3321f63acc8a19141029244bc230873111b62bd41524037a06a41c44988f95227644d4584913680673c8c0269100805739340268eb8804f02b4044800d00661d643088027006e00ac0278e8108660124020809105c202e40c78eb4809300cc3ac80ad0112184401580371d6244dc899818b2271010602d804d1e9e0104024405b811a460a027c02f085e013c344915b00b644da027d15d009a44e2015c037015a02240068129005500de01380ca805700cc3ac8027006e00ac05686110236022400680b701321f7c006867909be3a041de402b804e02b401987590c2202240e6800d08ca0214472867914b6137c288802b029e45d47a492c5012500ae4178e81228a00ac89f4037804e02b401987590c220224006842b016d009e05680330eb21844044800d14de013c0b88e81004e44bc8a29143228244fc344824a804f00cc53780ad0eb24cac0098089009e05c430884330916018401380a3006e40d489c809f226d013e03180ac806702b4019806302c900ce02780ad001a00cc13f800f04ee2bec26e84db02e6151494181990a5900ce0568089009e100c0068033228e45148a19141227e1ba439886150186220c16286a2806702b4044804f080610cc03081710c9a00cc75e91570232120c43d840e8067100c2198099006601a475d9163021e40fa019c7f3001a40ec75b8cc300662b5a034c4030866030c44180990dd201a473f903d2086042c3988d6a80d31fcc0068cc300660bc2027c0ad0112100c2ac8069009e003c005817100fa10cc09a808280fb02b40448069009e003c005817100fa003406780e520e603840128fe880fb100c00680bd01de43ea027c09b00d202b400280eb00fa03b407a804f04fe2bea03ec0af01d600140348559015a0224201800d02ca2bec09f827f009e01f405b8433019a04d407840af81d6001404d8069015a0224201800d072a0e5c581827d190a07c40b281ff2476136474080b7027e081415684df0866041c05780bf227604ac89a40eb815a4744034815d00c603ac2fd85830bc617149418e2f0ce609f458040eb815a02240348063265603aa07ac08904fa07fc26c8c8924b219cc6b38d8681e70964160818506c9026e034800d01e6026c0ae88ec813702b4079932b00d20224201800d001623b4012809a81e701a405684d51496032c04485110ab2100c006817111da02dc21980cd01be0df4078cf671289032e0b280ac80d302b4034841f02c901a603480ad09aa292c288857f0ae6003421181d1015a02242018e81036203c421980cb07bd03c6168800d133e033c0a48163060101a62bf85670c9a02b40348267230a000407a857902ae13cc09880f1073203ca034c0ad0346184426c857f015a0224201800d00d2014c0b28e81029610cc083844680d3))) (q (q (ReplayFast.packedGroup 5 0xc02c801502ea0024000801502aa4394006816901ba436c86e90e70a2e0364870400b86564182004c001002a438c00a800100063e04006800921b6437405590df00ca4382002c127236a32ea001c003001e002c00a8017000a3c04006909d009a426c016829c8007000c00c800f001641a400d80e3005a3f8a001c01f0016006400e80210006039a010c057003e002c00c861f003a003c00b800500423c94886910f03ee4422010c01f0016006430f8017003a003c002804d1e52076c68b401f80322be400dc00f000a017200cc00f02b1005e880800f8022002e00090e300320014000801715f24394007908d00e2006c86f81530d52012c345873108a2054400580d48037000400c800f211a001478a8071001a434400b8af921ca006c874816f0c2e435200dc0050002003c78a845f00324234038800d21a2005c57c90e521aa185c00d90d90d12359401c855924423f5a00dc09d002d003e000801700320014007801b003e017c874401f80023bfc006909315f2439470685e68037001400c8001001e3bfc126800d2126005c57c90e521be054c354804b0d161cc4228815105f60352007c001002e2be4872800500e2003c86f81530bea1aa4025857f0d161cc42ac845102a204440d6832b023d003e0008005002e2be487280190856003c00d8f1704c643a4524809d21cd003e00b80190006003a004c0010011006600c80010149006600090e3002f00040028009a1b6000478b804d00dd0016000817b000a0254004801501ee037405290e3002e116486d4009812a00140bd80510002003400490df0032439c86790e3211e186c124801f21b62be48728169007205fa00fc001219e438c1248459026d0066000813300130254002817b00321a440048001001a025c0378011054e4404751802f1b1a43e2004c17b000200340378009003a039a00cc095006a00448814017800201bc8738e9521b6145c377400b8002003486c861b21a1001602180050bea054469b80ab00e6159c0ce8878800b001400a8017004a002a00bc005000202ca005c00111dd001e012800a800b00140bd8001000e003c86f40138a4213bc26c400f95f2000487280dd00de3a5484790cf00764382003caf90002003403b806f01ce0022002c0070009002e0088001001a01bc00491031fc60bac87c4007804a01440038001001a028407080dc800f0004006801101ba002404b90f9220205847f140058036034c000c0132656003c013801302ce006400f82e7100609840008007001608840fc81f511ae014c002802b002e160c01084dd09b6184404540178026007c00581f900a6009c006864b00e9) (ReplayFast.packedGroup 4 0x141288007047e003c00580090002187c001803f096a00d400a81170022048c0ed8013173e008c1d980d71159005625a800b205e038479480251fc90046007800b0012000430f800d000600fc08b834d0079001e09e800b0002000c004803f000a3a8c0088f2301ce001a008c00f00160024000861f001a2be487c80b9069a0fec05a400f8006002c7c54001800201ba006d10100170044004c001001a4374000800900063e0400590d5028a437c32680468017001400080031f02006c00490e10c2e051411390df0c9a04840af800b21d10026004800121b60004001800d15f2439434590e902be437c05390dc801300040018f810012003c00a85ff002e0fe4229801900360d3486f857f0afa43a434680308037000487140198002438c0078005002a00040018f81002e0fe422985ff001203a41da81cd009a0d3486f857f0346184c0398142802f00542ff800f0002000c7c090f3009a0d3478e90df14de43a4345868d21ca01cc87a4015801e000404690e0801f0024000807e8013000400690dd0002438c0268183000b003c00180590002005486d800300b200540008019006a439486f801700123e047ec800521c5006632681210002000c02c801500120fc200bc0090002000c02c801500d9003e0018059002a00040ba40098002)) (q (ReplayFast.packedGroup 2 0x24000861f000a003c01990f915f200b488180391fc5003e0048005000e000430f80c523ea4b540058ea3001a193401490f9205a023c0bc400d801e002c00480010c3e000c01f800d220e0c6404b400d8016000c004803f05ba2be400780010c3e003404b834d21f1001e005902d000e002c0bc4007801a) (ReplayFast.packedGroup 0 0x580010006002401f800d000a4b9416e8af900e60172002c0070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42535 : (runProg 6 (evenMask 217) (s42535,get4 s42535 0) p42535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h85 h89 h105 h115 h116 h118 h119 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s42535 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7262,(R u65 Z24 65)⟩,⟨(R Z986 u115 115),Z4558,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1831,Z5600,Z1831,Z1831⟩,⟨(R u49 Z2499 49),(R (R Z6529 u25 25) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z308,Z3760,(R Z7455 u116 116),Z308⟩,⟨(R u119 Z1194 119),Z4899,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1976 u118 118),Z5776,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2865 u55 55),(R Z6770 u75 75),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z501,Z4002,(R (R (R (R Z7638 u25 25) u85 85) u89 89) u118 118),Z501⟩,⟨(R u32 Z1425 32),Z5255,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z5996,Z2176,Z2176⟩,⟨(R Z3103 u116 116),(R Z6947 u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z705,Z4290,(R Z7811 u118 118),Z705⟩,⟨(R u96 Z1601 96),Z5418,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2340 105),(R Z6288 u75 75),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3337,(R (R Z7096 u25 25) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3615,(R (R Z7320 u75 75) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1016,Z4642,Z1016,Z1016⟩,⟨Z1866,(R Z5671 u127 127),Z1866,Z1866⟩,⟨Z2633,Z6592,Z2633,Z2633⟩⟩,⟨⟨Z336,Z3816,(R (R Z7506 u85 85) u116 116),Z336⟩,⟨(R u96 Z1238 96),Z5051,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2020 119),Z5809,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2965,Z6816,Z2965,Z2965⟩⟩,⟨⟨Z565,Z4074,(R (R Z7675 u85 85) u116 116),Z565⟩,⟨Z1463,Z5318,Z1463,Z1463⟩,⟨(R u105 Z2218 105),Z6052,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3139,Z6969,Z3139,Z3139⟩⟩,⟨⟨Z745,Z4358,Z745,Z745⟩,⟨(R u96 Z1649 96),Z5440,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R Z6356 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,(R (R Z7126 u25 25) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3649,(R (R (R Z7351 u25 25) u75 75) u89 89),(R Z193 u66 66)⟩,⟨Z1096,(R Z4718 u127 127),Z1096,Z1096⟩,⟨Z1906,(R Z5707 u127 127),Z1906,Z1906⟩,⟨(R u49 Z2687 49),Z6708,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z365,Z3854,Z7531,Z365⟩,⟨Z1350,Z5097,Z1350,Z1350⟩,⟨(R u112 Z2058 112),(R Z5849 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2996 u121 121),Z6839,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z621,Z4146,(R (R (R Z7700 u25 25) u89 89) u118 118),Z621⟩,⟨(R u32 Z1522 32),Z5357,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6100,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R Z6995 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4430,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R Z6426 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,(R (R Z7191 u25 25) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3680,(R (R Z7412 u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4800,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1943,Z5743,Z1943,Z1943⟩,⟨(R Z2756 u50 50),(R (R Z6737 u25 25) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3878,(R (R (R Z7582 u25 25) u89 89) u116 116),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1382 u25 25),Z5167,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2153,(R Z5871 u127 127),Z2153,Z2153⟩,⟨(R (R Z3048 u121 121) u127 127),(R Z6896 u118 118),(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R Z665 u73 73),Z4218,(R (R Z7730 u25 25) u89 89),(R Z665 u73 73)⟩,⟨(R u96 Z1560 96),Z5388,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2317 u41 41),(R (R Z6190 u25 25) u89 89),(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3264,(R Z7055 u75 75),Z3264,Z3264⟩⟩,⟨⟨(R Z930 u66 66),Z4494,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1791 u3 3) u33 33),Z5537,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),(R Z6488 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,Z7225,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3568,Z7291,(R u65 Z115 65)⟩,⟨Z991,Z4582,Z991,Z991⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u113 Z2517 113),Z6540,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3764,Z7487,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4921,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,(R Z5782 u127 127),Z1988,Z1988⟩,⟨(R u49 Z2895 49),(R Z6794 u85 85),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u73 73),Z4018,(R Z7644 u85 85),(R Z508 u73 73)⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2180,Z6020,Z2180,Z2180⟩,⟨Z3108,Z6951,Z3108,Z3108⟩⟩,⟨⟨Z717,Z4306,Z717,Z717⟩,⟨(R Z1624 u127 127),Z5427,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2350 48),(R (R Z6306 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3619,(R (R Z7327 u75 75) u118 118),Z174⟩,⟨Z1023,Z4666,Z1023,Z1023⟩,⟨(R Z1870 u116 116),Z5684,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2637,(R Z6612 u118 118),Z2637,Z2637⟩⟩,⟨⟨Z345,Z3827,(R Z7511 u85 85),Z345⟩,⟨(R u96 Z1245 96),Z5060,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,(R Z5813 u127 127),Z2025,Z2025⟩,⟨(R Z2971 u50 50),(R Z6821 u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z590,Z4090,(R Z7685 u85 85),Z590⟩,⟨Z1481,Z5325,Z1481,Z1481⟩,⟨(R u105 Z2229 105),(R (R Z6059 u25 25) u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z6974 u85 85),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z764,Z4374,Z764,Z764⟩,⟨(R u96 Z1653 96),Z5446,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R Z6380 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,(R Z7139 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3656,(R Z7360 u75 75),(R u65 Z231 65)⟩,⟨Z1102,Z4742,Z1102,Z1102⟩,⟨(R Z1919 u97 97),Z5715,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2700 49),Z6718,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z377,Z3861,Z7545,Z377⟩,⟨(R Z1354 u89 89),Z5118,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2067 112),Z5857,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3000,(R Z6851 u118 118),Z3000,Z3000⟩⟩,⟨⟨Z628,Z4162,(R (R (R Z7706 u25 25) u89 89) u116 116),Z628⟩,⟨(R u32 Z1532 32),Z5364,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3203,(R Z7003 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4446,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5480 u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),Z6444,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7202,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z282,Z3710,(R (R (R Z7423 u25 25) u85 85) u89 89),Z282⟩,⟨Z1151,Z4833,Z1151,Z1151⟩,⟨Z1951,Z5747,Z1951,Z1951⟩,⟨(R u119 Z2823 119),(R Z6743 u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z459,Z3882,(R (R Z7587 u25 25) u89 89),Z459⟩,⟨(R (R Z1407 u75 75) u89 89),Z5187,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2158 u41 41),(R Z5930 u116 116),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3054,(R (R Z6906 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z670 u73 73),Z4242,Z7739,(R Z670 u73 73)⟩,⟨(R u32 Z1573 32),Z5392,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2327 105),Z6224,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7068,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z934 u66 66),(R Z4510 u127 127),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1809,Z5557,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R (R Z6496 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,(R (R Z7239 u25 25) u89 89),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3586,(R Z7297 u75 75),(R u65 Z127 65)⟩,⟨Z1001,Z4598,Z1001,Z1001⟩,⟨Z1845,Z5627,Z1845,Z1845⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z3771,Z7491,Z328⟩,⟨(R u32 Z1216 32),Z4942,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2006 119),Z5786,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2946,(R Z6800 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u9 Z516 9),Z4042,(R (R Z7654 u85 85) u116 116),(R u9 Z516 9)⟩,⟨(R u96 Z1445 96),Z5307,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z6035,Z2189,Z2189⟩,⟨Z3115,Z6957,Z3115,Z3115⟩⟩,⟨⟨Z723,Z4326,Z723,Z723⟩,⟨(R u32 Z1640 32),Z5432,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2361 48),Z6320,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R (R Z7112 u85 85) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z184,Z3635,(R (R (R Z7338 u75 75) u85 85) u118 118),Z184⟩,⟨(R Z1039 u116 116),Z4682,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1892 u33 33),Z5695,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2647,(R (R Z6656 u116 116) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z349,Z3831,(R (R (R Z7516 u25 25) u89 89) u116 116),Z349⟩,⟨Z1327,Z5073,Z1327,Z1327⟩,⟨(R u48 Z2038 48),Z5818,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2986,(R (R Z6829 u25 25) u89 89),Z2986,Z2986⟩⟩,⟨⟨Z607,Z4114,(R (R Z7689 u25 25) u89 89),Z607⟩,⟨(R (R Z1513 u85 85) u89 89),Z5335,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z6068,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R (R Z6982 u25 25) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R Z772 u75 75),Z4390,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1657 96),Z5457,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z6398,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z7172,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z247,Z3663,(R (R Z7386 u75 75) u116 116),Z247⟩,⟨Z1114,Z4755,Z1114,Z1114⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2742,(R Z6726 u118 118),Z2742,Z2742⟩⟩,⟨⟨Z383,Z3868,(R Z7569 u85 85),Z383⟩,⟨(R Z1358 u89 89),Z5139,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2074 112),Z5863,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z6862,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z637 9),(R Z4186 u127 127),(R (R Z7711 u25 25) u89 89),(R u9 Z637 9)⟩,⟨(R u96 Z1546 96),(R Z5372 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z6127 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3208 u118 118),(R Z7028 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4462,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R (R (R Z6451 u25 25) u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,Z7206,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3719,(R (R Z7434 u25 25) u89 89),Z289⟩,⟨Z1162,Z4850,Z1162,Z1162⟩,⟨Z1959,(R Z5751 u127 127),Z1959,Z1959⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6753 u25 25) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u9 Z466 9),Z3886,(R Z7607 u118 118),(R u9 Z466 9)⟩,⟨(R Z1411 u75 75),Z5196,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u105 Z2165 105),Z5964,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3078,(R Z6918 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z690,Z4258,(R Z7770 u116 116),Z690⟩,⟨(R u32 Z1577 32),Z5405,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,(R (R (R Z6249 u25 25) u75 75) u89 89),Z2331,Z2331⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4526,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5574,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z6502 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,(R (R Z7245 u25 25) u89 89),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3595,(R Z7311 u75 75),Z158⟩,⟨Z1005,Z4614,Z1005,Z1005⟩,⟨Z1853,(R Z5652 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6577 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3794,(R (R (R Z7501 u25 25) u85 85) u89 89),Z332⟩,⟨(R u96 Z1229 96),Z4959,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2015 119),(R Z5801 u127 127),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2956,Z6809,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z524 9),Z4058,(R (R Z7661 u85 85) u116 116),(R u9 Z524 9)⟩,⟨(R u96 Z1452 96),Z5313,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2210 u41 41),Z6044,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3124,Z6961,Z3124,Z3124⟩⟩,⟨⟨Z739,Z4342,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),Z6344,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R (R Z7120 u25 25) u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3642,(R (R (R Z7345 u25 25) u75 75) u89 89),(R Z188 u66 66)⟩,⟨(R (R Z1065 u5 5) u17 17),Z4702,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5702,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2651 u50 50),(R Z6680 u118 118),(R Z2651 u50 50),(R Z2651 u50 50)⟩⟩,⟨⟨Z353,Z3842,(R (R Z7521 u25 25) u89 89),Z353⟩,⟨Z1333,Z5083,Z1333,Z1333⟩,⟨(R u48 Z2045 48),(R Z5834 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2992,(R (R (R Z6834 u25 25) u89 89) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z616 u75 75),Z4130,(R (R Z7695 u25 25) u89 89),(R Z616 u75 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5345,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R Z6081 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3176,(R (R (R Z6987 u25 25) u89 89) u118 118),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4406,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5470,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z7185 u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3672,Z7402,Z267⟩,⟨Z1138,Z4775,Z1138,Z1138⟩,⟨Z1930,Z5725,Z1930,Z1930⟩,⟨Z2749,(R Z6732 u75 75),Z2749,Z2749⟩⟩,⟨⟨Z401,Z3874,(R Z7576 u85 85),Z401⟩,⟨Z1369,Z5157,Z1369,Z1369⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z5867 u127 127),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3023,Z6888,Z3023,Z3023⟩⟩,⟨⟨Z652,Z4202,(R (R (R Z7722 u25 25) u89 89) u116 116),Z652⟩,⟨(R u96 Z1556 96),Z5380,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z6152 u118 118),Z2295,Z2295⟩,⟨(R Z3233 u55 55),Z7040,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z920,Z4478,Z920,Z920⟩,⟨(R Z1786 u33 33),(R Z5508 u127 127),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2465 48),(R Z6460 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R (R Z7216 u25 25) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3741,(R (R (R Z7439 u25 25) u89 89) u118 118),(R Z296 u66 66)⟩,⟨(R u119 Z1181 119),Z4865,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1972,(R Z5760 u127 127),Z1972,Z1972⟩,⟨Z2852,(R Z6765 u75 75),Z2852,Z2852⟩⟩,⟨⟨Z475,Z3986,(R (R (R Z7633 u25 25) u85 85) u89 89),Z475⟩,⟨(R u32 Z1418 32),Z5213,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2169 105),Z5980,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3094,(R (R Z6935 u25 25) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z695,Z4274,(R Z7785 u116 116),Z695⟩,⟨(R u32 Z1581 32),(R Z5414 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R (R Z6270 u75 75) u116 116),Z2335,Z2335⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩,⟨⟨Z970,Z4542,Z970,Z970⟩,⟨Z1821,(R Z5585 u127 127),Z1821,Z1821⟩,⟨(R u112 Z2485 112),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,(R Z7251 u116 116),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z7267 u118 118),(R u65 Z26 65)⟩,⟨(R Z988 u115 115),Z4566,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z6530 u25 25) u89 89),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩⟩,⟨⟨Z309,Z3761,(R Z7476 u116 116),Z309⟩,⟨(R Z1195 u85 85),(R Z4900 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨Z2866,(R (R Z6773 u75 75) u116 116),Z2866,Z2866⟩⟩,⟨⟨Z504,Z4006,(R (R (R Z7640 u25 25) u85 85) u89 89),Z504⟩,⟨(R u32 Z1426 32),(R Z5257 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z6000,Z2177,Z2177⟩,⟨(R Z3104 u116 116),(R (R Z6948 u25 25) u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z706,Z4294,(R (R Z7835 u116 116) u118 118),Z706⟩,⟨(R u96 Z1603 96),Z5420,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,(R Z6292 u75 75),Z2345,Z2345⟩,⟨Z3339,Z7097,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3616,(R (R (R Z7321 u25 25) u75 75) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,(R Z4646 u127 127),Z1017,Z1017⟩,⟨(R Z1867 u116 116),(R Z5679 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2634,Z6596,Z2634,Z2634⟩⟩,⟨⟨Z342,Z3817,(R (R Z7507 u85 85) u118 118),Z342⟩,⟨(R u96 Z1241 96),(R Z5053 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,(R Z5810 u127 127),Z2021,Z2021⟩,⟨(R Z2967 u50 50),(R (R (R Z6818 u25 25) u85 85) u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z567,Z4078,(R (R Z7679 u85 85) u118 118),Z567⟩,⟨Z1466,Z5319,Z1466,Z1466⟩,⟨Z2223,(R Z6056 u85 85),Z2223,Z2223⟩,⟨Z3141,(R (R (R Z6971 u25 25) u85 85) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z747,Z4362,Z747,Z747⟩,⟨(R u96 Z1650 96),Z5441,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),Z6368,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R (R Z7127 u25 25) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R (R (R Z7352 u25 25) u75 75) u89 89),(R u65 Z221 65)⟩,⟨Z1099,Z4722,Z1099,Z1099⟩,⟨Z1907,Z5708,Z1907,Z1907⟩,⟨(R u49 Z2688 49),Z6712,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z366,Z3855,(R Z7533 u116 116),Z366⟩,⟨Z1351,(R Z5101 u127 127),Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z5850,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2997 u121 121),(R Z6842 u116 116),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z622,Z4150,(R (R Z7702 u25 25) u89 89),Z622⟩,⟨(R u32 Z1523 32),Z5359,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6104,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,(R Z6996 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4434,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5477,Z1750,Z1750⟩,⟨(R u112 Z2428 112),(R Z6427 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7192,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z276,Z3682,Z7414,Z276⟩,⟨(R (R Z1146 u85 85) u118 118),Z4802,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1946,Z5744,Z1946,Z1946⟩,⟨(R Z2757 u50 50),Z6738,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3879,(R (R (R Z7583 u25 25) u89 89) u118 118),(R u9 (R u1 Z411 1) 9)⟩,⟨(R Z1386 u25 25),Z5173,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨Z2154,(R Z5872 u127 127),Z2154,Z2154⟩,⟨(R (R Z3049 u115 115) u121 121),Z6902,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4222,(R (R Z7731 u25 25) u89 89),(R Z666 u73 73)⟩,⟨(R u96 Z1561 96),(R Z5389 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2318 u41 41),(R (R Z6192 u25 25) u89 89),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z931,Z4498,Z931,Z931⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z6492 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R (R (R Z7227 u25 25) u85 85) u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7293 u75 75),(R u65 Z117 65)⟩,⟨Z992,(R Z4586 u127 127),Z992,Z992⟩,⟨Z1840,Z5620,Z1840,Z1840⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R Z6546 u116 116),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3765,Z7488,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z4937,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1990,Z5783,Z1990,Z1990⟩,⟨(R u49 Z2898 49),(R (R Z6795 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4022,(R (R Z7647 u85 85) u118 118),(R (R Z509 u66 66) u73 73)⟩,⟨Z1437,(R Z5267 u127 127),Z1437,Z1437⟩,⟨Z2181,Z6024,Z2181,Z2181⟩,⟨Z3109,(R Z6953 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z719,(R Z4310 u127 127),Z719,Z719⟩,⟨(R u32 Z1627 32),Z5429,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),(R (R Z6307 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,(R (R (R Z7107 u25 25) u85 85) u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3620,(R Z7330 u75 75),Z175⟩,⟨Z1036,(R Z4670 u127 127),Z1036,Z1036⟩,⟨Z1871,(R Z5686 u127 127),Z1871,Z1871⟩,⟨Z2638,Z6620,Z2638,Z2638⟩⟩,⟨⟨Z346,Z3828,(R (R Z7512 u25 25) u89 89),Z346⟩,⟨(R u96 Z1247 96),Z5062,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,Z5814,Z2030,Z2030⟩,⟨Z2983,(R (R Z6823 u85 85) u116 116),Z2983,Z2983⟩⟩,⟨⟨Z591,Z4094,(R Z7686 u85 85),Z591⟩,⟨Z1486,(R Z5326 u127 127),Z1486,Z1486⟩,⟨Z2232,Z6062,Z2232,Z2232⟩,⟨(R Z3156 u121 121),(R (R Z6977 u85 85) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨(R u96 Z1654 96),(R Z5453 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R Z6381 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,(R Z7147 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3658,(R (R Z7364 u75 75) u116 116),(R u65 Z233 65)⟩,⟨Z1104,Z4751,Z1104,Z1104⟩,⟨(R Z1920 u97 97),Z5717,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6719 u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z378,Z3862,(R (R Z7552 u116 116) u118 118),Z378⟩,⟨(R Z1355 u89 89),Z5119,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2070 112),Z5858,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3003,Z6853,Z3003,Z3003⟩⟩,⟨⟨(R u9 Z630 9),Z4166,(R (R (R Z7707 u25 25) u89 89) u118 118),(R u9 Z630 9)⟩,⟨(R u32 Z1533 32),Z5365,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3205 u118 118),(R Z7004 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5483,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),Z6448,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R Z7203 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z283,Z3713,(R (R Z7428 u85 85) u116 116),Z283⟩,⟨Z1154,Z4843,Z1154,Z1154⟩,⟨Z1954,Z5748,Z1954,Z1954⟩,⟨(R u119 Z2829 119),Z6745,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u9 Z460 9),Z3883,Z7588,(R u9 Z460 9)⟩,⟨(R Z1408 u89 89),(R Z5189 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2159 u41 41),(R Z5934 u118 118),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3073,Z6909,Z3073,Z3073⟩⟩,⟨⟨Z671,Z4246,(R Z7743 u118 118),Z671⟩,⟨(R u32 Z1574 32),Z5393,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2328 105),Z6228,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7071 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z936,Z4514,Z936,Z936⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z5558 u127 127),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z6497 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,(R (R Z7240 u25 25) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3589,(R (R Z7308 u75 75) u85 85),(R u65 Z130 65)⟩,⟨Z1002,Z4602,Z1002,Z1002⟩,⟨Z1846,(R Z5631 u127 127),Z1846,Z1846⟩,⟨(R (R Z2574 u116 116) u118 118),Z6564,(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨Z329,Z3773,Z7492,Z329⟩,⟨(R u32 Z1218 32),Z4945,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2009 119),(R Z5787 u127 127),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2947,Z6803,Z2947,Z2947⟩⟩,⟨⟨Z518,(R Z4046 u127 127),(R (R Z7655 u85 85) u118 118),Z518⟩,⟨(R u96 Z1446 96),Z5308,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,⟨Z3117,Z6958,Z3117,Z3117⟩⟩,⟨⟨Z724,Z4330,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5433,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6328 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,(R (R Z7113 u85 85) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z185,Z3637,(R (R Z7342 u75 75) u85 85),Z185⟩,⟨(R Z1040 u116 116),Z4686,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5697 u127 127),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2648,(R Z6664 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z350,Z3832,(R (R (R Z7517 u25 25) u89 89) u118 118),Z350⟩,⟨(R Z1328 u25 25),Z5075,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2039 48),Z5825,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R Z6830 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z612 u75 75),(R Z4118 u127 127),(R (R (R Z7691 u25 25) u89 89) u116 116),(R Z612 u75 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5336,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z6072,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3166,(R (R Z6983 u25 25) u89 89),Z3166,Z3166⟩⟩,⟨⟨(R Z773 u75 75),Z4394,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1658 96),Z5458,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6400,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z7175 u75 75),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z261,Z3665,(R (R Z7391 u75 75) u118 118),Z261⟩,⟨Z1116,Z4757,Z1116,Z1116⟩,⟨Z1925,Z5722,Z1925,Z1925⟩,⟨Z2743,Z6728,Z2743,Z2743⟩⟩,⟨⟨Z386,Z3869,(R Z7570 u85 85),Z386⟩,⟨Z1359,Z5140,Z1359,Z1359⟩,⟨(R u112 Z2076 112),Z5864,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3015,(R (R Z6869 u116 116) u118 118),Z3015,Z3015⟩⟩,⟨⟨Z646,Z4190,(R (R (R (R Z7718 u25 25) u89 89) u116 116) u118 118),Z646⟩,⟨(R u96 Z1547 96),Z5373,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6130,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3210 u118 118),(R Z7030 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z4466 u127 127),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u48 Z2457 48),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,(R Z7209 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z293,Z3733,(R (R Z7435 u25 25) u89 89),Z293⟩,⟨Z1165,Z4851,Z1165,Z1165⟩,⟨Z1963,Z5757,Z1963,Z1963⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z6754,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨(R u9 Z469 9),Z3974,(R (R Z7618 u116 116) u118 118),(R u9 Z469 9)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5198,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u105 Z2166 105),(R Z5968 u75 75),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3081,(R (R (R Z6921 u25 25) u75 75) u89 89),Z3081,Z3081⟩⟩,⟨⟨Z692,Z4262,Z7774,Z692⟩,⟨(R u32 Z1578 32),Z5410,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2332 105),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4530,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z6504 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R (R Z7246 u25 25) u89 89),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3596,(R (R Z7314 u75 75) u116 116),Z159⟩,⟨Z1012,(R Z4618 u127 127),Z1012,Z1012⟩,⟨Z1857,(R Z5662 u127 127),Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R Z6579 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z333,Z3799,(R Z7502 u85 85),Z333⟩,⟨(R u96 Z1232 96),(R Z5001 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5803,Z2016,Z2016⟩,⟨Z2958,Z6810,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z525 9),Z4062,(R (R Z7662 u85 85) u118 118),(R u9 Z525 9)⟩,⟨(R u96 Z1456 96),Z5314,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2211 u41 41),Z6045,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3126,Z6963,Z3126,Z3126⟩⟩,⟨⟨Z741,Z4346,Z741,Z741⟩,⟨(R u96 Z1646 96),Z5437,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z6348,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R (R (R Z7122 u25 25) u89 89) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3644,(R (R (R (R Z7347 u25 25) u75 75) u89 89) u116 116),(R Z189 u66 66)⟩,⟨(R (R Z1067 u5 5) u17 17),(R Z4706 u127 127),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1899,Z5703,Z1899,Z1899⟩,⟨(R Z2652 u50 50),(R Z6684 u118 118),(R Z2652 u50 50),(R Z2652 u50 50)⟩⟩,⟨⟨Z354,Z3847,Z7522,Z354⟩,⟨Z1347,Z5089,Z1347,Z1347⟩,⟨(R u48 Z2047 48),(R Z5836 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2993 u121 121),(R (R Z6836 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z617,Z4134,(R (R Z7696 u25 25) u89 89),Z617⟩,⟨Z1519,(R Z5351 u127 127),Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R Z6084 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3180,(R (R Z6989 u25 25) u89 89),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4410,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5471,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z7187 u75 75),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3675,(R Z7406 u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1142 u85 85),Z4784,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨Z2750,Z6734,Z2750,Z2750⟩⟩,⟨⟨Z403,Z3875,(R (R Z7578 u25 25) u89 89),Z403⟩,⟨Z1377,Z5158,Z1377,Z1377⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z5868 u127 127),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3035,(R Z6889 u85 85),Z3035,Z3035⟩⟩,⟨⟨Z653,Z4206,(R (R (R Z7724 u25 25) u89 89) u118 118),Z653⟩,⟨(R u96 Z1557 96),(R Z5381 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2303,Z6160,Z2303,Z2303⟩,⟨Z3234,(R (R Z7042 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z922,Z4482,Z922,Z922⟩,⟨(R (R Z1787 u3 3) u33 33),Z5516,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2466 48),(R (R Z6472 u85 85) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,Z7218,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3756,(R (R Z7441 u25 25) u89 89),(R Z298 u66 66)⟩,⟨(R u119 Z1184 119),Z4871,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1973 u118 118),Z5764,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2853,(R Z6766 u75 75),Z2853,Z2853⟩⟩,⟨⟨Z478,Z3990,(R (R (R Z7634 u25 25) u85 85) u89 89),Z478⟩,⟨(R u32 Z1419 32),Z5236,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2170 105),(R Z5984 u85 85),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3099 u116 116),(R Z6940 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z697,Z4278,Z7794,Z697⟩,⟨(R u32 Z1582 32),Z5415,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,(R (R Z6272 u75 75) u116 116),Z2336,Z2336⟩,⟨Z3331,Z7086,Z3331,Z3331⟩⟩,⟨⟨Z979,Z4546,Z979,Z979⟩,⟨Z1822,(R Z5586 u127 127),Z1822,Z1822⟩,⟨(R u112 Z2487 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7252 u118 118),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z7286 u118 118),(R u65 Z29 65)⟩,⟨Z989,Z4574,Z989,Z989⟩,⟨Z1833,Z5608,Z1833,Z1833⟩,⟨(R u113 Z2507 113),(R (R Z6532 u25 25) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z3762,(R Z7478 u116 116),Z310⟩,⟨Z1201,(R Z4903 u127 127),Z1201,Z1201⟩,⟨Z1978,Z5780,Z1978,Z1978⟩,⟨(R u119 Z2876 119),(R Z6777 u75 75),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4010,(R (R (R Z7641 u25 25) u85 85) u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1430 32),Z5258,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2178,(R Z6008 u116 116),Z2178,Z2178⟩,⟨Z3105,Z6949,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4298,Z714,Z714⟩,⟨(R u96 Z1604 96),Z5422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,Z6296,Z2348,Z2348⟩,⟨Z3351,Z7099,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3617,(R Z7323 u75 75),Z172⟩,⟨Z1018,Z4650,Z1018,Z1018⟩,⟨(R Z1868 u116 116),Z5681,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2635,Z6600,Z2635,Z2635⟩⟩,⟨⟨Z343,Z3823,(R Z7509 u85 85),Z343⟩,⟨(R u96 Z1242 96),(R Z5056 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2022 119),Z5811,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2968 u50 50),(R Z6819 u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z581,Z4082,(R (R Z7680 u85 85) u118 118),Z581⟩,⟨Z1475,Z5322,Z1475,Z1475⟩,⟨(R u105 Z2226 105),(R (R Z6057 u25 25) u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z6972 u85 85),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z748,(R Z4366 u127 127),Z748,Z748⟩,⟨(R u96 Z1651 96),(R Z5442 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6372,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7131 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3653,(R Z7353 u75 75),(R u65 Z225 65)⟩,⟨Z1100,(R Z4726 u127 127),Z1100,Z1100⟩,⟨Z1912,Z5712,Z1912,Z1912⟩,⟨(R u49 Z2698 49),Z6714,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z374,Z3859,(R Z7534 u118 118),Z374⟩,⟨Z1352,(R Z5114 u127 127),Z1352,Z1352⟩,⟨(R u112 Z2064 112),(R Z5852 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2998,(R Z6843 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u9 Z624 9),Z4154,(R (R Z7703 u25 25) u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1530 32),Z5360,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6108 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,Z6999,Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4438,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z5478,Z1752,Z1752⟩,⟨(R u112 Z2429 112),(R Z6428 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7196 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z277,Z3684,(R Z7418 u118 118),Z277⟩,⟨(R Z1147 u118 118),Z4804,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1948,Z5745,Z1948,Z1948⟩,⟨(R Z2759 u50 50),Z6740,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3880,(R (R Z7585 u25 25) u89 89),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1395,Z5179,Z1395,Z1395⟩,⟨Z2155,Z5914,Z2155,Z2155⟩,⟨(R (R (R Z3051 u115 115) u121 121) u127 127),Z6903,(R (R (R Z3051 u115 115) u121 121) u127 127),(R (R (R Z3051 u115 115) u121 121) u127 127)⟩⟩,⟨⟨(R Z667 u73 73),Z4230,(R (R Z7732 u25 25) u89 89),(R Z667 u73 73)⟩,⟨Z1570,Z5390,Z1570,Z1570⟩,⟨Z2319,(R Z6212 u116 116),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7058 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z932 u66 66),Z4502,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1798,Z5548,Z1798,Z1798⟩,⟨(R u112 Z2475 112),(R (R Z6493 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3503,(R Z7230 u85 85),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7294 u75 75),(R u65 Z118 65)⟩,⟨Z993,Z4590,Z993,Z993⟩,⟨Z1843,Z5621,Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R Z6548 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3767,(R Z7489 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1212 32),Z4939,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2001 u55 55),Z5784,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2904 49),Z6796,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4026,(R Z7649 u85 85),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z5274,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z6028,Z2182,Z2182⟩,⟨Z3111,(R Z6954 u118 118),Z3111,Z3111⟩⟩,⟨⟨Z720,Z4318,Z720,Z720⟩,⟨(R u32 Z1628 32),(R Z5430 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R (R Z6308 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,(R Z7109 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3632,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z176⟩,⟨(R Z1037 u116 116),Z4674,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1873,(R Z5692 u127 127),Z1873,Z1873⟩,⟨Z2645,Z6624,Z2645,Z2645⟩⟩,⟨⟨Z347,Z3829,(R (R Z7513 u25 25) u89 89),Z347⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨(R u48 Z2032 48),(R Z5815 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,(R (R Z6824 u85 85) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z605,Z4098,(R Z7687 u85 85),Z605⟩,⟨(R Z1489 u25 25),Z5330,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2240 u75 75),Z6063,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z6979 u85 85),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z766,Z4382,Z766,Z766⟩,⟨(R u96 Z1655 96),Z5455,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2399,(R Z6384 u118 118),Z2399,Z2399⟩,⟨Z3401,(R (R Z7158 u116 116) u118 118),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3660,(R Z7368 u75 75),(R u65 Z238 65)⟩,⟨Z1105,Z4752,Z1105,Z1105⟩,⟨(R Z1922 u97 97),Z5718,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6720 u25 25) u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z379,Z3863,(R Z7560 u118 118),Z379⟩,⟨(R Z1356 u89 89),Z5122,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2071 112),(R Z5859 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z6854,Z3005,Z3005⟩⟩,⟨⟨(R u9 Z631 9),Z4170,(R (R Z7709 u25 25) u89 89),(R u9 Z631 9)⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z6124 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3206 u118 118),(R Z7011 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z883,Z4454,Z883,Z883⟩,⟨(R (R Z1762 u66 66) u97 97),Z5491,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2436 112),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R (R Z7204 u25 25) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z287,Z3715,(R (R Z7429 u85 85) u118 118),Z287⟩,⟨Z1159,Z4846,Z1159,Z1159⟩,⟨Z1955,(R Z5749 u127 127),Z1955,Z1955⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z6750,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨(R u9 Z463 9),Z3884,(R Z7591 u116 116),(R u9 Z463 9)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5192 u127 127),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2162,Z5956,Z2162,Z2162⟩,⟨Z3075,(R Z6912 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z676,(R Z4250 u127 127),(R (R Z7754 u116 116) u118 118),Z676⟩,⟨(R u32 Z1575 32),Z5394,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2329,(R Z6240 u75 75),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7072,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z941,Z4518,Z941,Z941⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z5571 u127 127),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z6499 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,(R (R (R Z7242 u25 25) u89 89) u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3591,(R (R (R Z7309 u25 25) u75 75) u89 89),(R Z139 u75 75)⟩,⟨Z1003,Z4606,Z1003,Z1003⟩,⟨Z1848,(R Z5646 u127 127),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6568,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z330,Z3774,(R Z7495 u116 116),Z330⟩,⟨(R u32 Z1219 32),Z4953,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,(R Z5788 u127 127),Z2010,Z2010⟩,⟨Z2950,(R (R Z6807 u25 25) u89 89),Z2950,Z2950⟩⟩,⟨⟨Z519,Z4050,(R Z7658 u85 85),Z519⟩,⟨(R u96 Z1450 96),(R Z5309 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2199,(R Z6039 u75 75),Z2199,Z2199⟩,⟨Z3118,(R Z6959 u85 85),Z3118,Z3118⟩⟩,⟨⟨Z735,Z4334,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5434,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z6332 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,(R (R Z7118 u25 25) u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z186,Z3639,(R (R (R Z7343 u25 25) u75 75) u89 89),Z186⟩,⟨(R Z1041 u116 116),(R Z4690 u127 127),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5698,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2649 u50 50),(R Z6668 u116 116),(R Z2649 u50 50),(R Z2649 u50 50)⟩⟩,⟨⟨Z351,Z3835,(R (R Z7519 u25 25) u89 89),Z351⟩,⟨(R Z1329 u25 25),Z5079,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2041 48),(R Z5827 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2989,(R (R Z6831 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨(R Z613 u75 75),Z4122,(R (R (R Z7692 u25 25) u89 89) u118 118),(R Z613 u75 75)⟩,⟨(R Z1516 u85 85),Z5337,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),(R Z6078 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3167,(R (R Z6984 u25 25) u89 89),Z3167,Z3167⟩⟩,⟨⟨Z774,Z4398,Z774,Z774⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R Z6402 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z262,Z3668,(R (R Z7400 u25 25) u89 89),Z262⟩,⟨Z1121,(R Z4767 u127 127),Z1121,Z1121⟩,⟨Z1927,Z5723,Z1927,Z1927⟩,⟨Z2744,Z6729,Z2744,Z2744⟩⟩,⟨⟨Z391,Z3870,(R (R Z7572 u85 85) u116 116),Z391⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨(R u105 Z2110 105),(R Z5865 u127 127),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3018,(R Z6877 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z647,Z4194,(R (R (R Z7720 u25 25) u89 89) u116 116),Z647⟩,⟨(R u96 Z1548 96),Z5374,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6132,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3223,Z7034,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4470,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1771,(R Z5505 u127 127),Z1771,Z1771⟩,⟨(R u48 Z2461 48),(R Z6456 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,Z7212,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3735,(R (R Z7436 u25 25) u89 89),(R Z294 u66 66)⟩,⟨(R Z1173 u55 55),Z4854,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1968,Z5758,Z1968,Z1968⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z6755,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z471,Z3978,(R Z7621 u116 116),Z471⟩,⟨Z1413,Z5202,Z1413,Z1413⟩,⟨(R u105 Z2167 105),Z5976,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3082,Z6933,Z3082,Z3082⟩⟩,⟨⟨Z693,Z4266,(R (R Z7782 u116 116) u118 118),Z693⟩,⟨(R u32 Z1579 32),(R Z5411 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2333 105),(R (R (R Z6251 u25 25) u75 75) u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3322,(R Z7083 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z967,Z4534,Z967,Z967⟩,⟨Z1819,Z5582,Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R (R (R Z6509 u25 25) u89 89) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,(R (R Z7247 u25 25) u89 89),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3613,(R Z7317 u75 75),Z160⟩,⟨Z1014,Z4626,Z1014,Z1014⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R u49 Z2590 49),(R Z6580 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z334,Z3810,(R Z7503 u85 85),Z334⟩,⟨(R u96 Z1235 96),Z5022,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2017 119),Z5807,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2959,(R Z6812 u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z528 9),Z4066,(R Z7666 u85 85),(R u9 Z528 9)⟩,⟨(R u96 Z1457 96),Z5316,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨Z3127,(R Z6965 u116 116),Z3127,Z3127⟩⟩,⟨⟨Z742,Z4350,Z742,Z742⟩,⟨(R u96 Z1647 96),Z5438,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6352,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R (R (R Z7123 u25 25) u89 89) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3645,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),(R Z190 u66 66)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4710,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1901,(R Z5704 u127 127),Z1901,Z1901⟩,⟨Z2681,(R Z6688 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z356,Z3849,(R Z7525 u116 116),Z356⟩,⟨Z1348,Z5091,Z1348,Z1348⟩,⟨(R u48 Z2048 48),(R Z5837 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2994 u121 121),(R (R Z6837 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z618,Z4138,(R (R Z7697 u25 25) u89 89),Z618⟩,⟨(R u32 Z1520 32),Z5353,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6092,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R (R Z6990 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4422,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5472 u127 127),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6416,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z7188,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3677,Z7410,(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4793,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1932,Z5734,Z1932,Z1932⟩,⟨Z2754,Z6735,Z2754,Z2754⟩⟩,⟨⟨Z404,Z3876,(R (R Z7579 u25 25) u89 89),Z404⟩,⟨Z1378,Z5160,Z1378,Z1378⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5869,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R Z6890 u25 25) u89 89),(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R (R Z3046 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z654,Z4210,(R (R (R Z7725 u25 25) u89 89) u118 118),Z654⟩,⟨(R u96 Z1558 96),Z5382,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2309,Z6164,Z2309,Z2309⟩,⟨(R Z3235 u55 55),(R Z7047 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z924,Z4486,Z924,Z924⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z5520 u127 127),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2471 48),(R (R Z6476 u85 85) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,(R Z7221 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3758,(R (R Z7442 u25 25) u89 89),(R Z299 u66 66)⟩,⟨(R u119 Z1192 119),(R Z4875 u127 127),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z1974 u118 118),Z5765,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2862 u55 55),(R (R Z6767 u75 75) u85 85),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z497,Z3994,(R (R (R Z7635 u25 25) u85 85) u89 89),Z497⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2171 105),(R (R Z5987 u25 25) u89 89),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R Z3100 u116 116),(R Z6941 u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z702,Z4282,(R (R Z7803 u116 116) u118 118),Z702⟩,⟨(R u96 Z1599 96),(R Z5416 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2338 105),(R (R Z6276 u75 75) u118 118),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3333,(R Z7089 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z984 u115 115),(R Z4550 u127 127),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1826,(R Z5597 u127 127),Z1826,Z1826⟩,⟨(R u49 Z2495 49),(R (R Z6524 u25 25) u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3533,Z7254,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3566,Z7290,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z990,Z4578,Z990,Z990⟩,⟨Z1834,Z5617,Z1834,Z1834⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z320,Z3763,(R Z7482 u118 118),Z320⟩,⟨(R u32 Z1206 32),Z4912,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,Z5781,Z1981,Z1981⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z6782 u25 25) u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4014,(R (R (R Z7642 u25 25) u85 85) u89 89),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1431 32),Z5263,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z6012 u118 118),Z2179,Z2179⟩,⟨Z3106,Z6950,Z3106,Z3106⟩⟩,⟨⟨Z715,Z4302,Z715,Z715⟩,⟨(R u96 Z1606 96),Z5423,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),(R Z6304 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R Z7101 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3618,(R (R Z7326 u75 75) u116 116),Z173⟩,⟨Z1021,Z4662,Z1021,Z1021⟩,⟨(R Z1869 u116 116),Z5683,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2636,(R Z6608 u116 116),Z2636,Z2636⟩⟩,⟨⟨Z344,Z3826,(R Z7510 u85 85),Z344⟩,⟨(R u96 Z1244 96),Z5058,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2023 119),Z5812,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2970 u50 50),(R Z6820 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z588,Z4086,(R (R Z7681 u85 85) u118 118),Z588⟩,⟨Z1480,Z5324,Z1480,Z1480⟩,⟨(R u105 Z2227 105),(R (R Z6058 u25 25) u89 89),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z6973 u85 85),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z749,Z4370,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5443,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z6378 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7132 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3654,(R (R Z7356 u75 75) u116 116),(R u65 Z227 65)⟩,⟨Z1101,(R Z4730 u127 127),Z1101,Z1101⟩,⟨(R Z1918 u97 97),Z5713,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2699 49),Z6717,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z375,Z3860,(R Z7541 u118 118),Z375⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨(R u112 Z2065 112),Z5853,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z6850 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u9 Z625 9),Z4158,(R (R Z7704 u25 25) u89 89),(R u9 Z625 9)⟩,⟨(R u32 Z1531 32),(R Z5362 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6112,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4442,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z6440,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3458,(R Z7197 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z281,Z3708,Z7421,Z281⟩,⟨Z1148,(R Z4812 u127 127),Z1148,Z1148⟩,⟨Z1950,(R Z5746 u127 127),Z1950,Z1950⟩,⟨(R u119 Z2816 119),(R Z6742 u116 116),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z3881,(R (R Z7586 u25 25) u89 89),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨Z2156,Z5922,Z2156,Z2156⟩,⟨Z3052,Z6904,Z3052,Z3052⟩⟩,⟨⟨(R Z669 u73 73),Z4234,(R Z7735 u116 116),(R Z669 u73 73)⟩,⟨Z1572,Z5391,Z1572,Z1572⟩,⟨(R u105 Z2326 105),(R Z6216 u118 118),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7062 u75 75) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z933 u66 66),Z4506,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1800,(R Z5550 u127 127),Z1800,Z1800⟩,⟨(R u112 Z2476 112),(R (R Z6494 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,(R (R Z7238 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3585,(R (R (R Z7296 u25 25) u75 75) u89 89),(R u65 Z126 65)⟩,⟨Z999,Z4594,Z999,Z999⟩,⟨Z1844,(R Z5624 u127 127),Z1844,Z1844⟩,⟨(R u113 Z2557 113),(R Z6552 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3769,(R (R Z7490 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z4940,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R Z5785 u127 127),Z2004,Z2004⟩,⟨(R (R Z2916 u25 25) u41 41),Z6797,(R (R Z2916 u25 25) u41 41),(R (R Z2916 u25 25) u41 41)⟩⟩,⟨⟨(R u9 Z513 9),Z4030,(R Z7651 u85 85),(R u9 Z513 9)⟩,⟨(R u96 Z1444 96),(R Z5284 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2188,Z6032,Z2188,Z2188⟩,⟨Z3112,Z6956,Z3112,Z3112⟩⟩,⟨⟨Z721,Z4322,Z721,Z721⟩,⟨(R u32 Z1631 32),Z5431,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2360 48),Z6312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3373,(R Z7110 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z177,Z3633,(R (R Z7335 u75 75) u85 85),Z177⟩,⟨(R Z1038 u116 116),Z4678,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1874,Z5694,Z1874,Z1874⟩,⟨Z2646,Z6628,Z2646,Z2646⟩⟩,⟨⟨Z348,Z3830,(R (R Z7514 u25 25) u89 89),Z348⟩,⟨Z1325,Z5068,Z1325,Z1325⟩,⟨(R u48 Z2035 48),(R Z5816 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z6828 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z606,Z4110,(R (R Z7688 u25 25) u89 89),Z606⟩,⟨Z1490,Z5334,Z1490,Z1490⟩,⟨Z2242,Z6064,Z2242,Z2242⟩,⟨Z3158,(R Z6981 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u75 75),Z4386,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1656 96),Z5456,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z6396,Z2401,Z2401⟩,⟨Z3410,(R Z7161 u116 116),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3661,(R Z7375 u75 75),(R Z244 u85 85)⟩,⟨Z1111,Z4753,Z1111,Z1111⟩,⟨(R Z1923 u97 97),Z5720,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2724 113),(R Z6725 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z380,Z3866,(R (R (R Z7567 u25 25) u85 85) u89 89),Z380⟩,⟨(R Z1357 u89 89),(R Z5137 u127 127),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2073 112),(R Z5862 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R Z6858 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z634,Z4182,(R (R Z7710 u25 25) u89 89),Z634⟩,⟨(R u32 Z1535 32),Z5371,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R (R Z6125 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,(R Z7025 u116 116),Z3207,Z3207⟩⟩,⟨⟨Z894,Z4458,Z894,Z894⟩,⟨(R (R Z1763 u66 66) u97 97),Z5492,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R Z2453 u127 127),(R (R (R Z6450 u25 25) u85 85) u89 89),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3464,Z7205,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z288,Z3716,(R Z7433 u85 85),Z288⟩,⟨Z1160,(R Z4848 u127 127),Z1160,Z1160⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6751,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨(R u9 Z465 9),Z3885,(R Z7599 u116 116),(R u9 Z465 9)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5193,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u105 Z2164 105),Z5960,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3077,Z6916,Z3077,Z3077⟩⟩,⟨⟨Z689,Z4254,(R Z7762 u118 118),Z689⟩,⟨(R u32 Z1576 32),Z5404,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,(R (R Z6248 u75 75) u85 85),Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7076 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4522,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5573,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R (R Z6501 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R (R (R Z7243 u25 25) u89 89) u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3594,(R Z7310 u75 75),Z141⟩,⟨Z1004,Z4610,Z1004,Z1004⟩,⟨Z1851,(R Z5649 u127 127),Z1851,Z1851⟩,⟨(R u49 Z2578 49),Z6572,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3793,Z7499,Z331⟩,⟨(R u32 Z1221 32),Z4957,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2013 119),Z5797,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2952,Z6808,Z2952,Z2952⟩⟩,⟨⟨Z522,Z4054,(R Z7659 u85 85),Z522⟩,⟨(R u96 Z1451 96),(R Z5312 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,(R Z6040 u75 75),Z2209,Z2209⟩,⟨Z3121,(R (R Z6960 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z738,Z4338,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5435,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),Z6340,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,(R (R Z7119 u25 25) u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z187,Z3641,(R (R (R Z7344 u25 25) u75 75) u89 89),Z187⟩,⟨Z1044,Z4694,Z1044,Z1044⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5701 u127 127),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2650 u50 50),(R Z6672 u116 116),(R Z2650 u50 50),(R Z2650 u50 50)⟩⟩,⟨⟨Z352,Z3839,(R (R Z7520 u25 25) u89 89),Z352⟩,⟨(R Z1330 u25 25),Z5080,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2044 48),Z5832,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R (R (R Z6833 u25 25) u89 89) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z614 u75 75),Z4126,(R (R Z7694 u25 25) u89 89),(R Z614 u75 75)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5339 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6080 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3175,(R (R (R Z6986 u25 25) u89 89) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z775 u75 75),Z4402,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z6404 u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z7178 u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z263,Z3670,Z7401,Z263⟩,⟨Z1133,Z4769,Z1133,Z1133⟩,⟨Z1929,(R Z5724 u127 127),Z1929,Z1929⟩,⟨Z2748,Z6731,Z2748,Z2748⟩⟩,⟨⟨Z392,Z3873,(R (R Z7573 u85 85) u118 118),Z392⟩,⟨Z1368,Z5154,Z1368,Z1368⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5866,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3020,Z6887,Z3020,Z3020⟩⟩,⟨⟨Z648,Z4198,(R (R (R Z7721 u25 25) u89 89) u116 116),Z648⟩,⟨(R u96 Z1549 96),Z5376,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z6148 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3232 u55 55),Z7039,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4474,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1782,Z5506,Z1782,Z1782⟩,⟨(R u48 Z2462 48),(R Z6459 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,(R Z7215 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3739,(R (R (R Z7438 u25 25) u89 89) u116 116),(R Z295 u66 66)⟩,⟨Z1180,Z4857,Z1180,Z1180⟩,⟨(R Z1971 u118 118),Z5759,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2840,(R Z6758 u116 116),Z2840,Z2840⟩⟩,⟨⟨Z472,Z3982,(R Z7626 u118 118),Z472⟩,⟨(R u32 Z1414 32),Z5209,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2168 105),Z5977,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3088,(R Z6934 u85 85),Z3088,Z3088⟩⟩,⟨⟨Z694,Z4270,(R Z7784 u116 116),Z694⟩,⟨(R u32 Z1580 32),Z5413,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2334 105),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3326,(R (R Z7084 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z968,Z4538,Z968,Z968⟩,⟨Z1820,(R Z5583 u127 127),Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R (R (R Z6512 u25 25) u89 89) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z7248,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3614,(R Z7318 u75 75),Z161⟩,⟨Z1015,Z4638,Z1015,Z1015⟩,⟨(R Z1865 u116 116),Z5669,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u49 Z2591 49),(R Z6584 u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z335,Z3813,(R Z7504 u85 85),Z335⟩,⟨(R u96 Z1236 96),(R Z5028 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2019 119),Z5808,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2962,Z6815,Z2962,Z2962⟩⟩,⟨⟨Z531,Z4070,(R (R (R Z7673 u85 85) u116 116) u118 118),Z531⟩,⟨(R u96 Z1458 96),Z5317,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2217 105),Z6048,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3130,(R Z6966 u118 118),Z3130,Z3130⟩⟩,⟨⟨Z743,Z4354,Z743,Z743⟩,⟨(R u96 Z1648 96),Z5439,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z6353 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3390,(R (R Z7125 u25 25) u89 89),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3647,(R (R (R Z7350 u25 25) u75 75) u89 89),(R Z191 u66 66)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z1905,(R Z5706 u127 127),Z1905,Z1905⟩,⟨(R u49 Z2686 49),Z6704,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z357,Z3852,(R Z7526 u118 118),Z357⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨(R u48 Z2050 48),Z5848,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2995 u121 121),(R (R Z6838 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4142,(R (R (R Z7699 u25 25) u89 89) u116 116),(R u9 Z619 9)⟩,⟨(R u32 Z1521 32),Z5355,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6096,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R (R Z6991 u25 25) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4426,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5473,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6425 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7189,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3679,(R Z7411 u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4794,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1934,Z5739,Z1934,Z1934⟩,⟨(R Z2755 u50 50),(R Z6736 u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z405,Z3877,(R (R Z7580 u25 25) u89 89),Z405⟩,⟨Z1380,(R Z5164 u127 127),Z1380,Z1380⟩,⟨Z2136,(R Z5870 u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3047 u115 115) u121 121) u127 127),Z6891,(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R (R Z3047 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z660,Z4214,(R (R (R Z7726 u25 25) u89 89) u118 118),Z660⟩,⟨(R u96 Z1559 96),Z5385,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6168,Z2315,Z2315⟩,⟨(R Z3236 u55 55),(R Z7054 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z927,Z4490,Z927,Z927⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z5531 u127 127),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),(R Z6484 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,Z7224,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z300,Z3759,(R (R Z7443 u25 25) u89 89),Z300⟩,⟨(R u119 Z1193 119),Z4878,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1975 u118 118),Z5775,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2864 u55 55),(R (R (R Z6768 u25 25) u75 75) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z498,Z3998,(R (R (R (R Z7637 u25 25) u85 85) u89 89) u116 116),Z498⟩,⟨(R u32 Z1424 32),Z5252,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2172 105),Z5992,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨Z3101,Z6946,Z3101,Z3101⟩⟩,⟨⟨Z704,Z4286,(R Z7806 u116 116),Z704⟩,⟨(R u96 Z1600 96),(R Z5417 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2339 105),(R Z6284 u75 75),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3335,(R Z7090 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z985 u115 115),Z4554,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R u49 Z2496 49),(R (R Z6528 u25 25) u89 89),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,(R Z7259 u116 116),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42535 ok42535)
