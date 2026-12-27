import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s14205 : Store4 := (node (node (node (node (node (lf 548875) (lf 12416639157) (lf 201218144714798) (lf 127552744914956)) (node (lf 113811198713999) (lf 1468216364308684866) (lf 3285391) (lf 107763280150566)) (node (lf 122606218043535) (lf 120410953392339) (lf 3490145) (lf 122606218043535)) (node (lf 12684992653) (lf 12765570287955625000986) (lf 918828887084392492) (lf 12684992653))) (node (node (lf 40134926082057) (lf 4094009373) (lf 1135043461982617780) (lf 1228822)) (node (lf 14161207443) (lf 119310502125765) (lf 3293455) (lf 135255500439656)) (node (lf 1368103) (lf 121510330785989) (lf 3244399) (lf 1368103)) (node (lf 7583703087) (lf 14832738461) (lf 1117024657037197379) (lf 7583703087))) (node (node (lf 1197971795471335435) (lf 12819292335) (lf 13872496543862660726840) (lf 1605700)) (node (lf 963870386419859607) (lf 6241755205) (lf 3326247) (lf 963870386419859607)) (node (lf 57727112224777) (lf 135804250415315) (lf 3277179) (lf 57727112224777)) (node (lf 20535787574) (lf 1827025) (lf 8043618180232095678508) (lf 20535787574))) (node (node (lf 95117487743109) (lf 680003) (lf 1024117) (lf 91269531746326)) (node (lf 8043492070650799079562) (lf 122059683840142) (lf 3342661) (lf 8043492070650799079562)) (node (lf 8560118005452542083208) (lf 5973401673) (lf 1080947480969371672) (lf 8560118005452542083208)) (node (lf 7986405415) (lf 136904835670185) (lf 9076689871766028861448) (lf 7986405415)))) (node (node (node (lf 1204363) (lf 12416622761) (lf 16175136976) (lf 127552879132686)) (node (lf 927837190414786698) (lf 117661570236615) (lf 3350935) (lf 134151559610406)) (node (lf 999903581552427150) (lf 981902380739747986) (lf 3228003) (lf 999903581552427150)) (node (lf 1433647) (lf 999920078253867162) (lf 1116988373153112110) (lf 1433647))) (node (node (lf 110511187370117) (lf 12685058221) (lf 1684415537923153974) (lf 127553684439066)) (node (lf 30238650343447) (lf 128107668906183) (lf 3424537) (lf 30238650343447)) (node (lf 161631833489447) (lf 134705007206597) (lf 3277173) (lf 161631833489447)) (node (lf 11879702697) (lf 14967070927) (lf 8855139796094808195088) (lf 11879702697))) (node (node (lf 10403045515) (lf 17114325167) (lf 136905775456441) (lf 115462009143366)) (node (lf 101165338640520) (lf 120960239378628) (lf 3309875) (lf 101165338640520)) (node (lf 128104447402149) (lf 122609976631495) (lf 756683906732064784) (lf 128104447402149)) (node (lf 7852171301) (lf 122060556402896) (lf 7231763262812585050120) (lf 7852171301))) (node (node (lf 7527046280383705464964) (lf 1459212463588810818) (lf 16980345020) (lf 134150485868566)) (node (lf 8043618172539877081226) (lf 16174948559) (lf 3342663) (lf 8043618172539877081226)) (node (lf 1433773) (lf 14564384969) (lf 1080949679992627228) (lf 1433773)) (node (lf 135802102669479) (lf 136355079848104) (lf 135249057988616) (lf 135802102669479)))) (node (node (node (lf 13221568645) (lf 16711622825) (lf 2007157) (lf 91268994875406)) (node (lf 114908697059465) (lf 1646665) (lf 3178761) (lf 134153572876356)) (node (lf 160532187643941) (lf 1744981) (lf 3178857) (lf 160532187643941)) (node (lf 11879702695) (lf 14832853205) (lf 1080973869248479299) (lf 11879702695))) (node (node (lf 900803498022609028) (lf 16980091037) (lf 139654621749462) (lf 107763145932836)) (node (lf 1252047979033067543) (lf 128107668906181) (lf 3178789) (lf 1252047979033067543)) (node (lf 100067236446375) (lf 1761367) (lf 3277175) (lf 100067236446375)) (node (lf 11879686289) (lf 17114587351) (lf 6346391615862070296604) (lf 11879686289))) (node (node (lf 42332338626571) (lf 1564857) (lf 1121531562716496056) (lf 1720402)) (node (lf 1269787) (lf 1695823) (lf 3350935) (lf 1269787)) (node (lf 97318121808009) (lf 118211661586583) (lf 981863889644314640) (lf 97318121808009)) (node (lf 134153036562613) (lf 66528037642281) (lf 107761266884616) (lf 134153036562613))) (node (node (lf 43431850270731) (lf 117111747289221) (lf 140204310257855) (lf 127553684439066)) (node (lf 121508719730843) (lf 14027432081) (lf 3277139) (lf 121508719730843)) (node (lf 3288703013) (lf 16711885013) (lf 1134993975838007326) (lf 3288703013)) (node (lf 855785096552431766) (lf 7583932461) (lf 1146892) (lf 855785096552431766)))) (node (node (node (lf 882795696314450053) (lf 12685107355) (lf 138555110105300) (lf 127552879132686)) (node (lf 936845489248256140) (lf 57730333745223) (lf 3457291) (lf 127557442535506)) (node (lf 98967590600869) (lf 64327403610181) (lf 3342697) (lf 98967590600869)) (node (lf 12819226767) (lf 14832804045) (lf 1135019264605519939) (lf 12819226767))) (node (node (lf 1138699) (lf 12819325111) (lf 2039929) (lf 108862791794726)) (node (lf 100615985488019) (lf 8560262142083443769480) (lf 3162407) (lf 100615985488019)) (node (lf 1384489) (lf 47834326425623) (lf 3539321) (lf 1384489)) (node (lf 16174686353) (lf 17114587295) (lf 7895963155152276619294) (lf 16174686353))) (node (node (lf 9887797112474236461066) (lf 1515697) (lf 207816154382394) (lf 127557442535506)) (node (lf 50031738740763) (lf 122059751022790) (lf 3522881) (lf 50031738740763)) (node (lf 128104447385737) (lf 8191327264458147414166) (lf 1143993478645571600) (lf 128104447385737)) (node (lf 3825655847) (lf 1621361844068098088) (lf 82472499068936) (lf 3825655847))) (node (node (lf 9961593097067841052682) (lf 116561655931012) (lf 3219847) (lf 115459727441956)) (node (lf 17044242358287) (lf 1728595) (lf 3440987) (lf 17044242358287)) (node (lf 11879686309) (lf 1794139) (lf 954855485616971816) (lf 11879686309)) (node (lf 3825655861) (lf 200118633070636) (lf 91268860657676) (lf 3825655861))))) (node (node (node (node (lf 17314627594) (lf 12416639145) (lf 201219084238894) (lf 134149814779916)) (node (lf 113811198828687) (lf 1468220762355195970) (lf 3293443) (lf 108862791794726)) (node (lf 999886538786652302) (lf 118211795902611) (lf 3539297) (lf 999886538786652302)) (node (lf 97318390243469) (lf 121510733439131) (lf 1080958476085649452) (lf 97318390243469))) (node (node (lf 1188972293469110281) (lf 12685107381) (lf 2023543) (lf 107762474844186)) (node (lf 14161240211) (lf 128106595147973) (lf 3277079) (lf 135256305746036)) (node (lf 30239724216359) (lf 134705007206611) (lf 3285391) (lf 30239724216359)) (node (lf 3288703017) (lf 16980353181) (lf 1135039055815114819) (lf 3288703017))) (node (node (lf 9597722763) (lf 12819292319) (lf 13872496542763149099064) (lf 115461874925636)) (node (lf 963870386419851410) (lf 5167947789) (lf 3162419) (lf 963870386419851410)) (node (lf 97318121824421) (lf 119311441748119) (lf 3342715) (lf 97318121824421)) (node (lf 1482805) (lf 1810649) (lf 9371864823832450269238) (lf 1482805))) (node (node (lf 112711552868493) (lf 1613893) (lf 16980541660) (lf 107762206408726)) (node (lf 8043618172539944263826) (lf 5436448841) (lf 3211591) (lf 8043618172539944263826)) (node (lf 8560118009301034123400) (lf 8120901705) (lf 1116976278525206552) (lf 8560118009301034123400)) (node (lf 7986405399) (lf 136355549880520) (lf 115457848393736) (lf 7986405399)))) (node (node (node (lf 9799024772) (lf 12416622745) (lf 16175136944) (lf 134149948997646)) (node (lf 927837191354310794) (lf 13826064583) (lf 3449251) (lf 135251071254566)) (node (lf 1351717) (lf 117661972979858) (lf 3260771) (lf 1351717)) (node (lf 3288719399) (lf 122060556427418) (lf 1116991671687995444) (lf 3288719399))) (node (node (lf 110512261177481) (lf 12685058205) (lf 1684412239320891446) (lf 134150754304026)) (node (lf 47830836387863) (lf 128106595147913) (lf 3244315) (lf 47830836387863)) (node (lf 161631833538599) (lf 990910679573217476) (lf 3342709) (lf 161631833538599)) (node (lf 11879702673) (lf 17114587355) (lf 6198817661073102192664) (lf 11879702673))) (node (node (lf 1171595) (lf 17114325151) (lf 136905641238713) (lf 127556637229126)) (node (lf 118757524684936) (lf 114362968211596) (lf 3326259) (lf 118757524684936)) (node (lf 128104984289447) (lf 135804653068499) (lf 900799095143686160) (lf 128104984289447)) (node (lf 134702591025317) (lf 2900034) (lf 78074452492296) (lf 134702591025317))) (node (node (lf 7527046286980775231620) (lf 1459212463857246274) (lf 2089087) (lf 135249997512726)) (node (lf 1286173) (lf 14027448465) (lf 3162451) (lf 1286173)) (node (lf 1532079) (lf 16711885015) (lf 783713201077731358) (lf 1532079)) (node (lf 105015642742935) (lf 1117024664621220008) (lf 78074720927756) (lf 105015642742935)))) (node (node (node (lf 11074117765) (lf 1531963) (lf 68727597867093) (lf 107761669537806)) (node (lf 114908697043081) (lf 44535120453701) (lf 3211529) (lf 135253084520516)) (node (lf 160532187676709) (lf 48933972369477) (lf 3211625) (lf 160532187676709)) (node (lf 11879702671) (lf 14832853197) (lf 1117002666804314179) (lf 11879702671))) (node (node (lf 900812294115631236) (lf 4228341815) (lf 139654621749430) (lf 108862657576996)) (node (lf 1252047979033116695) (lf 128106595131529) (lf 3195173) (lf 1252047979033116695)) (node (lf 11678318759) (lf 48934106587159) (lf 3424633) (lf 11678318759)) (node (lf 16174686381) (lf 14967038111) (lf 6862963500321660567580) (lf 16174686381))) (node (node (lf 42333143932939) (lf 1564849) (lf 1121530463204868280) (lf 1900648)) (node (lf 32437673631771) (lf 5302181903) (lf 3375425) (lf 32437673631771)) (node (lf 128104984289445) (lf 135804116164759) (lf 1080943082922860560) (lf 128104984289445)) (node (lf 134152768102564) (lf 62129453998121) (lf 108860778528776) (lf 134152768102564))) (node (node (lf 25840603766799) (lf 116561924391109) (lf 17114775774) (lf 134150754304026)) (node (lf 120958896808090) (lf 16174948553) (lf 3293523) (lf 120958896808090)) (node (lf 4094009381) (lf 14564368537) (lf 1144001175226966046) (lf 4094009381)) (node (lf 1107989974287310998) (lf 8389238829) (lf 127552744914956) (lf 1107989974287310998)))) (node (node (node (lf 1122313) (lf 12819325083) (lf 138555110105268) (lf 134149948997646)) (node (lf 936845489248256136) (lf 57729259986953) (lf 3195149) (lf 134154512400466)) (node (lf 94569275629700) (lf 102762974726248130400632900) (lf 3178861) (lf 94569275629700)) (node (lf 105015105872015) (lf 16980353237) (lf 1080981565829988419) (lf 105015105872015))) (node (node (lf 1006739467) (lf 12819325103) (lf 66528440393833) (lf 1359910)) (node (lf 118209782210711) (lf 8560262142083443753096) (lf 3211559) (lf 118209782210711)) (node (lf 22542605918217) (lf 65426781003799) (lf 3187075) (lf 22542605918217)) (node (lf 3959873589) (lf 1585318752055656528) (lf 6862963501421172195358) (lf 3959873589))) (node (node (lf 9887797121270329483274) (lf 104466222612656) (lf 207816019886138) (lf 134154512400466)) (node (lf 10404369013426501156891) (lf 999913480378695822) (lf 3547567) (lf 10404369013426501156891)) (node (lf 128104984289417) (lf 9076798002144061571222) (lf 711652308504789016) (lf 128104984289417)) (node (lf 65424767508503) (lf 1621357445551554600) (lf 7305604282303086018568) (lf 65424767508503))) (node (node (lf 9961593105863934074890) (lf 116561924366468) (lf 3227907) (lf 127554355527716)) (node (lf 87421577519247) (lf 1522263958689046594) (lf 3539291) (lf 87421577519247)) (node (lf 11879686285) (lf 6376087635) (lf 1080956277062393896) (lf 11879686285)) (node (lf 3825655849) (lf 200119438377004) (lf 107761535320076) (lf 3825655849))))) (node (node (node (node (lf 1138821) (lf 12416639129) (lf 1974385) (lf 135249326424076)) (node (lf 783713206245908618) (lf 1468220762757849154) (lf 3318163) (lf 115459861659686)) (node (lf 999903581552459926) (lf 120410819158163) (lf 3162467) (lf 999903581552459926)) (node (lf 103915460010125) (lf 122610245066907) (lf 1135001672419401772) (lf 103915460010125))) (node (node (lf 1188989886728896521) (lf 12685107357) (lf 69826975031351) (lf 108861986488346)) (node (lf 115459056910483) (lf 110514274869385) (lf 3293463) (lf 115459056910483)) (node (lf 1324087980348211239) (lf 134704470319301) (lf 3482023) (lf 1324087980348211239)) (node (lf 7583703085) (lf 6376087583) (lf 1135043453861691459) (lf 7583703085))) (node (node (lf 10403029131) (lf 17114325175) (lf 136905775554793) (lf 127556503011396)) (node (lf 1253401) (lf 114912724033677) (lf 3195187) (lf 1253401)) (node (lf 101716168335525) (lf 135804250415303) (lf 3416479) (lf 101716168335525)) (node (lf 3825639461) (lf 1810641) (lf 9372026953419035902006) (lf 3825639461))) (node (node (lf 6346382602072256233604) (lf 46734412161093) (lf 16980541628) (lf 115458787917846)) (node (lf 8043618172539944263818) (lf 14027448525) (lf 3260743) (lf 8043618172539944263818)) (node (lf 8560118009301034107016) (lf 5973286937) (lf 1134990677303123992) (lf 8560118009301034107016)) (node (lf 65424633159703) (lf 136355549880488) (lf 127552476479496) (lf 65424633159703)))) (node (node (node (lf 9463472261) (lf 16711622837) (lf 16174940336) (lf 82472901722126)) (node (lf 9346855575561) (lf 14362935495) (lf 3514795) (lf 115461874925636)) (node (lf 29140078370853) (lf 119860996235410) (lf 3309923) (lf 29140078370853)) (node (lf 3154436111) (lf 6241820701) (lf 1116992771199623222) (lf 3154436111))) (node (node (lf 110512261243017) (lf 16980091061) (lf 1684415537855774774) (lf 135250265948186)) (node (lf 47832447000599) (lf 128107132035269) (lf 3277083) (lf 47832447000599)) (node (lf 100617059377319) (lf 1098999269854716114) (lf 3211639) (lf 100617059377319)) (node (lf 16174686383) (lf 14967070879) (lf 6715371531134182948888) (lf 16174686383))) (node (node (lf 1269899) (lf 1441185969646010416) (lf 1121531563521933528) (lf 134153707094086)) (node (lf 118759605084310) (lf 120960239378572) (lf 3359031) (lf 118759605084310)) (node (lf 128105521160359) (lf 122609976631447) (lf 954842291477438480) (lf 128105521160359)) (node (lf 134702859460773) (lf 1908841) (lf 90169080578056) (lf 134702859460773))) (node (node (lf 1171471) (lf 117111747322053) (lf 1040503) (lf 90170288537626)) (node (lf 1279072875734867980) (lf 14027432137) (lf 3195219) (lf 1279072875734867980)) (node (lf 102266259734666) (lf 14564384921) (lf 1080950779504255006) (lf 102266259734666)) (node (lf 135802505322663) (lf 8389533773) (lf 84671790792716) (lf 135802505322663)))) (node (node (node (lf 13221601413) (lf 499771) (lf 1675407239156768820) (lf 108861181181966)) (node (lf 792713258540826760) (lf 57729259987013) (lf 3227913) (lf 115462009143366)) (node (lf 95119098552453) (lf 51132995625029) (lf 3228009) (lf 95119098552453)) (node (lf 12819226791) (lf 16980353243) (lf 1135017065582231619) (lf 12819226791))) (node (node (lf 900812294652502148) (lf 4228309039) (lf 136356019486902) (lf 1343524)) (node (lf 100615582834835) (lf 128107132035209) (lf 3309861) (lf 100615582834835)) (node (lf 12215189671) (lf 52232641470487) (lf 3449251) (lf 12215189671)) (node (lf 11879653521) (lf 17114587343) (lf 8043555121041219354652) (lf 11879653521))) (node (node (lf 24740957921293) (lf 1548473) (lf 8523849819) (lf 1998964)) (node (lf 50029859676187) (lf 114912858267791) (lf 3440961) (lf 50029859676187)) (node (lf 101716168319113) (lf 135804653068487) (lf 1116971880478695440) (lf 101716168319113)) (node (lf 134153036538020) (lf 66527500509225) (lf 1114120) (lf 134153036538020))) (node (node (lf 25840603750411) (lf 954875284611965060) (lf 17114579134) (lf 135250265948186)) (node (lf 120958896808076) (lf 14027399313) (lf 3342675) (lf 120958896808076)) (node (lf 3020201997) (lf 16711885001) (lf 783718698635870248) (lf 3020201997)) (node (lf 1107986675685179542) (lf 200119438671948) (lf 134149814779916) (lf 1107986675685179542)))) (node (node (node (lf 40133852274697) (lf 4094074925) (lf 136355885252788) (lf 135249460641806)) (node (lf 936845489248239752) (lf 57729259970569) (lf 3244301) (lf 135254024044626)) (node (lf 98967322140804) (lf 119311307530437) (lf 3244397) (lf 98967322140804)) (node (lf 855780697969049742) (lf 14832803997) (lf 1117010363385823299) (lf 855780697969049742))) (node (node (lf 1812045835) (lf 12819325087) (lf 66528306077753) (lf 127554489745446)) (node (lf 963857191877664914) (lf 1679437) (lf 3260711) (lf 963857191877664914)) (node (lf 57727112241189) (lf 65426780905495) (lf 3219847) (lf 57727112241189)) (node (lf 20535754804) (lf 1827037) (lf 8043555122140730982430) (lf 20535754804))) (node (node (lf 112709673787531) (lf 565315) (lf 207816154103866) (lf 84672461881366)) (node (lf 10404369013426501148682) (lf 114363102445710) (lf 3178821) (lf 10404369013426501148682)) (node (lf 6789194545579406164104) (lf 9076798002144061472918) (lf 783709902542848024) (lf 6789194545579406164104)) (node (lf 4228309031) (lf 1621361843598065704) (lf 107761266884616) (lf 4228309031))) (node (node (lf 9961593105864873598986) (lf 1630279) (lf 3252619) (lf 134151425392676)) (node (lf 122606218076311) (lf 1522266157712302146) (lf 3318163) (lf 122606218076311)) (node (lf 12684992677) (lf 6376087579) (lf 1116985074618228776) (lf 12684992677)) (node (lf 8120639543) (lf 8523751471) (lf 108861046964236) (lf 8120639543))))) (node (node (node (node (lf 1204357) (lf 16711622839) (lf 925801) (lf 1163278)) (node (lf 927828394321764490) (lf 118211393167559) (lf 3326211) (lf 127554489745446)) (node (lf 999903581552459918) (lf 119861130461395) (lf 3195235) (lf 999903581552459918)) (node (lf 846773498580074636) (lf 122060556427474) (lf 963865983540813870) (lf 846773498580074636))) (node (node (lf 92918464454789) (lf 16980091067) (lf 1684415537923154006) (lf 1261594)) (node (lf 1237015) (lf 128107132035271) (lf 3326231) (lf 1237015)) (node (lf 161631296618535) (lf 134704738771141) (lf 3178869) (lf 161631296618535)) (node (lf 11879702701) (lf 14967070935) (lf 1144050653250650179) (lf 11879702701))) (node (node (lf 1155211) (lf 12819226783) (lf 136905775554745) (lf 1622086)) (node (lf 1261056277933662230) (lf 121509793800333) (lf 3277107) (lf 1261056277933662230)) (node (lf 92919941079177) (lf 119311441649815) (lf 3383707) (lf 92919941079177)) (node (lf 4094074917) (lf 1777873) (lf 76974940848136) (lf 4094074917))) (node (node (lf 7526974222789667537028) (lf 1459208065542299714) (lf 139104597278908) (lf 127553416003606)) (node (lf 8043618171440365453450) (lf 14027448521) (lf 3293511) (lf 8043618171440365453450)) (node (lf 12550791341) (lf 14564384981) (lf 1143997876692082712) (lf 12550791341)) (node (lf 93696104730989123407757334) (lf 131957033337000) (lf 134149546344456) (lf 93696104730989123407757334)))) (node (node (node (lf 11074084997) (lf 12416524441) (lf 132506722107568) (lf 90169483231246)) (node (lf 79724190736521) (lf 14362984647) (lf 3547567) (lf 127556503011396)) (node (lf 160531650773029) (lf 119861130453138) (lf 3342691) (lf 160531650773029)) (node (lf 4228243471) (lf 8389369885) (lf 1135007169977540662) (lf 4228243471))) (node (node (lf 756688309946753156) (lf 16980091053) (lf 136905775308983) (lf 91270471270436)) (node (lf 47832447049751) (lf 114912455598217) (lf 3391773) (lf 47832447049751)) (node (lf 100067236446375) (lf 1098999269854716100) (lf 3252619) (lf 100067236446375)) (node (lf 11879686313) (lf 14967038159) (lf 7895963151853741735960) (lf 11879686313))) (node (node (lf 1155085) (lf 1564861) (lf 1121531563521802424) (lf 135253218738246)) (node (lf 118759605084296) (lf 120960037978252) (lf 3522871) (lf 118759605084296)) (node (lf 128104447402121) (lf 135804116164807) (lf 963849490866397200) (lf 128104447402121)) (node (lf 103366442524836) (lf 66528037642313) (lf 91268592222216) (lf 103366442524836))) (node (node (lf 25839664226315) (lf 112713432342661) (lf 1040447) (lf 115459056353306)) (node (lf 121506572230797) (lf 16174948557) (lf 3227987) (lf 121506572230797)) (node (lf 1417261) (lf 14564368585) (lf 1116979577060089886) (lf 1417261)) (node (lf 135801968320663) (lf 8389533741) (lf 90169349013516) (lf 135801968320663)))) (node (node (node (lf 13221798021) (lf 483355) (lf 1675407238955171892) (lf 115458251046926)) (node (lf 936828446616682632) (lf 40136939708425) (lf 3293449) (lf 127556637229126)) (node (lf 99517145063557) (lf 64327135158341) (lf 3309929) (lf 99517145063557)) (node (lf 11745419407) (lf 14832853149) (lf 1080976068271767619) (lf 11745419407))) (node (node (lf 900812294652559497) (lf 4228243487) (lf 139654554370230) (lf 127554355527716)) (node (lf 118209782161559) (lf 7969930299079227113608) (lf 3326245) (lf 118209782161559)) (node (lf 12215238823) (lf 65426781003847) (lf 3506553) (lf 12215238823)) (node (lf 16174686377) (lf 14966972575) (lf 6715371534432717832222) (lf 16174686377))) (node (node (lf 42333143965709) (lf 1548465) (lf 207816154382426) (lf 2015350)) (node (lf 50031738724379) (lf 122609439662223) (lf 3473729) (lf 50031738724379)) (node (lf 128105521160357) (lf 135804116066455) (lf 1134986279256612880) (lf 128105521160357)) (node (lf 1499191) (lf 1621361844068098120) (lf 127552476479496) (lf 1499191))) (node (node (lf 43433863667727) (lf 112163609419908) (lf 3162371) (lf 107763145932836)) (node (lf 1302559) (lf 16174948497) (lf 3424597) (lf 1302559)) (node (lf 4094009357) (lf 14564270233) (lf 900812289283219496) (lf 4094009357)) (node (lf 1107989974220062870) (lf 200119438671916) (lf 82472767504396) (lf 1107989974220062870)))) (node (node (node (lf 40134926016521) (lf 8389107765) (lf 138554908508340) (lf 108861718052886)) (node (lf 10403111059) (lf 114912455614661) (lf 3244303) (lf 134155988795496)) (node (lf 98967590576260) (lf 134704738771155) (lf 3211631) (lf 98967590576260)) (node (lf 3288719405) (lf 16980353229) (lf 1135024762163740739) (lf 3288719405))) (node (node (lf 1812062219) (lf 17114325179) (lf 13872496543863466033208) (lf 108864805060676)) (node (lf 963870386017198226) (lf 5436448837) (lf 3309863) (lf 963870386017198226)) (node (lf 57727112241161) (lf 119311441748167) (lf 3244411) (lf 57727112241161)) (node (lf 20535787572) (lf 1827033) (lf 7896026211044618059816) (lf 20535787572))) (node (node (lf 86321394720901) (lf 581699) (lf 2072701) (lf 90170020102166)) (node (lf 6862900449933387776138) (lf 122059751022734) (lf 3293509) (lf 6862900449933387776138)) (node (lf 8560081976655523119240) (lf 5973401685) (lf 981868287690825752) (lf 8560081976655523119240)) (node (lf 3691307031) (lf 132506789159081) (lf 8560181037701221892104) (lf 3691307031))) (node (node (lf 96216999387275) (lf 47834058006599) (lf 3260675) (lf 135250937036836)) (node (lf 105014032031887) (lf 1522266157846519874) (lf 3408225) (lf 105014032031887)) (node (lf 11611185293) (lf 6107586587) (lf 1134999473396146216) (lf 11611185293)) (node (lf 8120639529) (lf 201219084517454) (lf 115458116829196) (lf 8120639529))))))
set_option maxRecDepth 524288 in
private def p14205 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49c24485188f2f04e43cb47db81ea038229ec2fb039214f23ecc4e705011f5e0b7810e8fab07cc09a47d3831a049a3e8c03f09051f3e3c482688f9b137413447cb8092037c02f80848f9314c436347c783be1aea3e2c6d305f91f0e28384d707b91f060a381328dfb0a5437e47bf87220e2a3dec01704ed06b60d6840c8f77091c083402d805a083c06747b9864e0a8400a82788f6f101c3bf83f88f6b028c18647b385220f9a3d8c1ab01391b360c486cc8f5f0aec1e0835a8f5b0cdc14247ab848207ca3c6c1d7026906ce0ac82ab0f1a046c14581b30ee51ea60f0812883cb079409447a786620c4418547a584ae09640e847a383c607023d0c10501151e7e11481a704b504960f081248f3b07840de479b85de103a3ccc1b308191e5e0e1811c8eeb078409481390eea04723cac0f701651e4e19b82828f230ba4145478f829204ca0abc1570397072c08e472985e21ca23c6c15905560f9a3c5c2fb0f130a44198828c8f0f10e420c476186620a12388c2b30ec107de1868307000e0cc438841f583ee09440fa478583c61aea3c1c13f02511e06192827a8ef31de4186477f8a3614123bec3250ef70c2c3bcc00704f51dde27382848eeb070c0de477385d210323b8c4e705050fde22f83f68edf101c1ed476d81c203bc1e4476b86220bf23b4c011054a09e23b3c29f05151d96151828a8ec704ec0874761802209e23afc1e502551d761bc86a68eb70a8c14647598d5e0a0a3abc27904ee0d9c1cc83c88eab0dac227475385220c4413c475182761b723a7c1c3023d1d3614d82828e97075c09c81348a47148c1e544e384ee09ec14883110506138c17d4749840607ca3a3c1cb028a04723a2c3a3046203d23a1c14302651d06163827a8e2309e414882828dbf050408746cd83ae04da362c33105a20a3a0d0c1a1099d14f636981bc8a770a44168828a8a6b1b14089452f808a1b32294c5070a5a10aa293c45f080a0fd2292c01704f5148e27982fa8a3b005c08f45138d5a0a0a27ec2a500611346008871084d70974135426984ba09a2133c25d04cd0a0e12f82828007134400144cb89a2132a253c4d1094d129627e84a4892f13f424b40418a4a010227bc53509ed14462918528895b148c256450d8a5e147224ec52f0939135e29e8512892714f424944998a76149a243c53b0a210f2e28683ca849b135c126404189320102001c48700050bee13082fa85ff098417f428584be0a1227fc01704f10ade1b782b689b3004c36f43bb849a0eec27f84d88e7f0e8416444d389a6093226dc24d09b6136237bc0fb010d1a9e04f80fb0ded148604780848a3f012428f42e187961a9c29042dd85c20f0416e473d8096065c045473b80220ae239cc04d032e147a39bc197026d1cd6236845c8e67023403d44a189fa128203ec03f00f91cc621d842a8a63148c29845418a461502140c25f05011bee03081868963044c1e586fb09611cbe23084070b4514fe00b811a8a1311841e5845b0dc2142223ec52f0a41117622e847d0a7d1bce12f86f28e5b027c07d80c28a17142c17f472b897604a22e0c46d0805147e07d808a8a1f14f428f449f8a1e0f2a23dc0d50b8101f607c807d000611ec24f472983620262393c23108d11c96176839307911c8e17a80988e1300443844721816e08141b6471f877a0f04166471d86d20ebc38dc2e707910db61b680cc8e33061c0b647178146135238ac011054a09da389c16902651aa605086a88e230a94019470f832e04ca37fc04b0015151e02486fe8a73027c26ac045001512a629a84a8899f135412644af895e0932247c53903ce123c26744cd8a8e1332386c42d098a14b629e852c8e17085c35d4709856609da383c04700151c1602380688d5f1abc1e545058a0a0f2a381c01300151c060ac811a8dff027c00544df89fa137a37ec26709bb0f2c26e86fb8a76141237cc04d00151bde02480e88deb03ec07044918a761242379c4bb02551bc61a8828e8ddf028c376c04900151bae1da83c8895f122c26a42b785da0ada076c4af01d90ade13682b681cb0ea41e440e381ca002407145458752140c16d453385e6103a281c391072609ea280c40708010b6e17383c905420b6a27fc48f0a05122e2458532895f0eec257854509fd12362468501077512ae29784aa8dd30f8422946e787c21062372c52f093d1b8e27786e18a5e14fa36fc04702fe019228dc53b0a351b7625d81268a0f141c1e544bd897a128e29184a289cf13f427344c180861b32244c4890981131e1a880c2897f139c27e84be8903131c240847f88fe000a36dc0110015138e271853d09d911de23b8002896f122425b42fd84c20bf2359c0030d66044a279c4fd09e5142e28583ca8db30f2c17e850b8a1613c629184f08daf0a8c1f144bb879612ec29e85068dab098417f81c10da713cc27e84c88da3063409546cf83c21aee1e586bb03811b3600a800a88f312ec23c84c503811b2e0de84c508f212ec09446c983c20702363c50b07951b1626186c38a7612c2360c6bf0d760f2a35fc1c9037d1af61e581bf0d77142c35cc523098d11ee297847a8d6f023c02180888d6b14ec26e448587961434241c4850906000a359c4b10a7611da358c00d0086002a357c5070d5b14f4271447d88fa1aae28483ca8d530d4418746a78a5e1422352c53d0975) (q (ReplayFast.packedGroup 6 0x117c43048d7880e097428284870d5611f4256849f014219ac19488d50c3a1a2c3f1c7e30e15235610b87c691a705bc0b644ad869e12b2468c7f50182020c43647e984ba0b0c0ba87e8818307bc1ab80c11105233e23a8436818304d401680c08903077c24048cd869e0a3a465c2d705aa0f22464c35505ae0a3a461c03d0bd512b614688c3051d037625680dc8f9f14143fe86b50f9d231e0eb81c30fd51e2e27a84e10f15231619d87fc8da3077c3684421827216c2132c31104ba141428d84870d86101c2d883d90222099421c81c308420fd2459c25d1165108622f842091870a4416883d707fe10e42358430902710d4337c24510250aa61548665868a0a3232cc20708a518a631480a30cb1197633280a301421972332c66f013e1992460c6510142188245fc6510146189a45ec627013e188237ec25f0df922ee0ef86209173139c06648a3914602223b0c2d10ec122be0c488af086d22de01e80028a130dfc10b8508916b00f42414519899206fa1edc407027e14641ed48b3807e1212458c31f060d22b609e88ac9017202c09b48af88d6100a047c08f00c922b60ef8128915704f43b748a9832e21b20b2c133026e080c0b247e987961aac28284df0a1a1b0c3f482668e1b078c38648a783de04d235ec2170d79221e10b86c08dbf132c2a146b78906221a1bbc6df06ee099a064c297050100be064802e810f002404786b7075a021a35bc0090d6d1fa63f483f8914b0ce414246b7811e1adc451c087048e04121bbc3f107b5033619c8282819303240668377006522861b3832a8f7f0ea43df478b8f1609a244fc35105191446106845280d708ac114806b113d105e2888416913f095c11582290136019244ec46108b51f3612e87cc8da71b4c17d47d584a609640a587d4913700340a78093056a00ca124c249086501ae03582f100c9226611c825a8e9304dc3a48132847708e411d4255849e095c12a81f302ca04d2294c43b0a5108ee11d8136912f0f140c2883a865f0ef41df832e912b08140664891861622441874893848e0422448c391065d223e19f82a90519223612484748f1b12dc26581bd822204e43c681bc9117053c01a48898422114a1a3c2a9068e0a32443c4b502212216155828c91070d5c14648818392044243fc1d708d610da36ac21706fe1b523e2c21706fe1f1243ec57d0f851ff613085228edb01143b64723828e1c8a173c2e505cd1d0e0ca813282c306443a1415f82c209640af42b185621b8a374c04b0ff902ee12180ba85ef0dd437441b985ee06e23fbc39f0fed1c9e1d18726905f04d409b8145028620ba43dc22f073611a243cc1cd023121de088860b8392182a173c2e704ed21d61928873861621c6003827890df094c12c81f090db07bc09b420b84160742435c25904ae073a215c43b085521a61a7830e885b11b42164867888a0f8a432c44507c9218e18888618386107a41bc85f106d1d6612f82950eb102ee05d83b3020906c60d8809c865300fc0014327864e0ca41e4485f851a0b9c147485d8452073a42dc39305991bd6152828c8333001c00286f4832706640c9825a8e8300543a048598832083420f46e3863a09e217ec2fd0dc6116a42bc6ab08fa140236cc2610db1215615183e690a705d40874851852204e41f445358a6a06fa427c46107f5213622283e8890312040e0483188ea10ca415c2eb10550826104883090970974241484986fe0bfa1cbc0df072e03d2423c2ab0515211616982950501210e1bf82fc90830dbc1b3828c830b0ef41e282de8307060c0c2825a907f0b5416b882907920a84146483d8086066c0428243026d20a614388290f7a0e6427f440f8a661e44207483b85160a3c1b482ba90730dac2264491892200920f5c1eb026d208619c82fa8fc30ba42044723801e2084105802f0e461f8241bc2bb051920d61ca8468822f045c0994833828a0464418c201026920be0ca825a905b0524103813482cf059c3c7482b8356020404c437186ea0dc427f48298e3a0ebc27f8367079120161d388048367003c0d94827874203d2412c39d01e9208e08f82090235208600781550239207e14e8266903b05fc00987e50412047a40dc00f028e206608d82290239205e1ab80be859f052409a42cb859e0f141654815886610dc1b5845290270ed423a481185ca0b7a407c29704cd20361d58474805b0ddc016480b840604ca404c30b0f7e0c3a403c14f026520161b487249007090c05d83b302110b7612183b705ba0b7c08482e701760a32400c14907d11ffe00786fe8ffb065c042449b85e61022249c3b30205016e02d80250926126a37dc1b10df51fee1b584508ff302841a9830a8dd3084437447f7845e11a20dcc1b901391fd61ab828e83ab0e4c1cc830c80cf01ac03381b1013505360a681e90269074e0ea825503a51fce11581d08fe300ec241474b827204722dec25d090916ee16680150591137626e826a8b63141c26b876e81af16c42de80d70b7510ae26b852d07ba1d2c21547ef801a1c5a37bc0490ded0b8617085c08fdb1f2421347eb8d8e1ae40de47e987a6043a3f3c4bb0da1142e19d850a8fcb05fc009811a8fc7075c39b452983c614a23f0c00f028e00d23eec00f0fb91dfe13980150599109e236842687f71dfc1fd47df827a049a3eec14702351f163e281be8a33) (ReplayFast.packedGroup 6 0x3921a3c0bd01860dcc3c2424b8de21aa41a8834707521ccc42f8383079108c60ef812b097a02ca0c8c3b9049611d20bdc17b032205b2079c3a3046203ca3c6c2e5055a09da399c30b0f7e0c3a25fc325097d13ae1558032897f13ac1854285824e12fc14240b585fa222c05a87328363018c0d844d5801a13523c3c0bd0f0b08140674775854a227a3a5c0a306151cc635788a4891f001c2474305800e0c1413d4701801e1c02289c29109fd144615e87bc898b144c262448f84e20c32220c7c90e610dc6247844086db0dc417b82a30a221af20b1c2a50546058a107c20f06d90d6e1b980ca848f0ebc1ad41a9835204dc123825a8e8720ac01b41a9826a06a409b446588ca20d436f84688e670dcc44a4723836a027205fc243017e040a37dc04702fe05b20a8c17902a2046a370c22b01e91b7e191830c8dab080444c46d384c2120a365c2ad07cd1b261bf868c8cdb19b41bf86788d7f0b741db87bb026d1af600b811c8a871a0416185f88a6f0e541c5452385d206b2285c393071511461ba844c841b107c20c8375041a1142284c325061513f61c88301114113be1c88367074e0f22275c27904f6201418644ad875e0b7a153c2a70f220f8a255c18d0e65128e3cc83e6891b012446d445b84c21422206c0130819100612f848287af001c3e543bb84b21c8a1bdc0450f81098e00884fc81b7036c19c875908b5037608f84010235036e06d83d6804f009c0b240db891a076c12e80db014e0dec06e826286f7012c0cb87370e1e002c10181f3049e08ec121816d0dd2045437d42638776187206dc25d01ba123406d80a703b6098c30380d11192012c39b870f06f6002c0eb81050daa1cf437483310ff6009c46c828c891b085c12e87c70c75116e06d865287af0f5c12e80dc87af0f5c12e87e30c290f5e12e88d50d050e3e15583e886d70bcc3cc4335842605b2199c847110a0aac0a783af07d20dac1ad42fd829e04d206dc0db0776195a171c159001e0472135c8470556128a10fc31703921e343c540ed862e195206dc0db062e0c441bf82170caa03bc26181c308be06fc36f845a81b70f5c19a833306fe085c42187c505fa13bc27584f5043e12ac35a84cb038202bc29580db071e09ac13482e301d90f5e12e852287370e6c1eb446f89ca13a435c844389121dd20ddc33703750f5e35686a5050211bc09342939036051c3ee817905250afe20382bf07ad06ee22182fb09da13d435284cb0f3a070c0dd874a88870cdc36986c8883b0ce43fe440d823a047c0a2818286f707b40cd8136862b0bbc2064313826e10cc21a83b11119076e37088bd095a0c4c0ed8656862712b419c875904ba0c4c31d83cb0ffa139c3298317019a19541488297088a0fa40a785d486270ce4370800704ba12ec3fe841d0c690a4e3a1825a83b70ce412e8421118a1fb41e587590a16076c18b83150626110c273837b0a6e0a0c149848c8a6b0fa4206c1b7081914ae12e88b68987111420c44af8d7215040df886108b512b60b8864688af11b422b409b836a026a23fc3b108e511be09c87b288b3097445a4401838604e436543f58cd6027c33a43bb83c60cec36a439b880a10021bec149023501ae03581d0865707243c6431982721f92160c4af087d0afe3c383f484cb0ec423a42098fae05b20ffc44501de106c1cd832a82e71e3424f417188fe097425682170f0a099412e84ad08fe235431d82170412235c32b8653069e0a341478291102619540e484610d7e1e3426184e10a56150c361826704d2105444e84590a6a044415f82c106320df4237817302e207fc1dd4265895a11fc132825d11aa1a1424f870b0652075c39b8616895b099445f447f84ca2302216c03f01f210b423f42658dc2099412e88bd03c60cec21042658cae099412e86bd095922b6409828e895b0824256841d84ba0c4418b88bd0caa077c28387eb0d4a070c45680ef0ca503761bf8217007e03e406e847e84cb18ec256820902160c4418b865504ca194c1fbc14d08390996188825d080e1414132849f0a361e340e1810d07ee107a409c4a3088a0a1c3fdc8130861128e222886707d206dc3b9441d888a107420c822d039d10b625180b288431b1c298842c8413082431a863b000e069c2ea87fb000e097414e8421118d1fee3c786528f9f085c0e040ef888a1072033c0ef00cd08263e788bd04121b8612e86bd8d560f2c37084f306fe210c10b86bd0a120c4422d81c30caa117c20f47cf8ff618d23d5c17f023d19762228430895b09743e74209895a1eac104825d000e1974242803d0bfe05fc08f81c30d7921ee222811f083a21ec20d47fb84ba1fea46ec2a70819236e12d819311a3086c0b647fb800e12ea3e0c219030205b2104c7ab0cf1069e40d87c1028e1f7409a811d034e0904104825a8f57028431084ad895a001c12e86350f1e12ec31d44ad895a194a3a5c74b02511e7e104879e8f1f1e3c0a48169023519be21a84310cde0a3a256c4ad0ca112ee25d87fa895b18d4468825d0d5611f428284870142001c20384ad11b6047409a813304121eaa46dc25d0272051c2d8829d0ba92346050800704ba127c24486210ff618ea389c71302351e1e22f87868ff7077c3f5879702511fd620f8419041a1fea060c0c110da23443fa83b70f7523661ba8836918f0474463813490c3))) (q (q (ReplayFast.packedGroup 6 0x11542af43cf8aa6152c1e7855487db169c2ce84250b190f362d3858907fa16821b3c0f90ae109c62bb809904da09bc1b480310ed20f4c1a4834f06a20f241cf88670dc609c4329803106ce16440a0813f0c6a1c3434581f50cc210ec0f1858c86cf179c0a0813f0c6a1c3434442718af215fc2be84130ca907560a0813f0cf21c34342409983aa09c404c828b0aed0abe203869883ab0f4c43881d5055d0c0e0ba85f0855f16ec13c426386ce1eea107c6e70fe902761f6858280af154c02b8568806320bc1e98031067e15da018c3d3055e0c841818031055e0f141e983d504c615dc1de820f050e0f3413786ef009602721e6c3d3055e0c842bb834f0546219c14883d5006204e4198852502be194c31a86570be21954429842b09650c0e43881d504e50abe1e982630aee0d244658767079109d62308668841f097c1e983510c8d00c6018801106d20d9c13c403184c6083c01883d304ea1efc2bb42758ed215da018c011055e0244018420f87a615dc1a8820e84c720bc1e98577067e0d4418187bf041e09d413182f10e2909d61e98303064a0c8423182750dfa0f322c8c4610bd220e42c885e4879b19542f885d50c0e11842c94303860615dc42482a307a60d2419f829f0792219c23f86530cae0f3432a48678fea0e7c1ca8778909315dc1e9827306922044145465b88c21a7a00ec5650b4a155c2ca85a3003a0f3c2f24593811a155a181c25f07a60d3c32341b1802a0c943c083d5036209e213ac3d30aee164c4178275002a0c8432d4275802a0cfc1a483c904ea0c0c383482f84ba19022c9c3d30aee09743208349067e0a7c1ea83c88b2310ec2d2457784be191a1eac3210e810f4e1308650865b0f141e3832d10410f461e885a10b260f4c2be43d187a215dc1e7857a87a30f541e8859090430a7c13982e50ecd1f6633d81750c010d161aa8344886b0a8c21a47b384f6201413c47b1854608923d0c7790f66089204ec8a3013a1ec412987a0879b11b41e6843b089a169a3c4c2610bfe178c046861688ab159422a85668bdb099416987d888f700ec01f85ec81a7035c069847a8e33090411c8253049e1c623a9c143028a096a206c143028a1034399c1cd04b51106399878908810336066875310411ca6130868c89e700fc31e4371848a0c3a1b2c33704ca13cc42440b3867202ca0fec23303fa0dc213ac015058a09d2063c365018d06060c080470c6d018e03187288f930124045409785e2025a1a0c43b0f9210a218fc31f06820c1a406c2a1067e0a3229dc135026e04e40c4853a8ccb0a8433241038926040c1db828e8a77215c29d85b082cb04dc405816504a607ca3f0c1411035196e16382748c57196c051862a8f53126c3f0828a8a6b0cec0f180b287c707a4417431587d20c541f144358a6a0f8a1f5c7a903c204e4214843907d50916222865d086a09144064861839221021c4c3930e3e0e2a1b7c3a906de0c2c1c4484380221bd415282e701320a2a173c2e70ecd21060a081108d4f097c3534779864a1de20bdc04702f51e161d4850a82a3003c0a841a7801e069a2d5c22710690ec61c9878486df0dbc2d542f5888a106411680ee813710d41d8843280570bd4015809a8eef09dc3bb8867088a0f0429a435986b213ba415c1750ec51b4e1c983a9070e028c2854345868a0f2224cc633039219321dcc2610da60f2a1d1c3a309320ee227fc4ff039d0e261c983a90711149e261852710cd1dc63b882648beb1f040f6c385079107a60f681e904b517be2fa81c90bdd20a600380990519206e2038291093615ec2d840af815e1c8c17a82769027005c25d448f8546123a288c2910a2118f612f84848b9b002400284be893304ec0a0863c8747175c1d185cc882b072428284990829203e00b878e86b30f041e383588dc71144371844c8fc7111443383e9036e05723e5c2610a091f160c688568e63098439847c3864a0c32132c25f079508fe21a8433047e09923e0c30f061a1efe1a487bb86420f223d9c2ed05991e3643586d48eef09e443382ef064d1a9e1e582d30eed123e146828b0f1a0262123c28d048e0a2a125c0a1049508961928273091e09e207ac1990d4e089407a479f833607aa1b9c3a707150a5614a83728ec3147c3b0872c8067053c019479d800e1e661a78791861e0c2c147885f07520e4442083c88dab088c36a478587520b941e4475586ea113a05ac3e911ba0f9204cc3af0ead01fe00888850e221c54423836707320ebc3c683c880bb0a8c1a7828c806704cc15980110e221c2405a803305e2002c03f805d0131144e18885128e770b0c407473388761f0a37ec1b501291b5e145828d05ca20a22dfc2c30df908f604286af01150386070823d01cd06ae147885f0dd502660d580988b730ea416f45b786421de22d7c03d0be1084636b885504221d543ad453384f61cec13943df836e0f7c29945ad819e0f2410283af018508f611e8108833306642a345ab873206c617683c8815f0bc40d840a98b5602a42d780af0b5902a605480ab0b7d16ae2dc85ab015a16da38dc34b061d0fe6203876f07f2143428a470d802e04cc09a86bd023609043cf46af85d61c8a31bc257049e06740b6462f8e1a1e8a2e7c3750e3512f633481c90cbd0ee6317813f0c6d0e8e09e85ce86e71abc14040bf817e041a072c28f10be) (ReplayFast.packedGroup 6 0x1ec1488005005a198433383db0bb100b600087bd052200c43ad871507a61df40448525053e016419083c900f600b409c846303ea18ec04e859f0aca02b42c7409d800a049c25c84870ede196a044c00107a6016401887150eb61df43de829f0a4a0c841e4807b005a22240a1828f081e0edc04b865508c6022415285610aca101c32d40898ace09d42d24079864a1df438e827280af000402b807907de0fcc2cb4079800216641f885a280e7085c0df4005800a15da036c2ad04e5015e0008585013a1602002c82f000a015c42a800100da0164039827704e61e74192844d07a2194a039c82f00ae001442a8653000220bc036800500ae21540c482910e2a0a7c03c80990efa01643bd8321012e06ac0028189079a156c32a406d905e000438a882f000a015c42a826100da1a642f181d50af501b613082ae80af09843288031051e015c417828d0542232c00083210ef5015e02b8189026e00c4146828f10be20bc150860700da0b7401581850dd602241fe855900e615ca044c0050aa601cc2b6405784c2015c0448685031a012c30b408980ae20bc00080310e2a1d6c0af85250efa0c8431d8005031a012c231861b0e5e186202bc82f000200c438a875b02be1ef414f8057036a1c8c40e816280af000441780310e2a0224005828f105e000401887150eb6057c3de82a1053e1494002818904c2015c342877d01320c8405080a30d1200b404b883f0dd6198408182a50849015e0c6882f00021ef4150829f006200141308057107e0f2430c8617076e0284203856d005a18342cd80ab0ac1015e000882f0a4a00141308321073a1a6426c84070bfe015c2cb4089802e1d6c0af400581aa20bc0d28005002a00440dc81ed05e603e40c4825f0d06063430a8089036e021207cc82f01f207b60f6828b03da069400380d504c20ba411085b905be08dc1d7830f0d0908de417800104c2063430b827300b21efc146422183da0ba4417800104c20b5c204875b04e6098c32841ed905e069400880150372001406a818904be1a0c0c686150112021417481b7876e0b620d2c82f000209dc417857701f30a8c24d40d583120354018813281ab0624099825f07be0a3432340c38142131a04cc77d00b21144229879d040e09ec21b83210355025e0d5843080f702841a383ad0d5101e6000805900620d241a7826302660f2429288671072194c32b8655074610ec43e405b80620a3202cc31d054209ca02ac787018500763ce827a8003098412f801d0d2a000428e882e80030264130801d04be1a5441786f5105e007413086990002016402d82c7027202641308055003a185c12f8695105e0a34147829105b600ac16883b70ede101c28a85530ada11f4039850080b70074130882f0bc60754203857a80b307b4204400184c200742f1869900aa025c3c48059000206dc3cd405984c2007407c882e8003015404b8099003a1e242a7882f04e209b42a6835f04de0a442a982610bfe178c34c861704be1a5415e825d000204e4012805b092a125c0d2849d0dca145c02c83dd071a088414782d10a8a01e403d8551074a08dc06a838109f613e426d84f7087a0c6a138c01d04c2026412f828d0d2907b604c826104be007434a82e50aa90266130825f003a1a5441780550062026416282ef05e2215426886990bc61e2407cc1d50a91007641780f90aee007417682a304e2007a00ec01d0aee20bc02a81ed00620d3c04c82c505de0bc442a84d10612186c301883905110c26192882085131a7c2f3808d079d00762bb80f9105e007400f81ec803b00c400e41ed8aee03e4051882f0a961d2c18e85f50aee0b94144401f8146152c176826d054207b4184401d882215dc417834f0132007417682ef10aa20e41e8865a803b10442bb882f069e007404c83c505da0bbc178876908c6165442a8557003e164204cc82f04e20a8c04c401d8aee0d4419f834f105e0e6413687bf08c60bbc178885509a220e41ad801c81f3097c323882f01f20d9c17682a304e10d9e02a882f06de03e4249834f069200c404c83c505de0e2c42a82251072118c1e886190ce2199c32d836681f320bc02a828f05ca03e42dc82e510d20c1c136882881f320bc3ad882f051e0b9402a836f01f20b7c1df86f5019503e6417828f00aa0dbc07c860d1022015430e8619105e0efc1db83a90856113430d843b07f10fb6335856707d903e61478055105e0dbc146826d04de151418481030856114407c86550c420a9632982a50ab710ec32b42a5854a167207cc2610ac6156c2b380f90cea18a421d86728acf19ac333843b0cd10dbe37880a106a20a34136836f0611157e00687068aab0bb4144405584ba190412f864700aa147628e82e5054602643ad40558a3a01542aa8399063a232c2bb45558a3a0b9413880550aaa0b641d483068aab147402a82e504e221cc16b82a10e4a0c1a02ac51d05ca0974130825f0d2a1ca402a809905190fe62ce8563054b02ac2b7405584c2147412f869504ba1ca417282bd05420a9415188cb0bc61a6416383a1081217fc203856900aa04e40ea4055880e0a4440d83f90d5e01542a9451d8a3a0a3c2bb454b87260e64184451d905e15dc3b2876704e112ce1e8865b0039007e00f857e845b1fdc234822d0a39115610b862488570c9418344258ac2159c1fe855c8827)) (q (ReplayFast.packedGroup 6 0x194176873e865f05c4309430182e2198a16ec38d0d9a01f2075c85f01d5080e10986fa83530424401824f035106961a7805d034a199442f8203051d041e10287970355032e31380bd842e0b92000c1e30001007e3ba80a106a2217c378801f101a06141db80cb0179033e22f830f06f2115a03dc33102c500b602e834f06920a3a00fc6f1113e02841a88775101a007c03d802d020e033a16bc1e307190aee3cc80a3069e217c14681a705ae067408182ba85af0d3c42f828d119a0d3c33782df0b720db4197420783c611b41a041b385ae058a080c1a70de20d4442f810101d720dc1df82de816b004c38b403183660b3c3c7879d016a223c37882dd006102d61678149026609043ea81f3040e02d2069c0eb01a5052e192886680ff052c03f422d873e08b216dc30106b1032e2d680ca84b3028c16d410186a20a3c146801f0201084610884350ee60964227446780ba01e21f4c1e307010d2642f834887070fa40a1434987fa16e419782de85b717d41c187c0803f0d443ba880d003e00c41db82da80af0d4442f86f10142015a174c0a307061b7a16dc2db070616da03cc75b0eca0d240c2881105be0ba403c821088c70b543b3442182de10821cec33904da0e743fe402983ae078432b88830052205a220c64902e2190a1cec291088103d60cc839d01e9117615980110eed114601d85fa889b062404c4441862221c216bc3310f21024e169818d05ad00360068847110a13ac1d7809305bd10f61488024887700fc461442d853610b2218c491063d10b609f835a884b027c36d410784a2041a1eec2d307b910861fc810e867f0cfc458432f86960cbc1834415831a1702101c005030a1baa0b2c70f0e6e065c025820302ca07cc12185210e31040640686f10eea1afc01840bb81760404404441386721a9a189c4450625103e0f182e6854b0a940ce41b5829e201c15588470a460f9a013c6e9032e012c38781b5004e002a195c32b01a910260eb82e6871f053c1c743fd869e22b21fdc86107f312dc06a43f38d5a0c221f8c18d01310a8e1e2838a84ab0a1c28c407f80fe0a8c12a43ef83be07b21f6c4f10ed612ba1b9c6b5063905d60ba837280030004220429580020a521f4c0010fa10f7e00086b6868300041a043dd80021f121edc0010ea10f4e000853a87a3000429443cf800210521e6c001110d0f2e00088128787000422e43b580021f9a1d2c0010fe10e6e00087c6872f0004240438d800210b21c0c0010e150dce00086b286530004194436f8002213a1b3c00107f50d7e000885686b700042d8435380021fb21a3c0010f6d0c860008734863f000423b431d8002141218dc0010d550c26000850680070004001407d800201f2179c00109610b9e00086ba85cb000436742e186a602841b842d78a1e0e6a157c325044a21d413983a70a150a9615183250f621d943c2827285130c9428487c310ce0dca0cec19d03490a1e0008482850b0004360427588be218a138c13d040907a636b87bc829711143ad8271054e05341aa814b03d20c9c17a42718eca04cc291885483d307a412d8249026d09b645c826484c7000409981350312075c17086c508410986432844506d60fa212fc1df04090976003828d05ce0d543ab4255888a1f8c1f482510406026c41841bb802e11bc00b81bb0a261e4a11fc2d3031a0a1211bc00109750886222823e840b000439541ed800204ec395417982f2096a0eac001058613720e9c42b10ea1df432e83ab0e4905ce0008172837307240d541b78d5a1a941418851025106ae00087ea834b10ac3be880d07620a3a0cec34f06920cfc192886710420f220b1c0010841057e00b848e828700041e5410387860efc1c5831e81f3122406ac001093d030e0008039090902fe09981ad10c902b600086c6815711e409440a98c320b4c34b409d81fe022a04cc0010db9025e1cb80e881130ed42394083875e0f2203dc0bf0179016e000848480b300043db85110b61015e2dc830e80ab0d44044400184ba0004320401d81461be2000c0010aed00162188659086d00061e980050f3a0d3c02e800100b209ec13b8099012d001600083d3003a1c5402c8055000a1efc29282730546175431a87e10ca50016002876680ab0a3c002c3d300020014190877b000a00041e98321050e09ca002c00107a6016400e871500aa032c03c800506920a1c23183c905d60ba442a844d0965001600083d300f20164465801d0e2a0154065875b089a015c1e486eb0b720edc002870d04aa074c03d846708260a9432a400580020f4c02c875b089a007438a8055019600140fa83ed00b6005c35e88190f4a0744128819d0b0e1574055856a80b70e8c0544057853e0a3202ac00107a61c5402c835100621bc41db805510be0f2202ac3d30002016400e871500621bc41a8875b000a0c840c28525010604cc1d1857480630d440508054805b033c06582050185007600e802d00020f4c018877d0eb61c540af805b07be0274053825502ca02b4233816900ad02b6016800100621d6c38a815f003a02740538165051e065c0c2401d800200c43ad83d300b21df4444801d012f0c8404b409d800200c43ad802d07a61df40e98059111201ec044c0a10f2101ee25e85670b1500b61e9800100b200c43ad877d11121ef4292829f0642025c04487150792) (ReplayFast.packedGroup 6 0x3b602686da81d700ec200401f867a007a06dc29706121ab414187a70f99032e07a830c81870a5c2f640c185e20ec437b40b783de0c4a05ac2d30829022616987ac8103114c40a83bf1119019e00a8045058e019a03ec33505cd01ee10c87da80bb08f40994055843205b2016c2a9029a0004456844503fe10cc15381cf04561e341a282f50722039a00cc843000a00643138055001e00b40b8809f046e198a02ac00502160064313802d02e20152016c00f0df1001642186350032189c002801b0c8205c426a805d005a195c329888506620d5c31081df04d603b429e865480bb078402e865300f6221202ec04d05ca035410980ea8037000432840058032189c002863b0c6a19040b884d50cae17c400d87e90ca50016313863b0c6a108c002864102e21354329802d8fd217c2014c04d084900760f081628037221417e842f071d0066421802d0032006c06d8171003a1bfc05686b90c4200a43e7401d82e2157c21d805a8037006410b80010d92007200cc02d01a2017406d801b003201f4060863a80fb006c31d800101a2069c33f866d042e0c8200dc02d00ba036c0b880d1010218ec00d80c1016a06d403e4081805a195c10b837f064101763408217036a1a3c20483d2803319840d3865e800b006400240558d02069c33b401d85ca1a4c1cd82e70786198c0eb846b003900b64218001005a1a32018c19503d500b600081710286157c22c85fe803b0d5c21b4019910a0aac423803105f900362658442800b000444282ab108e0ccc17e814f100e02dc0068742800301540008019069e2324466879d0f320a3437787fb06ea001400e83fd054a20dc0d38301046e020200ec375005900160008019069e0a3446488cd0ff6173c1ba87990012007400282f700ba2214387830102e21a0433b83ef0bb902060b88680805b001417b802c803b111c1918307072a107c0e7885d049e088c23a816d086e065c0f84005800a0074229407d8fd2199a018c14f100e1c8401840198032195a030c3810c4d006631080cb0112018403e81e30002012c17280d5040a084c253848902721d7c0c4816d0102040400080a30dde1e4400c83310f2a0f5a040c84705560b5425140618002032c03080c303ea020404481e30356070c09282cb08da150c2e1412580261eaa030c1e305ce18ec10980010096065c39b880b02da07cc38c883d00c21bbc080c2170c4d032e065862081d7122425b813d024a043c0c488d2819703ac065807d83c201f2065c0eb03c2000408081f5040a1ea4040819d0cf611b4065419d827a194a075c001020203ac330410181860592075c1e30002040406180ea8203078c000816501d707d43d4808108da1a1c065c4070b89030e02581970e1e1cdc0d3880b03e608ec12186fb04790226000888f08c609641528001111e118c1088764810311fc044828e80af077c1c0403782720a441ad4031810200da015c03d00b5007e236862e803b094423a40018056000430e81a50056000430e834f065e1e42000c02b0002007c00e860c800300ac02b860d049600ac30c802b00ae1834018861103c2028400083090d4a1e0c2e5800f0196002a018c0010062040202bc02b00ae18440f1800100fb06cc11b405783c6000401881a700f603aa015c0570056007c13481a50cd5015e01581a50cae00ac00ec1e30002005c1738217003a189a016c11d103211240e8402b80fa00ac061802d00ae19aa061c255018501f603e80c3800200ac01880c304961982061c02b000200c4016868b03c6030c0d580cf802605fc3a7402b833a00ac02a83010f3100ae067802b00020fc40a181390fca0e94302419d80fa00aa067c255005502d62ec855f0bed00ae01580b50d021a2c0b88798816b000415d869300020aec06a81430652212c313803b016a1812015c0550056033c3308687040e1a22067c4230002069c0758331019e159c1a940eb81d60a3a067c19d000100ae015866108da078c18480ad081e058c0d5852d0a82085c19881c30852189c21c80a3019e106a015c001034e00ac198819d0cc6199c2ec829d04c604e41ad419d85ae189c05a805b00f300ec2f8402b851e20dc42f85b9067d0006015846700f2000401581a50c3a183c30c8611027a035424481e5003e1832000c079005600040d2861c800301e4015819d0c36186403c802b003e18341318139000101e616e80790056069433f407988460b74015801f00f219ec0ce867d040e197a16ec2690056069403c802b034a067435186a107f6210c2f44269859201340518057001609a431042c98706189a015c02b00ae1882015c02b0f3a195c134c1e30367001c0d9425583c20ed20b4c75507c901a610b8254805700ac03480a30142189c0b4860d1166198a0b4c607007e085c1cb863a8197013406541358076016a061c0d500b6122401d86d10bf101f60ef83b4805718d401580690146189c21d80c3087602841a788cd051a217c16882910b720c04197807d060e0ca40c48311063e138409986c304d204e442985fa81870be44608657050e132410b87a280d3030c00540658656186a015c2f90e0e230438387170c4e00ac0b8867680570194146828f10be0b440c2832f007e01f41438189096a04cc164813900561f5c382406580120cc4197838d05ba075c1688135026e0a2c015816900d2)))) (q (q (ReplayFast.packedGroup 6 0x135c0ee81d90c4e151c2168059015204e4091815100d620641af819304b60b4404e408f8036117400b801b02ae1ddc22282ad10f6032c0e6827b09c60c9c198809b0cba075c238817901b901ae0aa81ca808f011c009806a8037023c00d80e9019e1952074c017011317c40a1823700b60e942d78607117a1bfa00dc01b0112023e092881d0fca074409c82230211022632a808f0112033e32083170be2075432040898c8e023c067800f08b6022431380290c41023e32380cf001e023c32086510be203540a1852b074a03a2047c0cf011e194c007823707ba23043ff8606819f033c32381270be2005c1e5845b028622f407586ff0c0d033e0678647024f19042f880c10ba9033e32380170be2175413283cb0942230437f860700760b4c255406b824a207403540bb819e0c6405d408f802e1c040ac82e3056605f410580348087010c047409180260242089c6b10c0d00ae01586268213113437d410186fe189a07fc0ff010903be412882704f500ae01585fa81db118420b80ac81d3189c377860681c30dfc1f640d182b209843804059880e049c1ad805907b2062c14c81770581033606482b8819708b415b841881930efc1b4838b0855031e00b84be800b04fc00240c383be06da060c3730e7502fe02688d08177035404c84cb0312080c0df40ab83be02aa05bc43b0c4d02a611b85d88123060c08d4089861202b427886ad01990176025805c80ff0004123405f813e017a03ec3c70181019e1e2806680eb0eec00140718176000a013c027000501be03e800280cb0c94048403f8e360382019c24f021100961d681088007000c31a4015867a13143d140038c0e00cc0018025002a01942de803f0076189c3f785f080cb18f401f84510fde189a019c025002a000c019805b00761a342ff82d30bda0a5414881010d3100ce01280150006190418486ad03ca02244228657017e194a012c015004a01bc019801100ca0c9413c82910f020af418e8619090e146c15f406580ca01be00a802500ea0b22012c607002a000c012806f00e2135406888be80e31354068826509ce0b4c45288bc80df032c00140258ca2009400a800300b600e401d84250db60e742fb4025800611ec31e40158c0e01bc00a807f004a000a030c44508320bd42324025804a028c03040258146142419886a6802b000c037807f0ca201c406480c700b600ec01280c3002a02dc16987310c41005613e868f0c0202a400a87310a72199a063c0d10286016c16984e700761cc4063860507ea14bc34940c98286139c044407185a61a9c18d873106620cdc23e85d90bd221b40f788ae804b050c273849702820a6c0128071050101be303832b00de179c001807f01460c2402d86ad0076031c301852f0d2101be303806f00060324074868d0186178a074c12102860b4c0e484e7011222943e5828503561b0c1198215022604440d181fb03ce133426940c98d22030c2f3406f81920054076800300de178c1fd84610bda1a641e78291087203a2037c00300fe005429c80ef024201ba077c4130bb1032607680030242072407780c900de17fa077c0c90b8d03b603f80ed002a14e4001869b082619a2076c0030c0600ec31e40e9862a09da037c46103920b4c2f686a700de1cc414281ab079e0d8419b81fc819300ec0ba40c785a6032203fc2c90c0d000e001863480eb028c07640038006191a037c3f9108100b622081db0c7d008e0f181b28007000c3034005853a125c26f802500a2207a001c00500de01fc00d8133043e05c401182a9000600e401d803f0c4e17c432a88ad088a0fdc0168355054e053c0c8876c8007087c1438003096a13243c581bd0622070c07786548047008c32b406f80fe1902002c00500fe19042ea80e90ca5008e236814304c60c6c02d8173092e129409c847d038a071c01182d100e210f4145402388060ffc03a806f031e068429a8023004a12a4063408d80760232074c141053a050c06a831d09be12dc243837680ff04d424780150eb61d941d78331000203a416f807f10420a9c1888439029a0d4c34e414d85f613b427a852d000600ec2138604826b04cc09a85f1029a016c01f8627013e194c000814103ca0d6c3dc829104ba091a099c0050ba903ee00a84be811b023421840e980021d6c3b2832d095902ee31a819700961cdc38781d7027206d406a40618c82036c2ea405f81f6037a013c07d00c2009c0508164804f01f4000873702ca009c02f80ba80c318d403e819700961cdc387813900c202843a482390381018639b81d7032e201c03e80610096002c0cb880b0e6e000402f80e9026507ae1b9881e83cb0cac32a41c1884205b20dac2e7096e084c10441b38676058a099c1b301f604ca0d9c1370e92090c099c0490f920214357813281d307cc10d80e880fb194431a804b032e1cdc38781d702721f2c361810f02de01f20d2c0ad0d72085c0e0887f078505a60b483e6829f13f412240bf829e213415a80be833b17bc088417b802212fa074c19706f60f5c0bd80ff1016096a048c74109860bd4234407b809a01ec074405f809a017c07d809100b9032e279862681231ce407d80cb07521ba404882d8833309e4176885a80bb065c02e405f81f6151c39e86e905d6017c16c83850331053600a87068203201c0a7889b035a0f9a07ac3f30e99) (q (ReplayFast.packedGroup 6 0x1561488871062201260248007091e191a024c02b083a006a023c01b05f2001c3c7806e806f006c17c8036803f00ac1ce801b803600ac02b88be803718ec32880710146007c00d802f0c59006e31d80070ca2016402380710f1e007c314802b01460cf400d87590c56000c311401f8ca20164023863b0056085c00f8071005e195a023c0a3000200ac31c86250c6600bc1f4864e807b001c389402f800e1e3c0048161005e046c08f8823007a093c0e6822302da04b440a8081013611d201ec16107c500de03780278056029c0134031880e04f445583d906c610fa015c8c10056001431a88bd079a02b4006c00d0ca900ae31d802b0c42028403780070f1e069c01e80890e1a0a4409c8049006200dc3048047011a1802023c0070f1e179201ec03d0c8d00c6050806f034e00c40234049814201bc0d381970e6e1e7c05c875300ba049411186fa807b1884050806f034e188405088bd00de001c3c780490d32178c14d835b00b604e401e87e50bfd012645e83650c4222f41bf802b02861b64273831110e20a4414082d30cae22a4303402b80921884050806f013e01540158031806201d202ac0a100de069c004809f005605fc092881d008e07440cb822302d901260ed88c0804f1c3400080a5004e08ec10c8752804f00643868001014a009c0248145000e01541de8067030a0a3c0d480e301e203ba02ac0490e1a0514044829f0542001c1e4805501c6017c0be817f01dd017e0038009023e05b43f986e1032a01d202ac3b707660a3a024c089053e0a8400385030121009e0a28161000e00240cb80430ea61234013817f015d010e0be8054806f022401b870c805f05f41f140278092066c07f401b867a0f4200ac82d07c9000e1928001002a000c43a850908561dec05080a3072601640648635005e08b4021838908320f843f2400380360054001832500be009c1de83c1074e089402c8635045a0b3410787e480bf0da41a18061055d009e001801500020d7405080c7004d006e00a8003064a14940134015864a0054050830b01f60cc41a6801b055e189c06a805f0522107c14181c309ca1ae4039405f802a0284192830b069a03ec000862701aa033420f81c300d1006e090801500be0c94050830b06860d343e185cd0db60014001800105d20f2400d82ad04e60bbc18a86cb089605740d7825700ca13fc20f405f864a0284185834d01f61f0c00185cd0fea1c9c06a84650b5608bc02f8636802b0484001832500020184021871100d60c9409080430e220184002863500060abc3138291042e005409d80ab0c41005610b85e9002a1762035c0050c6a01ac09d85db017a1782035c61f08aa02aa021c06100061734192800105120abc0038781008610ac36980c10152021c10687f700cb20d42d5863680870abc0018289000e1e0417685cd064a00043fa814b06d203cc23480d30fee0ae411380430c6d018600183250002028c17484bf0f860c2c1d3835d078e0da43bf4003864a000c05180610002031c31a830b066205ec174807d0ff217340358859083e073c42e86e104460192035c3250006028c0308001018e18d4185833102f61ed403e87f90b9a1d1423285ab045e019606f816d01ee062402c80650462033c3b8406580d60262001c3250206000c0e984c30696019406a4003864a1fe408182af0b9a03441a581b101aa216420c841f085e035c40287a10742000c39b80dd0c6a189c0e7885d00b2093c111810502da032c0c480d90002191a06cc32503ee13a424487df0fb1000e00082af020603441a580d705da0ae413783250362035420f88590ff2173400180d9039e0376002863a81b308a4111863681af0c940008779054614ca06ac2af01a614dc3bc40d3900a0e7c3d040d182060abc19287f900021424215877b000e1b4c28180c10e4a02a404383ab0006034423485ab0301034642c841f086e21bc0f882410daa093c37d81ce819f199c14d85d8819b00f42fe402f85da203c0d382b88007000c3ee81470e8e00ba065c0d301ae16cc06c85b48183028c1c4830481770724179402581ce009406f409d83121bca03fc8370f5e01fa041c89710760b7c1df8083106d024607284ef0f65023e04b80e7070a224a022c0450e05022600081e900dd01d60098747081a0242007c1470526003c08e80750402065c097406380b218d2017c063005d01f605180fa80db08540e381be80d704f409d85de80b318ec0858070804f009c31d401d8226175200dc3a707920d7403e806c801b085c0704005803600140068059003600142f8815f0c820b0c0ea814306360c4426f850d04ce0a4414685270662007432b4059800a006c02c800d8026035400680cb0cad016632385f100b21904060806b001e1752035c0050036030406a85d5001a034432b40598c8e001400d806b0ca206ec0478656800b02ec32985f100b200642ea814300b6022400280170c81016632985f10c8e01642df864080b317c40a183dd09ce181c04e80590ca1032e065844504a6033c09280cd0df5033e1208248819b1b5411040cb8026055c0c18091023e054c39940a9897e1e0419283d501460b140668278813b005c00d8781064a06640fb406b802e12fc3c083250562028438f82790e221c94065842b088a0d7202cc04b0376005c00d841107720c24083803d0d4a) (ReplayFast.packedGroup 5 0x61c023816c804b07c44674023809a00fc01e8033104900860008005016e0e2401183df0662182c11f8498803f0c6c23e86070cae02d4323401b800e001431a80270006001c2ea83090d4a0c74361813b0fa621da00bc31d0d86001c41585d4802b001c00580050c6a17cc18e86c3002a012c01a882b0bad005600581430be60e9430440138016194c0098003000e001431a80150e121c4415e83110caa0dbc076810d07e100560038013031a001431a83db0ba9004e0178606801f067c00380050c6a0c0c027818d00820932005c007000a18d409e8099063a1b0c087819f0222087413881f9090e08d40e481e1099e122c018400780b6018c01c80070026002a003c63b0072001c05b8197004e1c3c08a816d0426102439b40078c76058401c800702921f94007817d02ce005412d81950262090c0214015802a20b41b58800801f18ec00381490e1e058401c8119001e0b3c1be853f022e1b54100825b10f208ac0108025003e03f440188a702d206b41e283c700560e1a007c195017d001e31d8039034e001c00780450016005c2f8803b0c32172c30982c303d5003e0b08197003620cc24640078c76003c00381150e1d003e31d817f001e0584205817d02de025403c86190bd6101c1a382c300a6014430985a9002e03ba003c0070dd901160038044808f001c0474025800e009200ec0070039010e0038096807f001c01f403d800e01ea01bc00701b500d600386da805f001c260402d800e0dc2015c0071121009e00386fe8047001c1874021800e037a005c0070015007e00380e6802b051400a401b809a010a004c55f000f007c31d8007006e00ac0538007005a008c3a481370472006c17c806f034e008403f83c7007a090c0048027010a1bec3914027800e006c17c806f034e00ac053802d004200ba011c027000e008400d82f900de069c011802b014e00b4017c07f078e020a013c01b05f201bc01e812d0e6d008e00d82f900de009c003c03500360be4037802f000e00ac011864e806b18ec00fc01f04be00aa00fc0050242001c01083a300aa04f400c864a800f00d431d801f000d00d600f801b0042076c01a80470c8a00ac00d833901e9011e00d81db0ba100d600d82f9034e01ba016c01b05f200bc0374021808e18ec07c8049000e00ac0ef80050036076c17c81290c6200b409d80190ba1001e01581df01f204ac094814302720624015801b0672077c0ed80070012139c2528283114a02cc058829105a203dc03b80c50042022c01a85c880ab001431a404980aa001c247800500ae01243194057803609b4015404980920c44388802b000e123c0ef81ed0ba5))) (q (q (ReplayFast.packedGroup 3 0x440018007000a18d432080010c8e0c6c23e8007016a195400e85f106060b0c0ea82f304ea0d9a009c29106121a940568531063611f423681e107d6058c202827f07fd002600380050c6a002418180ba8013004400485d48023001c00286350022001c09d831d0d862202008c007000a18d4000800b0022192c32681ed03be078430f82e10c9d004600180370c81000e00380150022004c00286350baa001c09d8003000a0c7400b86c30339005600980070002001431a80150036009c00f82b30e12001c3888399059a0bbc1f3815b02720c54224871f00060004002812100420134014802305b60094127821b104e) (ReplayFast.packedGroup 2 0xc32b83090126181c35286ad015a13c400482910022075c45d872d0ec20cc40b5875d05fd004609481b90272213432a400986121ab413687710502188419882d10e5a147c0eb809c80070c2435680130f25000632880010c8e001c00180090016194c32a8657005a0b8422283310612030c31040038012)) (q (ReplayFast.packedGroup 1 0x642ea813b03da016c3b18099022207740ec800f03920032001c0070002001431a80ad09e2002c32980030cae0024080862705fe0cc40d24009800e) (ReplayFast.packedGroup 0 0x38001000a18d405686b9063a1b0c03680030c8e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14205 : (runProg 6 (evenMask 217) (s14205,get4 s14205 0) p14205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h57 h67 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u16 := (R (R (R (R Z6201 u10 10) u37 37) u74 74) u101 101)
  have u80 := (R (R (R (R Z6202 u10 10) u37 37) u74 74) u101 101)
  have u64 := (R (R (R (R Z6203 u10 10) u37 37) u74 74) u101 101)
  have u128 := (R (R (R (R Z6204 u10 10) u37 37) u74 74) u101 101)
  have u25 := (R (R (R (R (R Z7240 u10 10) u37 37) u74 74) u89 89) u101 101)
  have u54 := (R (R (R (R (R Z7267 u10 10) u37 37) u74 74) u101 101) u118 118)
  have u55 := (R (R (R (R (R Z7268 u10 10) u37 37) u74 74) u101 101) u119 119)
  have u61 := (R (R (R (R (R Z7271 u10 10) u37 37) u74 74) u101 101) u125 125)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s14205 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u96 Z1440 96),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z7010 u37 37) u101 101)⟩,⟨Z336,(R (R Z1788 u3 3) u51 51),Z3324,(R (R Z7589 u37 37) u101 101)⟩,⟨Z768,Z2110,Z3762,Z768⟩,⟨(R u85 Z1129 85),(R Z2317 u37 37),Z4335,(R u85 Z1129 85)⟩⟩,⟨⟨Z161,(R u32 Z1533 32),(R Z2998 u114 114),(R (R (R (R Z7180 u10 10) u37 37) u74 74) u101 101)⟩,⟨(R u65 Z447 65),Z1846,Z3388,(R (R Z7806 u37 37) u101 101)⟩,⟨Z936,Z2167,Z3821,Z936⟩,⟨(R u32 Z1210 32),(R u112 Z2389 112),Z4711,(R u32 Z1210 32)⟩⟩,⟨⟨(R (R Z218 u21 21) u37 37),(R u96 Z1603 96),(R Z3077 u64 64),(R (R (R (R Z7249 u10 10) u37 37) u74 74) u101 101)⟩,⟨(R Z563 u67 67),(R u54 Z1941 54),Z3506,(R Z563 u67 67)⟩,⟨Z1005,Z2218,Z3870,Z1005⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2474 112),Z5459,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z285,(R u49 (R u1 Z1679 1) 49),(R u61 (R u54 Z3163 54) 61),(R (R Z7324 u37 37) u101 101)⟩,⟨Z666,(R (R Z2029 u101 101) u119 119),Z3641,Z666⟩,⟨Z1039,(R u48 Z2247 48),Z4107,Z1039⟩,⟨(R u25 Z1375 25),Z2674,Z6854,(R u25 Z1375 25)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1450 96),(R (R (R Z2887 u118 118) u119 119) u128 128),(R (R Z7047 u10 10) u74 74)⟩,⟨(R Z349 u67 67),(R (R Z1812 u97 97) u115 115),Z3328,(R (R Z7609 u37 37) u101 101)⟩,⟨(R Z775 u80 80),(R Z2131 u97 97),Z3769,(R Z775 u80 80)⟩,⟨Z1148,(R Z2343 u101 101),Z4411,Z1148⟩⟩,⟨⟨Z182,(R u96 Z1556 96),(R (R Z3021 u51 51) u57 57),(R (R Z7196 u10 10) u74 74)⟩,⟨Z518,Z1852,Z3434,Z518⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2179,Z3847,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1232 96),(R u112 Z2429 112),Z4764,(R u96 Z1232 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1607 96),Z3087,(R (R Z7258 u10 10) u74 74)⟩,⟨(R (R Z612 u74 74) u80 80),(R (R Z1971 u101 101) u118 118),Z3560,(R (R Z612 u74 74) u80 80)⟩,⟨Z1019,Z2226,Z3987,Z1019⟩,⟨(R u25 Z1316 25),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z6738,(R u25 Z1316 25)⟩⟩,⟨⟨Z296,(R (R Z1736 u2 2) u50 50),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z7374 u37 37) u101 101)⟩,⟨Z670,(R u112 Z2064 112),Z3651,Z670⟩,⟨(R u117 (R u85 Z1072 85) 117),(R u112 Z2273 112),Z4175,(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1395,(R (R Z2678 u114 114) u115 115),(R (R Z6861 u37 37) u101 101),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1457 96),Z2946,(R (R Z7099 u37 37) u101 101)⟩,⟨Z386,Z1818,Z3351,(R (R Z7745 u37 37) u101 101)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2136,Z3793,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1175 85),(R u112 Z2375 112),Z4575,(R u85 Z1175 85)⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1561 96),(R (R Z3046 u115 115) u121 121),(R (R Z7205 u10 10) u74 74)⟩,⟨(R (R Z536 u3 3) u9 9),Z1858,Z3488,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z984 u81 81) u115 115),Z2189,Z3855,(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1241 96),(R u112 Z2433 112),Z5058,(R u96 Z1241 96)⟩⟩,⟨⟨Z251,(R u96 Z1644 96),(R Z3103 u128 128),(R (R (R (R Z7265 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z618,Z1977,Z3613,Z618⟩,⟨Z1027,Z2230,Z4031,Z1027⟩,⟨(R (R Z1356 u74 74) u89 89),Z2646,(R (R Z6754 u10 10) u74 74),(R (R Z1356 u74 74) u89 89)⟩⟩,⟨⟨Z304,Z1756,Z3256,(R (R Z7462 u37 37) u101 101)⟩,⟨Z707,(R u112 Z2071 112),Z3703,Z707⟩,⟨(R u54 Z1108 54),(R u112 Z2280 112),Z4247,(R u54 Z1108 54)⟩,⟨(R Z1407 u89 89),(R u54 Z2750 54),(R (R (R (R Z6909 u10 10) u37 37) u74 74) u101 101),(R Z1407 u89 89)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u85 Z1500 85),(R (R Z2993 u114 114) u121 121),(R (R Z7146 u37 37) u101 101)⟩,⟨(R Z403 u80 80),Z1826,Z3366,(R (R Z7797 u37 37) u101 101)⟩,⟨(R (R Z931 u81 81) u114 114),Z2150,Z3800,(R (R Z931 u81 81) u114 114)⟩,⟨(R u85 Z1188 85),(R u112 Z2385 112),Z4615,(R u85 Z1188 85)⟩⟩,⟨⟨Z194,(R u96 Z1599 96),Z3052,(R (R Z7218 u10 10) u74 74)⟩,⟨Z550,Z1869,Z3498,Z550⟩,⟨Z989,Z2204,Z3864,Z989⟩,⟨(R u96 Z1247 96),(R u112 Z2437 112),Z5202,(R u96 Z1247 96)⟩⟩,⟨⟨(R Z269 u2 2),(R u96 Z1652 96),(R u61 (R (R Z3127 u53 53) u57 57) 61),(R (R Z7272 u10 10) u74 74)⟩,⟨Z634,(R (R Z2024 u101 101) u119 119),Z3619,Z634⟩,⟨Z1031,Z2237,Z4047,Z1031⟩,⟨(R u25 Z1362 25),(R (R Z2650 u50 50) u51 51),(R (R Z6771 u37 37) u101 101),(R u25 Z1362 25)⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1762 u97 97) u114 114),Z3320,(R (R Z7539 u37 37) u101 101)⟩,⟨Z735,Z2083,Z3737,Z735⟩,⟨(R u85 Z1122 85),Z2295,Z4287,(R u85 Z1122 85)⟩,⟨(R u32 Z1414 32),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6963 u37 37) u101 101),(R u32 Z1414 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R u96 Z1444 96),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z7013 u37 37) u101 101)⟩,⟨Z346,(R (R Z1789 u3 3) u51 51),Z3325,(R (R Z7597 u37 37) u101 101)⟩,⟨(R Z772 u80 80),Z2113,Z3764,(R Z772 u80 80)⟩,⟨Z1133,Z2328,Z4355,Z1133⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u96 Z1546 96),Z2999,(R (R Z7192 u10 10) u74 74)⟩,⟨(R u65 Z450 65),Z1847,Z3427,(R (R Z7815 u37 37) u101 101)⟩,⟨Z941,Z2168,Z3823,Z941⟩,⟨(R u32 Z1212 32),(R u112 Z2390 112),Z4715,(R u32 Z1212 32)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1604 96),(R Z3078 u64 64),(R (R Z7250 u10 10) u74 74)⟩,⟨(R Z564 u67 67),(R u54 Z1943 54),Z3553,(R Z564 u67 67)⟩,⟨Z1016,Z2219,Z3872,Z1016⟩,⟨Z1307,(R u112 Z2477 112),Z5679,Z1307⟩⟩,⟨⟨Z289,Z1712,(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R Z7354 u37 37) u101 101)⟩,⟨Z667,(R u48 Z2041 48),Z3644,Z667⟩,⟨Z1040,(R u48 Z2259 48),Z4111,Z1040⟩,⟨(R u25 Z1376 25),(R (R Z2675 u114 114) u115 115),(R (R Z6856 u37 37) u101 101),(R u25 Z1376 25)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u96 Z1451 96),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R Z7050 u10 10) u74 74)⟩,⟨(R Z352 u67 67),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3333,(R (R Z7610 u37 37) u101 101)⟩,⟨Z883,(R (R Z2133 u97 97) u121 121),Z3771,Z883⟩,⟨(R u55 Z1155 55),(R (R Z2345 u101 101) u125 125),Z4459,(R u55 Z1155 55)⟩⟩,⟨⟨Z186,(R u96 Z1557 96),(R (R Z3023 u51 51) u57 57),(R (R Z7199 u10 10) u74 74)⟩,⟨Z519,Z1854,Z3445,Z519⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z2184 u74 74),Z3849,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1235 96),(R u112 Z2430 112),Z4921,(R u96 Z1235 96)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u96 Z1608 96),Z3093,(R (R Z7259 u10 10) u74 74)⟩,⟨(R (R Z613 u74 74) u80 80),(R (R Z1973 u101 101) u118 118),Z3561,(R (R Z613 u74 74) u80 80)⟩,⟨Z1022,Z2227,Z4011,Z1022⟩,⟨Z1348,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6740 u37 37) u101 101),Z1348⟩⟩,⟨⟨Z298,(R (R Z1737 u2 2) u50 50),Z3211,(R (R Z7375 u37 37) u101 101)⟩,⟨Z671,(R u112 Z2065 112),Z3697,Z671⟩,⟨(R u117 (R u85 Z1083 85) 117),(R u112 Z2274 112),Z4199,(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1403,(R Z2680 u114 114),(R (R Z6893 u37 37) u101 101),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1466,Z2958,(R (R Z7129 u37 37) u101 101)⟩,⟨Z392,Z1819,Z3352,(R (R Z7746 u37 37) u101 101)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2138,Z3794,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u85 Z1177 85),(R u112 Z2376 112),Z4579,(R u85 Z1177 85)⟩⟩,⟨⟨(R Z190 u67 67),(R u32 Z1573 32),(R (R Z3047 u115 115) u121 121),(R (R Z7206 u10 10) u74 74)⟩,⟨(R (R Z538 u3 3) u9 9),Z1860,Z3489,(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2193,Z3860,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1242 96),(R u112 Z2434 112),Z5091,(R u96 Z1242 96)⟩⟩,⟨⟨Z256,(R u96 Z1645 96),(R Z3104 u128 128),(R (R (R (R Z7266 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z621,(R u55 Z1996 55),Z3614,Z621⟩,⟨Z1028,Z2231,Z4035,Z1028⟩,⟨(R (R Z1357 u74 74) u89 89),Z2647,(R (R Z6755 u10 10) u74 74),(R (R Z1357 u74 74) u89 89)⟩⟩,⟨⟨Z308,(R (R Z1759 u97 97) u114 114),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z7465 u37 37) u101 101)⟩,⟨(R (R Z720 u74 74) u80 80),(R u112 Z2073 112),Z3704,(R (R Z720 u74 74) u80 80)⟩,⟨(R u54 Z1113 54),(R u112 Z2281 112),Z4251,(R u54 Z1113 54)⟩,⟨(R Z1409 u89 89),(R u54 Z2754 54),(R (R Z6911 u10 10) u74 74),(R Z1409 u89 89)⟩⟩⟩,⟨⟨⟨Z141,(R u85 Z1506 85),(R (R Z2994 u114 114) u121 121),(R (R Z7149 u37 37) u101 101)⟩,⟨(R Z404 u80 80),Z1828,Z3373,(R (R Z7800 u37 37) u101 101)⟩,⟨(R (R Z932 u81 81) u114 114),Z2157,Z3810,(R (R Z932 u81 81) u114 114)⟩,⟨Z1191,(R u112 Z2386 112),Z4679,Z1191⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1600 96),Z3054,(R (R (R (R Z7219 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z557,Z1870,Z3500,Z557⟩,⟨Z992,Z2205,Z3866,Z992⟩,⟨(R u25 Z1255 25),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z5211,(R u25 Z1255 25)⟩⟩,⟨⟨(R Z270 u2 2),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u61 (R (R Z3130 u53 53) u57 57) 61),(R (R Z7275 u10 10) u74 74)⟩,⟨(R Z641 u9 9),(R Z2025 u101 101),Z3620,(R Z641 u9 9)⟩,⟨Z1034,Z2238,Z4055,Z1034⟩,⟨Z1370,(R (R Z2651 u50 50) u51 51),Z6784,Z1370⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1763 u97 97) u114 114),Z3321,(R (R Z7540 u37 37) u101 101)⟩,⟨Z761,(R (R Z2107 u9 9) u57 57),Z3741,Z761⟩,⟨(R u85 Z1124 85),(R u61 Z2307 61),Z4299,(R u85 Z1124 85)⟩,⟨(R u32 Z1418 32),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z6993 u37 37) u101 101),(R u32 Z1418 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1445 96),Z2840,(R (R Z7014 u37 37) u101 101)⟩,⟨(R Z347 u67 67),(R (R Z1791 u3 3) u51 51),Z3326,(R (R Z7605 u37 37) u101 101)⟩,⟨(R Z773 u80 80),Z2116,Z3765,(R Z773 u80 80)⟩,⟨Z1138,Z2334,Z4363,Z1138⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1548 96),Z3018,(R (R Z7193 u10 10) u74 74)⟩,⟨(R (R Z455 u74 74) u89 89),Z1848,Z3428,(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z958 u17 17) u51 51),Z2170,Z3830,(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1216 32),(R u48 Z2405 48),Z4723,(R u32 Z1216 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1605 96),Z3080,(R (R Z7251 u10 10) u74 74)⟩,⟨Z565,Z1963,Z3555,Z565⟩,⟨Z1017,Z2223,Z3875,Z1017⟩,⟨(R u25 Z1309 25),(R u112 Z2478 112),Z5704,(R u25 Z1309 25)⟩⟩,⟨⟨Z294,Z1723,(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R Z7370 u37 37) u101 101)⟩,⟨Z668,(R u112 Z2058 112),Z3647,Z668⟩,⟨Z1041,(R u48 Z2260 48),Z4115,Z1041⟩,⟨Z1380,(R (R Z2676 u114 114) u115 115),(R (R Z6857 u37 37) u101 101),Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1452 96),(R (R (R Z2890 u118 118) u119 119) u128 128),(R (R Z7060 u37 37) u101 101)⟩,⟨Z354,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3337,(R (R Z7741 u37 37) u101 101)⟩,⟨Z894,(R (R Z2134 u97 97) u121 121),Z3773,Z894⟩,⟨(R u55 Z1167 55),(R u48 Z2361 48),Z4503,(R u55 Z1167 55)⟩⟩,⟨⟨Z187,(R u96 Z1558 96),(R (R Z3025 u51 51) u57 57),(R (R Z7200 u10 10) u74 74)⟩,⟨Z522,Z1856,Z3446,Z522⟩,⟨Z967,(R Z2185 u74 74),Z3852,Z967⟩,⟨(R u96 Z1236 96),(R u112 Z2431 112),Z4940,(R u96 Z1236 96)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z3099 u128 128),(R (R Z7262 u10 10) u74 74)⟩,⟨(R (R Z614 u74 74) u80 80),(R (R Z1974 u101 101) u118 118),Z3572,(R (R Z614 u74 74) u80 80)⟩,⟨Z1024,Z2228,Z4023,Z1024⟩,⟨Z1351,Z2628,(R (R Z6750 u10 10) u74 74),Z1351⟩⟩,⟨⟨Z300,Z1749,(R u61 (R u55 Z3222 55) 61),(R (R Z7403 u37 37) u101 101)⟩,⟨(R (R Z697 u10 10) u16 16),(R u112 Z2067 112),Z3699,(R (R Z697 u10 10) u16 16)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R u112 Z2275 112),Z4239,(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1404,(R u54 Z2748 54),(R (R Z6902 u10 10) u74 74),Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u61 (R u25 Z1473 25) 61),(R (R Z2968 u50 50) u57 57),(R (R Z7137 u37 37) u101 101)⟩,⟨(R Z400 u80 80),Z1821,Z3353,(R (R Z7769 u37 37) u101 101)⟩,⟨Z921,Z2141,Z3795,Z921⟩,⟨(R u85 Z1185 85),(R u112 Z2377 112),Z4583,(R u85 Z1185 85)⟩⟩,⟨⟨(R Z191 u67 67),(R u32 Z1577 32),(R (R Z3049 u115 115) u121 121),(R (R (R (R Z7207 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z541,Z1863,Z3495,Z541⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2202,Z3861,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1244 96),(R u112 Z2435 112),Z5097,(R u96 Z1244 96)⟩⟩,⟨⟨Z261,(R u96 Z1648 96),(R u61 Z3108 61),(R (R (R (R Z7269 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z622,Z2010,Z3616,Z622⟩,⟨Z1029,Z2232,Z4039,Z1029⟩,⟨(R (R Z1358 u74 74) u89 89),Z2648,(R (R (R (R Z6756 u10 10) u37 37) u74 74) u101 101),(R (R Z1358 u74 74) u89 89)⟩⟩,⟨⟨Z314,(R Z1760 u97 97),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z7466 u37 37) u101 101)⟩,⟨(R (R Z723 u74 74) u80 80),(R u112 Z2074 112),Z3706,(R (R Z723 u74 74) u80 80)⟩,⟨(R u54 Z1114 54),(R u112 Z2285 112),Z4259,(R u54 Z1114 54)⟩,⟨(R Z1410 u89 89),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R Z6914 u10 10) u74 74),(R Z1410 u89 89)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1530 32),(R (R Z2996 u114 114) u121 121),(R (R Z7150 u37 37) u101 101)⟩,⟨(R Z405 u80 80),Z1834,Z3375,(R (R Z7801 u37 37) u101 101)⟩,⟨(R (R Z933 u81 81) u114 114),Z2164,Z3813,(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1199 u119 119),(R u112 Z2387 112),Z4683,(R Z1199 u119 119)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1601 96),Z3067,(R (R Z7221 u10 10) u74 74)⟩,⟨(R Z560 u67 67),Z1924,Z3503,(R Z560 u67 67)⟩,⟨Z993,Z2209,Z3868,Z993⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u112 Z2472 112),Z5217,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z277,(R u49 (R u1 Z1669 1) 49),(R u61 (R (R Z3131 u53 53) u57 57) 61),(R (R Z7299 u37 37) u101 101)⟩,⟨(R Z644 u9 9),(R (R Z2026 u101 101) u119 119),Z3632,(R Z644 u9 9)⟩,⟨Z1036,Z2240,Z4067,Z1036⟩,⟨(R u25 Z1371 25),(R (R Z2652 u50 50) u51 51),(R (R Z6840 u37 37) u101 101),(R u25 Z1371 25)⟩⟩,⟨⟨(R Z326 u3 3),Z1765,Z3322,(R (R Z7543 u37 37) u101 101)⟩,⟨Z763,(R (R Z2108 u9 9) u57 57),Z3756,Z763⟩,⟨(R u85 Z1126 85),(R u61 Z2311 61),Z4303,(R u85 Z1126 85)⟩,⟨(R u32 Z1420 32),(R u55 Z2796 55),(R (R Z7001 u37 37) u101 101),(R u32 Z1420 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1446 96),(R u55 (R u54 Z2841 54) 55),(R (R (R (R Z7045 u10 10) u37 37) u74 74) u101 101)⟩,⟨(R Z348 u67 67),Z1796,Z3327,(R (R Z7606 u37 37) u101 101)⟩,⟨(R Z774 u80 80),(R (R Z2130 u97 97) u121 121),Z3767,(R Z774 u80 80)⟩,⟨(R Z1147 u118 118),(R (R Z2342 u101 101) u125 125),Z4399,(R Z1147 u118 118)⟩⟩,⟨⟨Z179,(R u96 Z1549 96),(R (R Z3020 u51 51) u57 57),(R (R (R (R Z7194 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z512,Z1850,Z3430,Z512⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2176,Z3842,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1229 96),(R u112 Z2428 112),Z4727,(R u96 Z1229 96)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u96 Z1606 96),Z3082,(R (R (R (R Z7257 u10 10) u37 37) u74 74) u101 101)⟩,⟨(R (R Z588 u10 10) u16 16),Z1968,Z3559,(R (R Z588 u10 10) u16 16)⟩,⟨Z1018,Z2224,Z3881,Z1018⟩,⟨(R u25 Z1312 25),(R u112 Z2481 112),(R (R Z6723 u37 37) u101 101),(R u25 Z1312 25)⟩⟩,⟨⟨Z295,(R (R Z1735 u2 2) u50 50),(R (R Z3207 u125 125) u128 128),(R (R Z7371 u37 37) u101 101)⟩,⟨Z669,(R u112 Z2061 112),Z3649,Z669⟩,⟨(R u85 Z1070 85),(R u112 Z2269 112),Z4119,(R u85 Z1070 85)⟩,⟨Z1385,(R (R Z2677 u114 114) u115 115),(R (R Z6860 u37 37) u101 101),Z1385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 Z1456 96),(R (R Z2892 u118 118) u128 128),(R (R Z7087 u37 37) u101 101)⟩,⟨Z380,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3339,(R (R Z7742 u37 37) u101 101)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z2135 u97 97) u121 121),Z3774,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u55 Z1168 55),(R u48 Z2364 48),Z4507,(R u55 Z1168 55)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1560 96),Z3035,(R (R Z7202 u10 10) u74 74)⟩,⟨Z531,Z1857,Z3452,Z531⟩,⟨(R (R Z983 u67 67) u81 81),(R Z2188 u74 74),Z3854,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1238 96),(R u112 Z2432 112),Z4946,(R u96 Z1238 96)⟩⟩,⟨⟨Z247,(R u96 Z1643 96),(R Z3101 u128 128),(R (R Z7263 u10 10) u74 74)⟩,⟨(R (R Z617 u74 74) u80 80),(R (R Z1975 u101 101) u118 118),Z3579,(R (R Z617 u74 74) u80 80)⟩,⟨Z1025,Z2229,Z4027,Z1025⟩,⟨(R (R Z1354 u74 74) u89 89),Z2645,(R (R Z6751 u10 10) u74 74),(R (R Z1354 u74 74) u89 89)⟩⟩,⟨⟨Z303,Z1751,(R u61 (R u55 Z3226 55) 61),(R (R Z7461 u37 37) u101 101)⟩,⟨Z706,(R u112 Z2070 112),Z3701,Z706⟩,⟨Z1095,(R u112 Z2279 112),Z4243,Z1095⟩,⟨Z1406,(R u54 Z2749 54),(R (R Z6903 u10 10) u74 74),Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u61 (R u25 Z1485 25) 61),(R (R Z2971 u50 50) u57 57),(R (R Z7145 u37 37) u101 101)⟩,⟨(R Z401 u80 80),Z1822,Z3357,(R (R Z7770 u37 37) u101 101)⟩,⟨Z923,Z2144,Z3799,Z923⟩,⟨(R u85 Z1186 85),(R u112 Z2378 112),Z4607,(R u85 Z1186 85)⟩⟩,⟨⟨(R Z192 u67 67),(R u32 Z1580 32),(R (R Z3051 u115 115) u121 121),(R (R Z7209 u10 10) u74 74)⟩,⟨Z548,Z1866,Z3496,Z548⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2203,Z3863,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1245 96),(R u112 Z2436 112),Z5196,(R u96 Z1245 96)⟩⟩,⟨⟨Z262,(R u96 Z1649 96),(R u61 (R (R Z3126 u53 53) u57 57) 61),(R (R (R (R Z7270 u10 10) u37 37) u74 74) u101 101)⟩,⟨Z628,Z2021,Z3617,Z628⟩,⟨Z1030,Z2235,Z4043,Z1030⟩,⟨Z1360,(R (R Z2649 u50 50) u51 51),(R (R Z6758 u10 10) u74 74),Z1360⟩⟩,⟨⟨Z320,(R (R Z1761 u97 97) u114 114),Z3317,(R (R Z7523 u37 37) u101 101)⟩,⟨Z724,(R u112 Z2076 112),Z3710,Z724⟩,⟨(R u54 Z1115 54),(R u112 Z2286 112),Z4275,(R u54 Z1115 54)⟩,⟨(R Z1412 u89 89),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6924 u37 37) u101 101),(R Z1412 u89 89)⟩⟩⟩,⟨⟨⟨Z160,(R u32 Z1532 32),(R (R Z2997 u114 114) u121 121),(R (R Z7179 u10 10) u74 74)⟩,⟨(R u65 Z443 65),Z1845,Z3385,(R (R Z7805 u37 37) u101 101)⟩,⟨(R (R Z934 u81 81) u114 114),Z2165,Z3820,(R (R Z934 u81 81) u114 114)⟩,⟨(R u32 Z1203 32),(R u112 Z2388 112),Z4687,(R u32 Z1203 32)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1602 96),(R Z3075 u64 64),(R (R Z7248 u10 10) u74 74)⟩,⟨(R Z562 u67 67),(R u54 Z1936 54),Z3505,(R Z562 u67 67)⟩,⟨Z999,Z2217,Z3869,Z999⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u112 Z2473 112),Z5357,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩⟩,⟨⟨Z284,(R u49 (R u1 Z1675 1) 49),Z3158,(R (R Z7312 u37 37) u101 101)⟩,⟨Z665,(R (R Z2027 u101 101) u119 119),Z3639,Z665⟩,⟨Z1038,(R u48 Z2243 48),Z4103,Z1038⟩,⟨(R u25 Z1374 25),Z2673,Z6850,(R u25 Z1374 25)⟩⟩,⟨⟨Z329,Z1770,Z3323,(R (R Z7544 u37 37) u101 101)⟩,⟨Z764,(R (R Z2109 u9 9) u57 57),Z3759,Z764⟩,⟨(R u85 Z1127 85),(R u61 Z2314 61),Z4307,(R u85 Z1127 85)⟩,⟨(R u32 Z1431 32),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z7009 u37 37) u101 101),(R u32 Z1431 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14205 ok14205)
