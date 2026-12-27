import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22023 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9372080996614564446262) (lf 1122313) (lf 1122313)) (node (lf 4094074909) (lf 738667308058443788) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1062958370958917682) (lf 6375989279) (lf 6375989279)) (lf 3326259)) (node (node (lf 79724190736521) (lf 9372063014101892137072) (lf 79724190736521) (lf 79724190736521)) (node (lf 118211393167559) (lf 115458251046926) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 9076897073632771997770) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 52228882915343) (lf 1157560355171254308) (lf 52228882915343) (lf 52228882915343)) (node (lf 43435743043599) (lf 1062934181702942746) (lf 43435743043599) (lf 43435743043599)) (lf 16443416757) (lf 9371720694350722990108)) (node (node (lf 3154436111) (lf 1157562559563251828) (lf 3154436111) (lf 3154436111)) (node (lf 14967038163) (lf 9002956954059747770404) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634616894) (lf 9371729710346070769708))) (node (node (node (lf 1171597) (lf 9371864833728054919240) (lf 1171597) (lf 1171597)) (node (lf 4228243487) (lf 891789696731332620) (lf 4228243487) (lf 4228243487)) (node (lf 1827025) (lf 1099008059235991602) (lf 1827025) (lf 1827025)) (lf 3342661)) (node (node (lf 14228357272) (lf 1044923633363648520) (lf 14228357272) (lf 14228357272)) (node (lf 110514274869385) (lf 9002893891570336563214) (lf 110514274869385) (lf 110514274869385)) (lf 16980484301) (lf 3449251)) (node (node (lf 29140078370853) (lf 17248878696) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465169) (lf 7748542322750639390746) (lf 5436465169) (lf 5436465169)) (lf 136356019486902) (lf 6862963501421172195358)) (node (node (lf 11879702673) (lf 7305604282303086018568) (lf 11879702673) (lf 11879702673)) (node (lf 14564384969) (lf 13288128562) (lf 14564384969) (lf 14564384969)) (lf 3416479) (lf 9298086849239174463532))) (node (node (node (lf 13758505101) (lf 9371900864724097204300) (lf 13758505101) (lf 13758505101)) (node (lf 1564861) (lf 8707754992490189996044) (lf 1564861) (lf 1564861)) (node (lf 2007273) (lf 9076707919149887209540) (lf 2007273) (lf 2007273)) (lf 3391829)) (node (node (lf 14563877001) (lf 1157552656979132428) (lf 14563877001) (lf 14563877001)) (node (lf 1486246157188956235) (lf 9224470993237368012814) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7584194609) (lf 3383707)) (node (node (lf 12215238823) (lf 1157552660737228868) (lf 12215238823) (lf 12215238823)) (node (lf 5839167571) (lf 9224470999834437779482) (lf 5839167571) (lf 5839167571)) (lf 69827377979483) (lf 9371864810638310735902)) (node (node (lf 31339772796967) (lf 891787497708077064) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 129755660517446) (lf 138003542139091) (lf 138003542139091)) (lf 3440913) (lf 8855337970971087274030))) (node (node (node (lf 11745239183) (lf 9372026966613175435342) (lf 11745239183) (lf 11745239183)) (node (lf 1613893) (lf 9076897039547911536652) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098088) (lf 9002956972751445442630) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3228003)) (node (node (lf 14698143899) (lf 1157562552718147598) (lf 14698143899) (lf 14698143899)) (node (lf 100344827939109294114947084) (lf 7305658335394219212826) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 66528306159669) (lf 9372062961325334003728)) (node (node (lf 8560118009301034123428) (lf 1157562556744679498) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510330785989) (lf 9224254832549881741348) (lf 121510330785989) (lf 121510330785989)) (lf 68727732084829) (lf 9371846801737359360040)) (node (node (lf 16711622839) (lf 9002920909869565952008) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 134155988795496) (lf 8389369933) (lf 8389369933)) (lf 3178789) (lf 9150485879449511854132)))) (node (node (node (node (lf 40134926082057) (lf 8855364999165921312826) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107741) (lf 91268860657676) (lf 8389107741) (lf 8389107741)) (node (lf 17114587355) (lf 1044946171204288562) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 141300800765985) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 14362984647) (lf 137448483930126) (lf 14362984647) (lf 14362984647)) (node (lf 59930564993069) (lf 9003056058540317540434) (lf 59930564993069) (lf 59930564993069)) (lf 3178869)) (node (node (lf 10551960982613844549646) (lf 17248337958) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 6375989319) (lf 8560172040397571784730) (lf 6375989319) (lf 6375989319)) (lf 69827109511255) (lf 9297996768450533867548)) (node (node (lf 104465417232526) (lf 5682227753418909384712) (lf 104465417232526) (lf 104465417232526)) (node (lf 14967038151) (lf 11140481062) (lf 14967038151) (lf 14967038151)) (lf 2105473) (lf 7527109346167288709164))) (node (node (node (lf 1663119) (lf 9371873840927309676616) (lf 1663119) (lf 1663119)) (node (lf 12819325087) (lf 1098955282677383180) (lf 12819325087) (lf 12819325087)) (node (lf 1810641) (lf 1126034055449444402) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 14429708441) (lf 1107974028146950152) (lf 14429708441) (lf 14429708441)) (node (lf 128106595131529) (lf 9002902898769591320590) (lf 128106595131529) (lf 128106595131529)) (lf 7584178255) (lf 3187075)) (node (node (lf 160532187676709) (lf 17248993398) (lf 160532187676709) (lf 160532187676709)) (node (lf 7583965257) (lf 9224281848650087874586) (lf 7583965257) (lf 7583965257)) (lf 66528306077753) (lf 8043564129339985739806)) (node (node (lf 7717953587) (lf 8707556831907562078216) (lf 7717953587) (lf 7717953587)) (node (lf 16711885013) (lf 15838576690) (lf 16711885013) (lf 16711885013)) (lf 3547567) (lf 9298239971626505338924))) (node (node (node (lf 95118293082253) (lf 9150666036628746534988) (lf 95118293082253) (lf 95118293082253)) (node (lf 2105535) (lf 9002920912068589207564) (lf 2105535) (lf 2105535)) (node (lf 1941701) (lf 9076843027138708570180) (lf 1941701) (lf 1941701)) (lf 3359067)) (node (node (lf 50029859676187) (lf 1157562552583929868) (lf 50029859676187) (lf 50029859676187)) (node (lf 14698520779) (lf 738675004639838234) (lf 14698520779) (lf 14698520779)) (lf 7986913395) (lf 8043492064049366286352)) (node (node (lf 57727112241161) (lf 1157562556342026308) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718232147) (lf 107763145932836) (lf 7718232147) (lf 7718232147)) (lf 68727731871803) (lf 8855419026968287068190)) (node (node (lf 16577454263) (lf 1062924286098292744) (lf 16577454263) (lf 16577454263)) (node (lf 122610245066907) (lf 115462277578826) (lf 122610245066907) (lf 122610245066907)) (lf 3408153) (lf 9298077843139431333934))) (node (node (node (lf 13892837519) (lf 9298239993616737894484) (lf 13892837519) (lf 13892837519)) (node (lf 178126521434181) (lf 7231862345302922264590) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638012073) (lf 9076897071433748742214) (lf 15638012073) (lf 15638012073)) (lf 3178857)) (node (node (lf 33537051025421) (lf 1157533966220705818) (lf 33537051025421) (lf 33537051025421)) (node (lf 130306960629963) (lf 9002758790178584969242) (lf 130306960629963) (lf 130306960629963)) (lf 68727597867061) (lf 7527046284777389129752)) (node (node (lf 59927477723173) (lf 1098993766457311314) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443416787) (lf 8707755005684329529380) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672121417788) (lf 8855364989270316662824)) (node (node (lf 16711622825) (lf 9076743914961557405704) (lf 16711622825) (lf 16711622825)) (node (lf 14832853197) (lf 137455329034356) (lf 14832853197) (lf 14832853197)) (lf 3309861) (lf 9150666023434607001652)))) (node (node (node (node (lf 110511187435657) (lf 8855419042361449857082) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992669) (lf 108861046964236) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1044950569250865202) (lf 14967038111) (lf 14967038111)) (lf 3506497)) (node (node (lf 417819) (lf 1157502079175065608) (lf 417819) (lf 417819)) (node (lf 40136939708425) (lf 945833992576712718) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 9224435013918372233320) (lf 68726792233005) (lf 68726792233005)) (lf 3342709)) (node (node (lf 270365) (lf 1318962) (lf 270365) (lf 270365)) (node (lf 122609439695047) (lf 9224254827052323602458) (lf 122609439695047) (lf 122609439695047)) (lf 13798732086666477846582) (lf 8855419025868775440412)) (node (node (lf 7583703087) (lf 7748263089678137262088) (lf 7583703087) (lf 7583703087)) (node (lf 5973401625) (lf 115459861659686) (lf 5973401625) (lf 5973401625)) (lf 1056881) (lf 7600977387255553949740))) (node (node (node (lf 24740957921293) (lf 9372026963314640552008) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325175) (lf 7453367388276404027404) (lf 17114325175) (lf 17114325175)) (node (lf 2105561) (lf 8707755023276515573828) (lf 2105561) (lf 2105561)) (lf 3162443)) (node (node (lf 14362787992) (lf 738678858970333196) (lf 14362787992) (lf 14362787992)) (node (lf 8560226109437932765320) (lf 8560235084195285319694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7583948847) (lf 3375485)) (node (node (lf 12148121765) (lf 141302814277682) (lf 12148121765) (lf 12148121765)) (node (lf 16174948559) (lf 9076743924857162055706) (lf 16174948559) (lf 16174948559)) (lf 136905775554793) (lf 9371765731446508404766)) (node (node (lf 1482805) (lf 91268592222216) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 108864805060676) (lf 67626206978123) (lf 67626206978123)) (lf 3293449) (lf 7600869301964008489006))) (node (node (node (lf 918828892453732493) (lf 9372062994310682837068) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 2105533) (lf 8707809035685718540300) (lf 2105533) (lf 2105533)) (node (lf 1613989) (lf 7748542346939895201862) (lf 1613989) (lf 1613989)) (lf 3408225)) (node (node (lf 3959676955) (lf 882794047180668942) (lf 3959676955) (lf 3959676955)) (node (lf 59928820162635) (lf 7748371185964799000602) (lf 59928820162635) (lf 59928820162635)) (lf 8255365235) (lf 9371765723749927010320)) (node (node (lf 92919941079177) (lf 1157552660871446598) (lf 92919941079177) (lf 92919941079177)) (node (lf 14631469267) (lf 127554355527716) (lf 14631469267) (lf 14631469267)) (lf 114248065300118170422165562) (lf 9372026940224896368670)) (node (node (lf 8120639543) (lf 9002893888271801679880) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675210) (lf 135253487173706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389) (lf 9150666020136072118318))) (node (node (node (lf 9346855575561) (lf 9298239994716249522262) (lf 9346855575561) (lf 9346855575561)) (node (lf 14295834821) (lf 9076536752677232869390) (lf 14295834821) (lf 14295834821)) (node (lf 136904835670185) (lf 8707809069770579001418) (lf 136904835670185) (lf 136904835670185)) (lf 3178861)) (node (node (lf 10478164998020239958028) (lf 1157559254988521498) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8707800064226900869260) (lf 111061009776666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13724936103172250681396) (lf 9372026936926361485336)) (node (node (lf 130303739076749) (lf 1157554862176436328) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 7748542328248197529636) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872513900345000124) (lf 9150666016837537234984)) (node (node (lf 104466222637210) (lf 8559928838321111941132) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832803997) (lf 945863679390810162) (lf 14832803997) (lf 14832803997)) (lf 3227943) (lf 9372080995515052818484)))) (node (node (node (node (lf 109961364504713) (lf 9372026955618059157562) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228341791) (lf 129751768203276) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 1062977062656868402) (lf 761937) (lf 761937)) (lf 3195205)) (node (node (lf 14295474329) (lf 1157532865501102088) (lf 14295474329) (lf 14295474329)) (node (lf 99135754527527676485877768) (lf 1107963581577969678) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13429788191944845393964) (lf 3309943)) (node (node (lf 1319069) (lf 17248600134) (lf 1319069) (lf 1319069)) (node (lf 999913480378728590) (lf 8707755000186771390490) (lf 999913480378728590) (lf 999913480378728590)) (lf 140204444672183) (lf 9372026939125384740892)) (node (node (lf 3288670225) (lf 9224011622776840503304) (lf 3288670225) (lf 3288670225)) (node (lf 8120901705) (lf 9002893904764476096550) (lf 8120901705) (lf 8120901705)) (lf 2105585) (lf 9150503889449974857772))) (node (node (node (lf 1207006484530069517) (lf 8855365009061525962828) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 516153) (lf 9224254819355742208012) (lf 516153) (lf 516153)) (node (lf 9445732885817342951584) (lf 7748542345840383574084) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342667)) (node (node (lf 10330573028833030774792) (lf 882794047046451212) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1663051) (lf 9003074035555431710734) (lf 1663051) (lf 1663051)) (lf 1648386739964330030) (lf 3473789)) (node (node (lf 161631833538599) (lf 891820489163980868) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399313) (lf 9224416956638909235226) (lf 14027399313) (lf 14027399313)) (lf 9445854496202495295672) (lf 7600959365160463040542)) (node (node (lf 11363716799950966136868) (lf 127552476479496) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626072694811) (lf 134153572876356) (lf 67626072694811) (lf 67626072694811)) (lf 3293453) (lf 8043618181331607306286))) (node (node (node (lf 43433863553039) (lf 9298140911126400680014) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450145) (lf 9076842996352382992396) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 9076707920249398837318) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 10671595675) (lf 1157554856136638478) (lf 10671595675) (lf 10671595675)) (node (lf 59928551710733) (lf 9076536759274302636058) (lf 59928551710733) (lf 59928551710733)) (lf 8255332403) (lf 9298077826646756917264)) (node (node (lf 128105521160359) (lf 1157552661139882058) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327403610181) (lf 7305793448880598712356) (lf 64327403610181) (lf 64327403610181)) (lf 138555311210682) (lf 9150368779262130241576)) (node (node (lf 8120639529) (lf 8707754990291166740488) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 134154512400466) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 9372062977818008420398))) (node (node (node (lf 44531361898505) (lf 9372026973210245202010) (lf 44531361898505) (lf 44531361898505)) (node (lf 1468220762757857351) (lf 9529868302) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7315742795) (lf 9224416983027188301898) (lf 7315742795) (lf 7315742795)) (lf 3244399)) (node (node (lf 12684861581) (lf 1157536165915082788) (lf 12684861581) (lf 12684861581)) (node (lf 1695823) (lf 134150754304026) (lf 1695823) (lf 1695823)) (lf 139104933028021) (lf 6862900449926877265948)) (node (node (lf 1062952877965025420) (lf 1157559260491448428) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12617996333166656897094) (lf 9076707901557701165092) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 8523833463) (lf 9372062974519473537064)) (node (node (lf 137451705688218) (lf 7453178237092054122508) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376054863) (lf 1107993268392067122) (lf 6376054863) (lf 6376054863)) (lf 3457321) (lf 9371873831031705026614))))) (node (node (node (node (node (lf 22541666230281) (lf 8043681238323460374586) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107765) (lf 7231862344203410636812) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1098987168514752562) (lf 8523603999) (lf 8523603999)) (lf 3391797)) (node (node (lf 114908697059465) (lf 9372081028500401651824) (lf 114908697059465) (lf 114908697059465)) (node (lf 117661570236615) (lf 127552879132686) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727060930667) (lf 9224471026222716846154) (lf 68727060930667) (lf 68727060930667)) (lf 3457393)) (node (node (lf 52231030431771) (lf 1125990077601628196) (lf 52231030431771) (lf 52231030431771)) (node (lf 6375989323) (lf 7305793443383040573466) (lf 6375989323) (lf 6375989323)) (lf 1135043461982617780) (lf 7379508363183486566428)) (node (node (lf 855780697969049742) (lf 1126035157578367094) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 135804116164807) (lf 9224416962136467374116) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099733975230) (lf 7527082324569524437036))) (node (node (node (lf 1269901) (lf 8855365006862502707272) (lf 1269901) (lf 1269901)) (node (lf 8523341855) (lf 945832893065084940) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 1108015258624950322) (lf 2105567) (lf 2105567)) (lf 3162439)) (node (node (lf 14228553880) (lf 1157552656710696968) (lf 14228553880) (lf 14228553880)) (node (lf 128107668906183) (lf 9076680867865308987406) (lf 128107668906183) (lf 128107668906183)) (lf 139104127393965) (lf 3473785)) (node (node (lf 1315079681447624741) (lf 15838748780) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5436448841) (lf 8560199061995336056858) (lf 5436448841) (lf 5436448841)) (lf 2039929) (lf 7527046288075924013086)) (node (node (lf 11879653521) (lf 7453178234893030866952) (lf 11879653521) (lf 11879653521)) (node (lf 16711885015) (lf 13556596786) (lf 16711885015) (lf 16711885015)) (lf 3449251) (lf 9371873825534146887724))) (node (node (node (lf 11611119757) (lf 8855401037858544992332) (lf 11611119757) (lf 11611119757)) (node (lf 1564857) (lf 9002902897670079692812) (lf 1564857) (lf 1564857)) (node (lf 1908933) (lf 9224281871739832057924) (lf 1908933) (lf 1908933)) (lf 3424597)) (node (node (lf 1269787) (lf 1157554856002420748) (lf 1269787) (lf 1269787)) (node (lf 1486246157188972619) (lf 9224480000436622770190) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 111225898279994892218925104) (lf 3539327)) (node (node (lf 1384489) (lf 1157554859760517188) (lf 1384489) (lf 1384489)) (node (lf 6107603027) (lf 9224480007033692536858) (lf 6107603027) (lf 6107603027)) (lf 69827377979451) (lf 8043708244528061857822)) (node (node (lf 65424633258023) (lf 909801896485994504) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 134153707094086) (lf 121510733439131) (lf 121510733439131)) (lf 3457297) (lf 9298059828740921819182))) (node (node (node (lf 13892722831) (lf 9298276019115222040654) (lf 13892722831) (lf 13892722831)) (node (lf 46734412161093) (lf 6051225688587089690638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551554600) (lf 8707908146763358076998) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260771)) (node (node (lf 14698373275) (lf 10805788698) (lf 14698373275) (lf 14698373275)) (node (lf 100344827939109294114897932) (lf 7748380193164053757978) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727329415253) (lf 9372080975723843518480)) (node (node (lf 8560118009301034123400) (lf 1157552661676752978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832804051) (lf 7453376408669798318116) (lf 14832804051) (lf 14832804051)) (lf 68727329366109) (lf 8855355982071061905448)) (node (node (lf 12416622761) (lf 9224281838754483224584) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 137454523727976) (lf 6241755165) (lf 6241755165)) (lf 3195173) (lf 8855355988668131672116)))) (node (node (node (node (lf 1188989885655154697) (lf 9298086856935755857978) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12685107357) (lf 747674507313201164) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 1062960569982206002) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 7674638256168252850316) (lf 141302814277665) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1646665) (lf 882783596854001678) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 9003074072938827055186) (lf 68727060930637) (lf 68727060930637)) (lf 3195253)) (node (node (lf 8191210140627843104910) (lf 1157552658723962918) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181903) (lf 8707745992987516633114) (lf 5302181903) (lf 5302181903)) (lf 66528440148023) (lf 9371783744745506291740)) (node (node (lf 855780697969049742) (lf 76974940848136) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16577650887) (lf 107763280150566) (lf 16577650887) (lf 16577650887)) (lf 1056895) (lf 7600896322462261133356))) (node (node (node (lf 1663131) (lf 9371900862525073948744) (lf 1663131) (lf 1663131)) (node (lf 17114325179) (lf 1107962482066341900) (lf 17114325179) (lf 17114325179)) (node (lf 2105565) (lf 1126035154961088562) (lf 2105565) (lf 2105565)) (lf 3342663)) (node (node (lf 14429905049) (lf 1157560353292206088) (lf 14429905049) (lf 14429905049)) (node (lf 128107132035209) (lf 8560199055398266290190) (lf 128107132035209) (lf 128107132035209)) (lf 7584178223) (lf 3219847)) (node (node (lf 99517413531813) (lf 17249026170) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416017) (lf 8560235090792355086362) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 7379508364282998194206)) (node (node (lf 3959873587) (lf 9002704737087451774984) (lf 3959873587) (lf 3959873587)) (node (lf 14564270233) (lf 16375513138) (lf 14564270233) (lf 14564270233)) (lf 3383707) (lf 9372026947921477763116))) (node (node (node (lf 112710479126669) (lf 9298239989218691383372) (lf 112710479126669) (lf 112710479126669)) (node (lf 1548473) (lf 9076707888363561631756) (lf 1548473) (lf 1548473)) (node (lf 1941669) (lf 9076897070334237114436) (lf 1941669) (lf 1941669)) (lf 3539291)) (node (node (lf 3959660571) (lf 1157509776159227918) (lf 3959660571) (lf 3959660571)) (node (lf 14698537163) (lf 7231862351899992031258) (lf 14698537163) (lf 14698537163)) (lf 8255348851) (lf 6862963493724590800912)) (node (node (lf 57727649128485) (lf 945864778902454305) (lf 57727649128485) (lf 57727649128485)) (node (lf 7718264915) (lf 108862657576996) (lf 7718264915) (lf 7718264915)) (lf 69827243696219) (lf 9150566932148176764958)) (node (node (lf 16577388711) (lf 1098953083654127624) (lf 16577388711) (lf 16577388711)) (node (lf 138003407855819) (lf 127556905664586) (lf 138003407855819) (lf 138003407855819)) (lf 3424537) (lf 9150512897748741242926))) (node (node (node (lf 13892968591) (lf 9372026969911710318676) (lf 13892968591) (lf 13892968591)) (node (lf 178126521466949) (lf 7748371179367729233934) (lf 178126521466949) (lf 178126521466949)) (node (lf 136905372803273) (lf 9224471024023693590598) (lf 136905372803273) (lf 136905372803273)) (lf 3211625)) (node (node (lf 51129237069837) (lf 1157536165243994138) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912724033677) (lf 10335174682) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909) (lf 9371765728147973521432)) (node (node (lf 59926403915789) (lf 1157559258746617938) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564368581) (lf 9002902910864219226148) (lf 14564368581) (lf 14564368581)) (lf 114852675792886373586534460) (lf 9150512894450206359592)) (node (node (lf 16711622809) (lf 9224470989938833129480) (lf 16711622809) (lf 16711622809)) (node (lf 16980353243) (lf 137455463252086) (lf 16980353243) (lf 16980353243)) (lf 3326245) (lf 9298239976024551850036)))) (node (node (node (node (lf 110512261177481) (lf 9150566947541339553850) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091037) (lf 111060070252556) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 1062964968028782642) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 679963) (lf 1157503178686709768) (lf 679963) (lf 679963)) (node (lf 57729259986953) (lf 1044913185855258638) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 9224480049914646020200) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211639)) (node (node (lf 270361) (lf 2105394) (lf 270361) (lf 270361)) (node (lf 113813078204559) (lf 7453376403172240179226) (lf 113813078204559) (lf 113813078204559)) (lf 13798705064518622036022) (lf 9150566931048665137180)) (node (node (lf 3288703017) (lf 639585917232857096) (lf 3288703017) (lf 3288703017)) (node (lf 5973385289) (lf 129753513033766) (lf 5973385289) (lf 5973385289)) (lf 2105599) (lf 7822338316140471222316))) (node (node (node (lf 42333143965709) (lf 9298276015816687157320) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226783) (lf 7748515293456293724172) (lf 12819226783) (lf 12819226783)) (node (lf 1777825) (lf 9002902928456405270596) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 14362787998) (lf 1157515273583230988) (lf 14362787998) (lf 14362787998)) (node (lf 8560262138234951729288) (lf 8707809036785230168078) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523702319) (lf 3391869)) (node (node (lf 1368103) (lf 141303082745906) (lf 1368103) (lf 1368103)) (node (lf 14027448465) (lf 8707908122574102265882) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812360920) (lf 8043618172535514284062)) (node (node (lf 33538661834789) (lf 9127215112) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626341195803) (lf 111063828348996) (lf 67626341195803) (lf 67626341195803)) (lf 3326217) (lf 7822230230848925761582))) (node (node (node (lf 1171471) (lf 9372081008709192351820) (lf 1171471) (lf 1171471)) (node (lf 1515697) (lf 9002956940865608237068) (lf 1515697) (lf 1515697)) (node (lf 1099008067021340836) (lf 8560199086184591867974) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3440993)) (node (node (lf 6107160603) (lf 1157532865903755278) (lf 6107160603) (lf 6107160603)) (node (lf 59928551710789) (lf 8560027925209495666714) (lf 59928551710789) (lf 59928551710789)) (lf 7986896979) (lf 8043618164838932889616)) (node (node (lf 128104447402149) (lf 1157554859894734918) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631485651) (lf 129753378816036) (lf 14631485651) (lf 14631485651)) (lf 139654890217690) (lf 9372062969021915398174)) (node (node (lf 3825639449) (lf 9076680864566774104072) (lf 3825639449) (lf 3825639449)) (node (lf 8191345281055680184474) (lf 137452510462026) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773) (lf 9298239972726016966702))) (node (node (node (lf 26939175854093) (lf 9372026971011221946454) (lf 26939175854093) (lf 26939175854093)) (node (lf 14295867589) (lf 9224110705267177717774) (lf 14295867589) (lf 14295867589)) (node (lf 1117024664621220008) (lf 9002956974950468698186) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3244397)) (node (node (lf 10537361549) (lf 17248321572) (lf 10537361549) (lf 10537361549)) (node (lf 8707854109071898132620) (lf 115459056353306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13724918087124272185396) (lf 9372062965723380514840)) (node (node (lf 846773498580074636) (lf 1157559260223012968) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 8560199067492894195748) (lf 1761367) (lf 1761367)) (lf 9445872513899808129212) (lf 9298239969427482083368)) (node (node (lf 137451705696443) (lf 84671790792716) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087639) (lf 1044942872669356082) (lf 6376087639) (lf 6376087639)) (lf 3309863) (lf 8043618185729653817398)))) (node (node (node (node (lf 109962438246537) (lf 9372080998813587701818) (lf 109962438246537) (lf 109962438246537)) (node (lf 8523341883) (lf 134149814779916) (lf 8523341883) (lf 8523341883)) (node (lf 729169) (lf 1099005860212703282) (lf 729169) (lf 729169)) (lf 3227973)) (node (node (lf 14295670937) (lf 891801246032773128) (lf 14295670937) (lf 14295670937)) (node (lf 99135754527527676485861384) (lf 1125977980355887118) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104396091597) (lf 3375481)) (node (node (lf 1319065) (lf 17248632906) (lf 1319065) (lf 1319065)) (node (lf 999913480378695822) (lf 9002902905366661087258) (lf 999913480378695822) (lf 999913480378695822)) (lf 136905775308983) (lf 9372062967922403770396)) (node (node (lf 7583703081) (lf 6051225685288554807304) (lf 7583703081) (lf 7583703081)) (node (lf 5973286937) (lf 9076707902657212792870) (lf 5973286937) (lf 5973286937)) (lf 3187075) (lf 9298077842039919706156))) (node (node (node (lf 1207006484530167821) (lf 9150512914241415659596) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 516145) (lf 7453376395475658784780) (lf 516145) (lf 516145)) (node (lf 942187) (lf 8560199085085080240196) (lf 942187) (lf 942187)) (lf 3391821)) (node (node (lf 10330573028833030774792) (lf 1157532865769537548) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 58829174317131) (lf 9076861011850404134926) (lf 58829174317131) (lf 58829174317131)) (lf 1974385) (lf 3506557)) (node (node (lf 100617059377319) (lf 1157536168062566468) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948497) (lf 9003074042152501477402) (lf 16174948497) (lf 16174948497)) (lf 2056315) (lf 8043681222930297585694)) (node (node (lf 16443154597) (lf 129751499767816) (lf 16443154597) (lf 16443154597)) (node (lf 67626072629275) (lf 111063962566726) (lf 67626072629275) (lf 67626072629275)) (lf 3326221) (lf 8855274920576303972398))) (node (node (node (lf 43433863667727) (lf 9371927887421373104206) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105521) (lf 9003074034455920082956) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 9224281872839343685702) (lf 62129453998121) (lf 62129453998121)) (lf 3539297)) (node (node (lf 12550643867) (lf 1157559254183215118) (lf 12550643867) (lf 12550643867)) (node (lf 59928820162629) (lf 9224110711864247484442) (lf 59928820162629) (lf 59928820162629)) (lf 7718199347) (lf 9371864802941729341456)) (node (node (lf 128104447402121) (lf 1157554860163170378) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262711230546) (lf 7453367401470543560740) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139654822838458) (lf 9371765736944066543656)) (node (node (lf 8120639513) (lf 7748542312855034740744) (lf 8120639513) (lf 8120639513)) (node (lf 6241820749) (lf 135254024044626) (lf 6241820749) (lf 6241820749)) (lf 3359007) (lf 9372080992216517935150))) (node (node (node (lf 82209907429036952849072140) (lf 9372063002007264231514) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 179225630408775) (lf 107761669537806) (lf 179225630408775) (lf 179225630408775)) (node (lf 1007723) (lf 9003074068540780544074) (lf 1007723) (lf 1007723)) (lf 3285391)) (node (node (lf 14832345229) (lf 1157552658589745188) (lf 14832345229) (lf 14832345229)) (node (lf 5436465227) (lf 135250265948186) (lf 5436465227) (lf 5436465227)) (lf 16712114389) (lf 8043492070646436053020)) (node (node (lf 1062952877763625100) (lf 1157560360003092588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748167) (lf 9224281854147646013476) (lf 119311441748167) (lf 119311441748167)) (lf 8523833439) (lf 9372080988917983051816)) (node (node (lf 4094124061) (lf 9002704739286475030540) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 1126007667169984562) (lf 8523604055) (lf 8523604055)) (lf 3391789) (lf 9371900852629469298742))))) (node (node (node (node (node (lf 40133852274697) (lf 8043699252721969889338) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009373) (lf 7305649320498383061004) (lf 4094009373) (lf 4094009373)) (node (lf 14967070935) (lf 1126008766681628722) (lf 14967070935) (lf 14967070935)) (lf 3424565)) (node (node (lf 114908697043081) (lf 9372081032898448162936) (lf 114908697043081) (lf 114908697043081)) (node (lf 13826064583) (lf 129751902421006) (lf 13826064583) (lf 13826064583)) (node (lf 68726792478797) (lf 9224480033421971603530) (lf 68726792478797) (lf 68726792478797)) (lf 3482023)) (node (node (lf 10551960966121102983182) (lf 1157562554194542628) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 52232104534031) (lf 7453367395972985421850) (lf 52232104534031) (lf 52232104534031)) (lf 2023543) (lf 9371765730346996776988)) (node (node (lf 104465417232550) (lf 1157562559697469558) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430134471) (lf 9224434976534976888868) (lf 14430134471) (lf 14430134471)) (lf 1153061709118423230) (lf 7527091331768779194412))) (node (node (node (lf 1663117) (lf 9150512912042392404040) (lf 1663117) (lf 1663117)) (node (lf 12819325111) (lf 1044912086343630860) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 1126029657402867762) (lf 1826977) (lf 1826977)) (lf 3211591)) (node (node (lf 14228553884) (lf 1157554855733985288) (lf 14228553884) (lf 14228553884)) (node (lf 128106595147913) (lf 9224254820455253835790) (lf 128106595147913) (lf 128106595147913)) (lf 1135039063399170220) (lf 3506553)) (node (node (lf 160531650773029) (lf 17248911468) (lf 160531650773029) (lf 160531650773029)) (node (lf 7583965261) (lf 9002920919765170602010) (lf 7583965261) (lf 7583965261)) (lf 66528440393833) (lf 8043555122140730982430)) (node (node (lf 3691421747) (lf 7748326140072920563720) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 14093533234) (lf 14564384921) (lf 14564384921)) (lf 3482023) (lf 8855392013067104190508))) (node (node (node (lf 13758603405) (lf 9298122895628379537484) (lf 13758603405) (lf 13758603405)) (node (lf 1564849) (lf 7748542315054057996300) (lf 1564849) (lf 1564849)) (node (lf 1908901) (lf 9002956971651933814852) (lf 1908901) (lf 1908901)) (lf 3490133)) (node (node (lf 2080612379) (lf 1157559254048997388) (lf 2080612379) (lf 2080612379)) (node (lf 120410416455883) (lf 6125057707475405668378) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011597390000) (lf 9371648630159615164432)) (node (node (lf 22542605918217) (lf 1157559257807093828) (lf 22542605918217) (lf 22542605918217)) (node (lf 7718215763) (lf 91270471270436) (lf 7718215763) (lf 7718215763)) (lf 68727732068443) (lf 8043735266125826129950)) (node (node (lf 12416639143) (lf 945830694041829384) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066955) (lf 135253218738246) (lf 122610245066955) (lf 122610245066955)) (lf 3490065) (lf 9371846805035894243374))) (node (node (node (lf 113811198713999) (lf 9372062995410194464846) (lf 113811198713999) (lf 113811198713999)) (node (lf 1459212463857270853) (lf 84671925010446) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621361843598065704) (lf 9003074066341757288518) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309923)) (node (node (lf 981886983952629915) (lf 17248239642) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912724082885) (lf 8560036932408750424090) (lf 114912724082885) (lf 114912724082885)) (lf 68727329415221) (lf 8043483061248158040088)) (node (node (lf 8560118009301034107016) (lf 1157554860700041298) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134704470319301) (lf 7748524313849688014884) (lf 134704470319301) (lf 134704470319301)) (lf 68727329366077) (lf 9298077839840896450600)) (node (node (lf 16711622837) (lf 8560235080896750436360) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 134156257230956) (lf 8389369885) (lf 8389369885)) (lf 3227941) (lf 9371864822732938641460)))) (node (node (node (node (lf 1188989886728896521) (lf 9371873833230728282170) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12685058221) (lf 9395650572) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 1098989367538040882) (lf 14967038159) (lf 14967038159)) (lf 3440961)) (node (node (lf 7674638256168252850312) (lf 141303082745889) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 44535120453701) (lf 891790796242960398) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 9224435001823744327762) (lf 68727060930605) (lf 68727060930605)) (lf 3277173)) (node (node (lf 1318945) (lf 1157559255793827878) (lf 1318945) (lf 1318945)) (node (lf 6375989263) (lf 9002893898167406329882) (lf 6375989263) (lf 6375989263)) (lf 69826975031351) (lf 8043699236229295472668)) (node (node (lf 104465350049934) (lf 630578717978099720) (lf 104465350049934) (lf 104465350049934)) (node (lf 5973401673) (lf 108862791794726) (lf 5973401673) (lf 5973401673)) (lf 1056893) (lf 8043618180232095678508))) (node (node (node (lf 111061010333836) (lf 8855419050058031251528) (lf 111061010333836) (lf 111061010333836)) (node (lf 12819292335) (lf 1125976880844259340) (lf 12819292335) (lf 12819292335)) (node (lf 1810593) (lf 7453376426261984362564) (lf 1810593) (lf 1810593)) (lf 3457353)) (node (node (lf 12215107736) (lf 1125988426656464904) (lf 12215107736) (lf 12215107736)) (node (lf 8560262142083443769540) (lf 9076707889463073259534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523751503) (lf 3244411)) (node (node (lf 11611218085) (lf 141300398063666) (lf 11611218085) (lf 11611218085)) (node (lf 7583965201) (lf 8707809043382299934746) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 8043591150937750011934)) (node (node (lf 7717969971) (lf 9224065665972369047560) (lf 7717969971) (lf 7717969971)) (node (lf 16711884953) (lf 16509747250) (lf 16711884953) (lf 16711884953)) (lf 3178761) (lf 9372062976718496792620))) (node (node (node (lf 112711552868493) (lf 9372026965513663807564) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548465) (lf 9224281840953506480140) (lf 1548465) (lf 1548465)) (node (lf 2007237) (lf 9224471022924181962820) (lf 2007237) (lf 2007237)) (lf 3318163)) (node (node (lf 6107144219) (lf 1157515273717448718) (lf 6107144219) (lf 6107144219)) (node (lf 119860593524939) (lf 7305649328194964455450) (lf 119860593524939) (lf 119860593524939)) (lf 7852679251) (lf 9371720687753653223440)) (node (node (lf 57727112224777) (lf 945864782056669254) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 111061680865316) (lf 120410953392339) (lf 120410953392339)) (lf 69827243499579) (lf 9298140884738121613342)) (node (node (lf 1107989974287311014) (lf 1107960283043086344) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410684874907) (lf 129755928952906) (lf 120410684874907) (lf 120410684874907)) (lf 3473689) (lf 9298086850338686091310))) (node (node (node (lf 113811198828687) (lf 9372062998708729348180) (lf 113811198828687) (lf 113811198828687)) (node (lf 117111747322053) (lf 8560027918612425900046) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803241) (lf 9224480031222948347974) (lf 136905372803241) (lf 136905372803241)) (lf 3309929)) (node (node (lf 10478164998020239958042) (lf 1157540563290570778) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8707854109071898132676) (lf 107762474844186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461) (lf 8043618169236979400728)) (node (node (lf 11068532865974057410572) (lf 1157560358258262098) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14832804037) (lf 9076689887159191650340) (lf 14832804037) (lf 14832804037)) (lf 139105067245805) (lf 8855392010868080934952)) (node (node (lf 67624193450011) (lf 78074720927756) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 891820483057057842) (lf 14832853149) (lf 14832853149)) (lf 3162407) (lf 9372026952319524274228)))) (node (node (node (node (lf 110512261243017) (lf 9298140900131284402234) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228341815) (lf 115458116829196) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 1098993765584617522) (lf 778329) (lf 778329)) (lf 3547567)) (node (node (lf 679987) (lf 1157509775756574728) (lf 679987) (lf 679987)) (node (lf 57729259970569) (lf 1062927584633176078) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314407980) (lf 9224480052113669275756) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3252619)) (node (node (lf 270353) (lf 17248583748) (lf 270353) (lf 270353)) (node (lf 999913480378728646) (lf 7748524308352129875994) (lf 999913480378728646) (lf 999913480378728646)) (lf 13798732086116386258998) (lf 9298140883638609985564)) (node (node (lf 3288702993) (lf 8559928836122088685576) (lf 3288702993) (lf 3288702993)) (node (lf 8120901717) (lf 134151559610406) (lf 8120901717) (lf 8120901717)) (lf 2105597) (lf 8043699245025388494892))) (node (node (node (lf 42334217707533) (lf 9372062992111659581512) (lf 42334217707533) (lf 42334217707533)) (node (lf 17114325167) (lf 8560172032700990390284) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 9076689904751377694788) (lf 2105553) (lf 2105553)) (lf 3244363)) (node (node (lf 1253401) (lf 10805673996) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443769480) (lf 9002956941965119864846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523472943) (lf 3416479)) (node (node (lf 161631296618535) (lf 141303619682354) (lf 161631296618535) (lf 161631296618535)) (node (lf 16174948557) (lf 9003056027753991962650) (lf 16174948557) (lf 16174948557)) (lf 9445854497302812229816) (lf 9297996769550045495326)) (node (node (lf 64324987412517) (lf 111059801817096) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 115461874925636) (lf 67626072694859) (lf 67626072694859)) (lf 3178765) (lf 9150395804158429397038))) (node (node (node (lf 25840603766799) (lf 8855392031758801862734) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515681) (lf 8707908114877520871436) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 8707773038774536716358) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 50031738740763) (lf 1044923633766301710) (lf 50031738740763) (lf 50031738740763)) (node (lf 42336231399437) (lf 8707601877799440515098) (lf 42336231399437) (lf 42336231399437)) (lf 7986896947) (lf 7600959357463881646096)) (node (node (lf 97318121824393) (lf 1157559257941311558) (lf 97318121824393) (lf 97318121824393)) (node (lf 1744981) (lf 134151425392676) (lf 1744981) (lf 1744981)) (lf 139654890217658) (lf 9372080983420424912926)) (node (node (lf 8120639541) (lf 7453376393276635529224) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 127557442535506) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440925) (lf 9372026949020989390894))) (node (node (node (lf 44531361898509) (lf 9372081014206750490710) (lf 44531361898509) (lf 44531361898509)) (node (lf 116561924391109) (lf 91268994875406) (lf 116561924391109) (lf 116561924391109)) (node (lf 893035) (lf 8707908148962381332554) (lf 893035) (lf 893035)) (lf 3309933)) (node (node (lf 12684861595) (lf 882795697723179044) (lf 12684861595) (lf 12684861595)) (node (lf 8707854107422429315212) (lf 127553684439066) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781667380) (lf 9372080980121890029592)) (node (node (lf 1062952877965025444) (lf 1157560359734657128) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 52232641470535) (lf 8707773020082839044132) (lf 52232641470535) (lf 52232641470535)) (lf 9445872510601273245884) (lf 9372026945722454507560)) (node (node (lf 1126004373065261210) (lf 7231817308207136849932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087631) (lf 1062957271447273522) (lf 6376087631) (lf 6376087631)) (lf 3326247) (lf 9371846809433940754486)))) (node (node (node (node (lf 109962438312073) (lf 8855355999663247949896) (lf 109962438312073) (lf 109962438312073)) (node (lf 4228309039) (lf 137448349712396) (lf 4228309039) (lf 4228309039)) (node (lf 106390194915959185433296928) (lf 1108013059601662002) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260741)) (node (node (lf 14295670941) (lf 1157536164036034568) (lf 14295670941) (lf 14295670941)) (node (lf 114912455614661) (lf 8560172033800502018062) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091565) (lf 3408249)) (node (node (lf 1319057) (lf 14094180434) (lf 1319057) (lf 1319057)) (node (lf 1712209) (lf 9076689881661633511450) (lf 1712209) (lf 1712209)) (lf 139654621749462) (lf 9372080982320913285148)) (node (node (lf 7583703057) (lf 6125012661583527231496) (lf 7583703057) (lf 7583703057)) (node (lf 8120901657) (lf 9224281855247157641254) (lf 8120901657) (lf 8120901657)) (lf 3318163) (lf 9371864818334892130348))) (node (node (node (lf 10537279629) (lf 9298086866831360507980) (lf 10537279629) (lf 10537279629)) (node (lf 466993) (lf 7748524300655548481548) (lf 466993) (lf 466993)) (node (lf 23757471850) (lf 8707773037675025088580) (lf 23757471850) (lf 23757471850)) (lf 3457357)) (node (node (lf 1253513) (lf 1157536164304470028) (lf 1253513) (lf 1253513)) (node (lf 12175328519692063703115) (lf 9224434964440348983310) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7584194665) (lf 3539325)) (node (node (lf 11678318759) (lf 1157540566109143108) (lf 11678318759) (lf 11678318759)) (node (lf 8855378520966094717072) (lf 9076861018447473901594) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 69827377979507) (lf 8043699237328807100446)) (node (node (lf 1098981675520925860) (lf 137448081276936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 104576584825608357357961242) (lf 115462009143366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455) (lf 9371783754641110941742))) (node (node (node (lf 1216014783430770703) (lf 9150666037728258162766) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2105505) (lf 9076861010750892507148) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 8560235114981610897478) (lf 66527500509225) (lf 66527500509225)) (lf 3162467)) (node (node (lf 14698127515) (lf 1107974028549603342) (lf 14698127515) (lf 14698127515)) (node (lf 59929625468997) (lf 91269800181786) (lf 59929625468997) (lf 59929625468997)) (lf 2007157) (lf 9372026932528314974224)) (node (node (lf 97318121808009) (lf 1157559258209747018) (lf 97318121808009) (lf 97318121808009)) (node (lf 12544308438262711230532) (lf 7748515306650433257508) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 2072701) (lf 8043618178033072422952)) (node (node (lf 12416639157) (lf 8560199052099731406856) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 137453047332946) (lf 8389369941) (lf 8389369941)) (lf 3408159) (lf 9371765743541136310324))) (node (node (node (lf 82209907429036952849072136) (lf 9372081016405773746266) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 179226167279687) (lf 108861181181966) (lf 179226167279687) (lf 179226167279687)) (node (lf 876619) (lf 9076861044835752968266) (lf 876619) (lf 876619)) (lf 3309935)) (node (node (lf 8117414157133615939724) (lf 1157554857613033508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 52232104534087) (lf 137449289236506) (lf 52232104534087) (lf 52232104534087)) (lf 136905641074869) (lf 9371657643955939688476)) (node (node (lf 8707709976289488437388) (lf 1157562559026380908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564384979) (lf 8560235096289913225252) (lf 14564384979) (lf 14564384979)) (lf 8523800671) (lf 7600842279266732589100)) (node (node (lf 8389107771) (lf 9224065668171392303116) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 909835981346619442) (lf 6376054815) (lf 6376054815)) (lf 3506477) (lf 9372026953419035902006))))) (node (node (node (node (node (lf 40134926016521) (lf 8043708259921224646714) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107757) (lf 7748371178268217606156) (lf 8389107757) (lf 8389107757)) (node (lf 14967070927) (lf 945866977925742642) (lf 14967070927) (lf 14967070927)) (lf 3506485)) (node (node (lf 114910844559497) (lf 88520082333708) (lf 114910844559497) (lf 114910844559497)) (node (lf 14362935495) (lf 135249460641806) (lf 14362935495) (lf 14362935495)) (node (lf 68726792478765) (lf 8707908153360427843666) (lf 68726792478765) (lf 68726792478765)) (lf 3506545)) (node (node (lf 10551960982613844549658) (lf 11141390374) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5302214671) (lf 7748515301152875118618) (lf 5302214671) (lf 5302214671)) (lf 69827109511283) (lf 8043618171436002656284)) (node (node (lf 96768768655502) (lf 5239505895649074839560) (lf 96768768655502) (lf 96768768655502)) (node (lf 16577650899) (lf 9076897052742051069988) (lf 16577650899) (lf 16577650899)) (lf 1153061708849987774) (lf 9371765739143089799212))) (node (node (node (lf 1269903) (lf 9298086864632337252424) (lf 1269903) (lf 1269903)) (node (lf 12819325103) (lf 1062926485121548300) (lf 12819325103) (lf 12819325103)) (node (lf 1810649) (lf 1108019656671526962) (lf 1810649) (lf 1810649)) (lf 3227975)) (node (node (lf 12282224793) (lf 1157559253780561928) (lf 12282224793) (lf 12282224793)) (node (lf 114912455598217) (lf 7748524301755060109326) (lf 114912455598217) (lf 114912455598217)) (lf 8523751531) (lf 3539321)) (node (node (lf 160532187643941) (lf 17248977012) (lf 160532187643941) (lf 160532187643941)) (node (lf 5436448785) (lf 9076707896060143026202) (lf 5436448785) (lf 5436448785)) (lf 66528306077785) (lf 7379481342685233922078)) (node (node (lf 3959857203) (lf 8559982879317617229832) (lf 3959857203) (lf 3959857203)) (node (lf 14564368585) (lf 15570108466) (lf 14564368585) (lf 14564368585)) (lf 3514795) (lf 9150666019036560490540))) (node (node (node (lf 13758734477) (lf 8855419052257054507084) (lf 13758734477) (lf 13758734477)) (node (lf 1564833) (lf 8560199054298754662412) (lf 1564833) (lf 1564833)) (node (lf 2007277) (lf 8707908145663846449220) (lf 2007277) (lf 2007277)) (lf 3359063)) (node (node (lf 32437673631771) (lf 1157560353560641548) (lf 32437673631771) (lf 32437673631771)) (node (lf 13893214411) (lf 90170288537626) (lf 13893214411) (lf 13893214411)) (lf 9445818463007429755056) (lf 7379409277394614468624)) (node (node (lf 57727112241189) (lf 1157560357318737988) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107619411) (lf 11006263332) (lf 6107619411) (lf 6107619411)) (lf 68727732002875) (lf 8043744273325080887326)) (node (node (lf 12819292327) (lf 1044909887320375304) (lf 12819292327) (lf 12819292327)) (node (lf 138003676356819) (lf 137452242026566) (lf 138003676356819) (lf 138003676356819)) (lf 3375385) (lf 8855355985369596788782))) (node (node (node (lf 11745353871) (lf 9372081009808703979598) (lf 11745353871) (lf 11745353871)) (node (lf 178125984563269) (lf 7231817309306648477710) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712016041) (lf 9224434995226674561094) (lf 16712016041) (lf 16712016041)) (lf 3342691)) (node (node (lf 1286173) (lf 1157532866709061658) (lf 1286173) (lf 1286173)) (node (lf 130306155323595) (lf 8707610884998695272474) (lf 130306155323595) (lf 130306155323595)) (lf 68727597867093) (lf 8043492068447412797464)) (node (node (lf 1417261) (lf 1098993765584617505) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 8560181053094384680996) (lf 14295916741) (lf 14295916741)) (lf 114852675792889672658288700) (lf 9371864816135868874792)) (node (node (lf 12416524441) (lf 9002956938666584981512) (lf 12416524441) (lf 12416524441)) (node (lf 14832853205) (lf 137454792163436) (lf 14832853205) (lf 14832853205)) (lf 3260709) (lf 8855364995867386429492)))) (node (node (node (node (lf 1188989886728962057) (lf 8043735281518988918842) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685058205) (lf 107761535320076) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1126010965704917042) (lf 17114587351) (lf 17114587351)) (lf 3473729)) (node (node (lf 7674638256168252833928) (lf 141303619682337) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 57729259987013) (lf 909805195020877838) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 9076897078030818508882) (lf 62129722466349) (lf 62129722466349)) (lf 3309941)) (node (node (lf 270367) (lf 409633) (lf 270367) (lf 270367)) (node (lf 114912858300615) (lf 9076680874462378754074) (lf 114912858300615) (lf 114912858300615)) (lf 13798732086666477846614) (lf 9371864809538799108124)) (node (node (lf 3288719405) (lf 7305541231908302716936) (lf 3288719405) (lf 3288719405)) (node (lf 8120901719) (lf 111061815083046) (lf 8120901719) (lf 8120901719)) (lf 1056889) (lf 9371846803936382615596))) (node (node (node (lf 1155085) (lf 9298239987019668127816) (lf 1155085) (lf 1155085)) (node (lf 12819292319) (lf 7305793435686459179020) (lf 12819292319) (lf 12819292319)) (node (lf 1777873) (lf 8560181070686570725444) (lf 1777873) (lf 1777873)) (lf 3490121)) (node (node (lf 14362591384) (lf 1157503178955145228) (lf 14362591384) (lf 14362591384)) (node (lf 7969930299079227113608) (lf 9224281842053018107918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523751471) (lf 3277179)) (node (node (lf 12148088997) (lf 141301337702450) (lf 12148088997) (lf 12148088997)) (node (lf 14027448521) (lf 9002956948562189631514) (lf 14027448521) (lf 14027448521)) (lf 113643749955257345633878072) (lf 8043600158137004769310)) (node (node (lf 11289920815357227335731) (lf 7748371176069194350600) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1794139) (lf 16778215474) (lf 1794139) (lf 1794139)) (lf 3211529) (lf 9372080991117006307372))) (node (node (node (lf 112711552966797) (lf 9298276018015710412876) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548449) (lf 8560235083095773691916) (lf 1548449) (lf 1548449)) (node (lf 2007205) (lf 9224480030123436720196) (lf 2007205) (lf 2007205)) (lf 3375457)) (node (node (lf 50031738724379) (lf 17248141326) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 7453223280784909303834) (lf 1679437) (lf 1679437)) (lf 7852679219) (lf 7379481334988652527632)) (node (node (lf 89464347826477860678565896) (lf 1044943976006484038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14363033811) (lf 115459727441956) (lf 14363033811) (lf 14363033811)) (lf 114248139091603013227069530) (lf 9371927861033094037534)) (node (node (lf 3825655833) (lf 1125974681821003784) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855771) (lf 134153975529546) (lf 138003407855771) (lf 138003407855771)) (lf 3490073) (lf 9150539919346505515054))) (node (node (node (lf 1187857) (lf 9372081013107238862932) (lf 1187857) (lf 1187857)) (node (lf 13758963909) (lf 9002749776382260445198) (lf 13758963909) (lf 13758963909)) (node (lf 132506789159081) (lf 8560235117180634153034) (lf 132506789159081) (lf 132506789159081)) (lf 3342697)) (node (node (lf 85837127663781805736280076) (lf 1157552657918656538) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8117504253868195217548) (lf 108861986488346) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13724936103172250681428) (lf 9371864807339775852568)) (node (node (lf 90673421238059478307602444) (lf 1157562557281550418) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16443416773) (lf 9224263839749136498724) (lf 16443416773) (lf 16443416773)) (lf 9445872513900345131228) (lf 8855419032465845207080)) (node (node (lf 67623924949019) (lf 7231763265011608305676) (lf 67623924949019) (lf 67623924949019)) (node (lf 16980353237) (lf 909834881834975282) (lf 16980353237) (lf 16980353237)) (lf 3211559) (lf 9372062981116543303732)))) (node (node (node (node (lf 92369178460297) (lf 9371927876426256826426) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228341807) (lf 127552744914956) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 1108000964973576242) (lf 761945) (lf 761945)) (lf 3178821)) (node (node (lf 12147990681) (lf 882794046778015752) (lf 12147990681) (lf 12147990681)) (node (lf 99135754527527676485877828) (lf 1098956382189010958) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429734148749316948012) (lf 9224480056511715786868) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277175)) (node (node (lf 1319071) (lf 13288874054) (lf 1319071) (lf 1319071)) (node (lf 8191291231262545068174) (lf 8560181047596826542106) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672215) (lf 9371927859933582409756)) (node (node (lf 7583703085) (lf 8707502788712033533960) (lf 7583703085) (lf 7583703085)) (node (lf 5973385241) (lf 137450094542886) (lf 5973385241) (lf 5973385241)) (lf 2105593) (lf 8855355984270085161004))) (node (node (node (lf 42334217805837) (lf 9372081006510169096264) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325151) (lf 9002893890470824935436) (lf 17114325151) (lf 17114325151)) (node (lf 1712289) (lf 9224263857341322543172) (lf 1712289) (lf 1712289)) (lf 3293515)) (node (node (lf 1261056277933719577) (lf 17248124940) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8560262142083443753096) (lf 9076842997451894620174) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1648379043382935598) (lf 3441021)) (node (node (lf 161631833489447) (lf 141303753916466) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432081) (lf 9076843004048964386842) (lf 14027432081) (lf 14027432081)) (lf 9445854497302006923448) (lf 9371783745845017919518)) (node (node (lf 11363716799950966136882) (lf 115457848393736) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033349713947) (lf 129755526299716) (lf 50033349713947) (lf 50033349713947)) (lf 3244301) (lf 7600896323561772761134))) (node (node (node (lf 43432789811215) (lf 8855419053356566134862) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105529) (lf 9003056020057410568204) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 9002920943954426413126) (lf 66528037642313) (lf 66528037642313)) (lf 3490145)) (node (node (lf 6107389979) (lf 1157552657113350158) (lf 6107389979) (lf 6107389979)) (node (lf 59929625469003) (lf 9002749782979330211866) (lf 59929625469003) (lf 59929625469003)) (lf 8255332435) (lf 8043681215233716191248)) (node (node (lf 101716168335497) (lf 1157540566511796298) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 137449960325156) (lf 64327135158341) (lf 64327135158341)) (lf 1144052860663316666) (lf 8855211866882985787432)) (node (node (lf 3825541145) (lf 7748524298456525225992) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029609626) (lf 129756465823826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3473693) (lf 9298276001523035996206))) (node (node (node (lf 26939175854089) (lf 9150666044325327929434) (lf 26939175854089) (lf 26939175854089)) (node (lf 1630279) (lf 9224119712466432475150) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 9003056054142271029322) (lf 8255283307) (lf 8255283307)) (lf 3211631)) (node (node (lf 14832345243) (lf 1157532867380150308) (lf 14832345243) (lf 14832345243)) (node (lf 8707854109071898083468) (lf 129752707727386) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104933028053) (lf 6346391615862070296604)) (node (node (lf 1062946280693858444) (lf 1157562558757945448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 65426781003847) (lf 9002920925262728740900) (lf 65426781003847) (lf 65426781003847)) (lf 2089087) (lf 9298275998224501112872)) (node (node (lf 137451571470490) (lf 7305604284502109274124) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087583) (lf 1098986069003108402) (lf 6376087583) (lf 6376087583)) (lf 3424553) (lf 9371864823832450269238)))) (node (node (node (node (lf 900812294652559497) (lf 9298077857433082495048) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228309023) (lf 882782497342373900) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 1126027458379579442) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 12080873624) (lf 1157540562082611208) (lf 12080873624) (lf 12080873624)) (node (lf 128106595147973) (lf 8707745986390446866446) (lf 128106595147973) (lf 128106595147973)) (lf 132507057627309) (lf 3424633)) (node (node (lf 1351717) (lf 17248698450) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 9224263834251578359834) (lf 7583965263) (lf 7583965263)) (lf 1144050661371592886) (lf 8043537107742221467678)) (node (node (lf 11879702697) (lf 7231817306008113594376) (lf 11879702697) (lf 11879702697)) (node (lf 14564384981) (lf 13153894450) (lf 14564384981) (lf 14564384981)) (lf 3350935) (lf 8855364991469339918380))) (node (node (node (lf 11611021453) (lf 8855392030659290234956) (lf 11611021453) (lf 11611021453)) (node (lf 96718788214909369626001440) (lf 8560181039900245147660) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1941737) (lf 9002920942854914785348) (lf 1941737) (lf 1941737)) (lf 3490125)) (node (node (lf 1515673) (lf 1157540562351046668) (lf 1515673) (lf 1515673)) (node (lf 1486246156383649867) (lf 9076897040647423164430) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7584194641) (lf 3359103)) (node (node (lf 12215189671) (lf 1044942876494856260) (lf 12215189671) (lf 12215189671)) (node (lf 1728595) (lf 9076897047244492931098) (lf 1728595) (lf 1728595)) (lf 69827377979499) (lf 9298077834343338311710)) (node (node (lf 1499191) (lf 882780298319118344) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 127556637229126) (lf 121510733439179) (lf 121510733439179)) (lf 3408145) (lf 7600959373956556062766))) (node (node (node (lf 10671497359) (lf 9298239990318203011150) (lf 10671497359) (lf 10671497359)) (node (lf 9445588753034933305504) (lf 9224434963340837355532) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 8707809067571555745862) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3195235)) (node (node (lf 12550660251) (lf 1157560353694859278) (lf 12550660251) (lf 12550660251)) (node (lf 59928551661581) (lf 7231871359099246788634) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867123) (lf 9298275985030361579536)) (node (node (lf 101716168319113) (lf 1157560357721391178) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564368595) (lf 9002893903664964468772) (lf 14564368595) (lf 14564368595)) (lf 68727732084845) (lf 7600959370658021179432)) (node (node (lf 12416639145) (lf 8707773004689676255240) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 129757942218856) (lf 6241820701) (lf 6241820701)) (lf 3522847) (lf 8043618184630142189620))) (node (node (node (lf 82209907429036952849055752) (lf 9298276037806919712880) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 179226167328839) (lf 111060204470286) (lf 179226167328839) (lf 179226167328839)) (node (lf 8255266891) (lf 9224434997425697816650) (lf 8255266891) (lf 8255266891)) (lf 3408241)) (node (node (lf 34636696870927) (lf 1157559255659610148) (lf 34636696870927) (lf 34636696870927)) (node (lf 5302214727) (lf 882790193923768346) (lf 5302214727) (lf 5302214727)) (lf 16980549813) (lf 8043537106642709839900)) (node (node (lf 1433647) (lf 1157560360539963508) (lf 1433647) (lf 1433647)) (node (lf 14564384967) (lf 8707809048879858073636) (lf 14564384967) (lf 14564384967)) (lf 8523800639) (lf 8855220876281263800364)) (node (node (lf 4094074925) (lf 90169349013516) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1044943972181000242) (lf 8523604047) (lf 8523604047)) (lf 3309875) (lf 9372062982216054931510))))))
set_option maxRecDepth 524288 in
private def p22023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14bc34f85a30202044c2e0870500921b440ce807e820300bc2c985990ffa165c3ff82a90fea115c1cc85951002162469c810109161b4402687f6809f137417183550b2616643fe85970ffe0aa43fa8457073234a42ca8801086a10ac4b8848d09161e1c3fb863b05ee00bc026804f0da21c1408081d903aa1d6c3ee812b0b3d18ee1b782e38b2616643fe85970ffe0aa43fa84570b2a20043fd84e705c6110c226897285c7164c3fd842b086a34a42c98595100216643fe82a90fea0b8c69987f687c3009417642e38916098c4a142a9886a0aa400084310e620ad422a87f904c2164c2cc87fd1a821fdc19285951002122c1f0858904ba096c6a1802f05c618ec2d0867f098606743688d4580420232398c7311a87164c6a087f70552000421a825d04b6350a3fcc5931a821fdc1548001086a097412d87f91a87023c6a186d08ff30aa40008431086a0abc398c5930b321ff42ca88011a821fdc24582a9000234a421a825d04b6008c0108d0f011a236439886d100ae1fe414080b29a8334a421a842b04de34ce176802505ed04062ca8593100208241f285990ffa0cb40ce81150b2e1ffc2c4825d0a5e1a7434f85a10b46174c2e0865301de01ec20e80c30202014c68787308553164c2cb87ff0b321ff421a843104b6095c154845508b21d6c69982b708a20592699c5930b321ff42cb87ff055211643ad8d451a8e005400986eb0da2044c1ce832d1a661fdc6a08d438b2616643fe85951002122c694825b04a2230c01a81790f0d34ce2c985990ffa165c3ff82a908b21d6c00986d1002a1bac6a38d451a5210d42158d431a65353e01580fc9a87164c2cc87fd065a165c3ff839d02263506017831f80fe17042d185cb01710aa669485930b321ff42ca8801086a10ac154848d09161e1c3fb8d4f1a82350c17b802f009a013c3688705022a06741f28209063e16fc2d085d301e1353e2c985990ffa1654400848b0fee12343c38d290b2e1ffc12d825103b207543ad87dd0256011c0be4d418b26165c3ff87fb0b2a20042738d41114611044534d418b26165c3ff87fb072a165440084e70b1214bc34f85a30b8216643fe82a909161fdc24687871a5210d42158d45063e34ce13782f6863f00bc02686d1022a3502154cd290b26165c3ff85990ffa16544008589114a25c415282a91a8a0c7c34085a30d3e351c69987fb09ce0e542974d338b26165c3ff8d29114a351c4b882a50552250c4a9828b06aa34cc1c78d4d84fa352e1348d49996a188a6a3c1d903b61d6c00a86ea9a6734a44528971054a0aa42c985990ffa351418f86810b461a7c2e5888d0b2e1ffc2ca88010b1214bc27487dd017234ca18fcd290b2616643fe8589086a10ac21184c3064a0c7c19687f70ff21b4417b8081063535160cd819d0eb6004c3684d439a52164c2cc87fd0b2a200413687f70916229415489709a830cb403f4d3f8776255a69ec5c9016d34ee0ce832d098534e610483e50a5e15ac69bc69d1a6b1ad43594d3381361baa698c43504ba096c026808e9a5f09ac696c6211a57337409445ed8bda04da30fc5e90bd7193430f459f91f6250409185eb0b3e09aa694c4470b26165c3ff85951002095c128844b037a1f74693c4e9124d34961f280f09a47099c30bc43d0c2e3486354865c9a3f06240a04d1d92ca02544994cc785aa331a2d6c6a90b59346e2ca859319c3154c1e78cae8beb17d4670827c9a330e141444d1787da037407e40df8452037c0854d159a0e1832689cd0501e13446211831a9a1f0924211810a8c9f10742c086bf0c9d089630181b884170464105822504bd22e645c88bb04bd131e2cc84c69a1b182c11f4739897a12da393c73900b2015c39347398e7201543df4d0b82560592684c5a90cb5341e2d1869e9a0b10742e986b50ca1340e35a85fa9a031ad432046578b4e195c20e463f8cb218fa35fc6c10d7d23d647b88f504bd33fe1ca835c99fb11c429c48b1916622c412f49039206241412f4cfb81e206e42ea86a10c090836095820d037933e6225845105d933de13682b699eb244c488825e920f241c484825e8bdf10f42f7813499e708242c683e5047e03c430586b50ba533c611f86830d0a183a677c36706a133b635a867e8d5b1a543564649883a1924360864e8ce31aa43384ceb8302233a314c64d0c5133a622e827c8bdb334c2f6459f8b3e1882673ccbd04f533962cf85f499c717d413f8ce18b3e18aa66fc30108f23326664843c8c6b1a5431a4cdd8b3e17aa66dc43d0bdf17bc355865e99b3060409c4caf8b2a164c657855499af0a3c13d4cb18b2e164c6584cd585b23342669c6a90bc116d635485b499a311e4667c59d058133366518634999711f448d4cc98cca18dc1614cc78582331665b82668c6f193431b459d8c6e10f42ce86648ef3166c30b82688eb316642cb85930ef21dc4257875899870bfc660c2c3197f09fc65ec6250c6532ee1698cb9858209ac65bc631196b1aa430b4cb38b2e164c1c1851c99630e1c28e4caf849209440f84cad85a609aa655c4c9087932a621e827f194f197c312c6ab0c491986330843c8f63165c2ca87b10f9613a43e64ca5870a0d4a651c6950cc1328635585ee925f24bc26d84cd126924be4b584cf125d327e17f82c2993b11d44924c9b84b6095c09d8160993310d421882810559) (ReplayFast.packedGroup 6 0x164c21a842b04ba096c2008001008e0bbc015859b058e00a446588650116015c37040478b26165c2cc8881005e011c02080f10f5a1b842eb8197065a01fc2d2c5a50b8510062c985970b3222042c48435086210ac21182af106a0e4c194864b05de00bc0108d13062e1004432464b8b2e164c2188435055e20d4015859b11ce23a414888948b5316a4325459b8186165c2c9825d059200a443d8d0f01921d4a1bac4350856097412880451a9e0bba04bc5970b260444089871b0de61d6c04b888f09da1fba184c4490b2a166425281bb044a164c21a84310846096c128844b087e0ab418484e712aa25141318173004a00844ae88db062e0c044144309922a165c2c984350862098413182ad106906ee11285990b2e16542c98589086a10c426e844d0fba140c0d881bb088e11043778943111a23f44b887fd12a60ab4147882b106a20c441b83db072a0c9422c81270bc2166c311830905521e3a184c2070ad61acc35b85a10b461944321841d06b60c241ba82788ffb1bbc3ee87fd10430e141a746ef888e1f742ca85970ddd1ffe05d859f01e11ff62238d1c8d271aac349406984ba0a24057806901b2343a377c50303761bbc11247dd888e08943ee83691a391fee21a825d04b60a1400c803d00c6022a3fcc5970b260e2c28e47f7817a02c2377c2a90db716642ca85930db61bbc44147f5812a24f230fc61f04d11f762ca8593089e1f74245848f0fcb0aa43d747dd8b3216542c9888305521b6a3cec45d0ee91e1e4bd8767928e0b4c4af476188b21d823adc5970b2a026404b85028e83001c45147318b2e16542c988850a1621d2387c41d0a5e341c32946ef891e1eba36dc5990b261b6a375c5990b2e11cc2c988810de21dd4418845d0012228a36dc48b09221eaa35ac1cb0a3d17ee49a809512d516fe098826682e309ac098c61f024d040612d81010b2605c42ca88530b322134128817d026108960808171055205c42c9859510a6166442681318f3a1234492410182e2164c2cb88510b2a214c2cc884d02021d9c22c81310f3a123422289708407329c21e416f80420622098c1310b2e164c4288599109a04043b384590b2a214c3f284e9089e11144b94101820200bc08f85930b2e21442ca88530b3221342c485bf10420e64194845702de1e7409587e509d2080c0ea852f0d3a1684112416f832e1234103816f098633b42fd45bf820200bc08f85930b2a214c2cc884d0dd6000400986db022a0674196807f0b7e16842fd86b50fca04ac3ce848d040e05ba35ac5930dd6005437780130db6165c428859510a613a435a46eb8202164c2cb88510b2a214c37584e909ce1f94420812b013a10d412e825b1a8a0142375c1010b2610d412e825b0dd6351436d4705822233ea375c1710b2616544298599109a1bac095879d091a06ec4bc46eb8b32164c426832d033a0454080802f023e165c428859510a616243f2820303aa1ad437781b90c0618142d085a30b7e182c2ea807b047e1bac692870e8dd7014c2cb85950b26097407980991a1e140c3a080ff11e11ad62cb859310a20e740ea859510a6080c08a811f0372180c2d08d3c8203165c2c988510b32213435a84590ece04b408085930b3221340b8859510a61e74246844f12f104062c9859710a2166442686b508ae208422c87670dd61b6c0b8859510a613a427387e5108204ac3ce8101013a1c3a375c43504ba096c009808e8d6b111435a46d1839a070c02446b584a205c412d85930b3221342ca885312e212340bc879c8d3f258c04a89308d0710f466682be82e31a7c0b885950b32129409886828d3f16542c9859710a2214c3f284471a4d1a0e2ca859905c70b8c252468184ce187c0924171888e00bc2ca8599094a05c40008681087e164c2cb885110a6213412e8973111e115c22c88210ece004c00a86db0dde008c0108043033a076c68788f111b61c3c67980ff0e811a062cb859310a2165442984e909ce1f94420809d01361c3c377811107ca0824078839d03b602ec2cfc5d30d6a17220b8c5970b2621442ca885302e213a42cf87e482e316542cc84a502e2165c2c98851109a096c12b843f02ca1d9c22c844712e518ee2d286828b3f16542cc84a5005e164c2cb885110a6139c420809d01361c3c377811107ca0824078839d03b6174c2d085c90176167c3b38003007e1b6a2cfc59504ae1664252817104b610fc0b242e384b609440b942a984b60a6e12881748203039c0b3848d00620144461404f8d0a18b2024c5930b321ff415487f50652165c3ff84570b2a20040248787091a16240cb84c30d02168c2e581010dd6076c0898399016d01262c985970ffe34a42ca880104b6094402484e90fba04c40ba40498b26165c3ff81010dd6076c02785990ffa0aa43fa845707320ca469485951002162421a842b12f214bc24586a30fee169431682e30536012413082f685c7164c08086eb05521fd400080051a621b42080c2e30b2616643fe85970ffe0aa43fa8457073234a42ca88010b12096c128863b0b3e026c04c87dd0e0a080c0ea852f02021a740be85a1023e08922cfc2e30b26165c3ff85950b3e200231dc04f05c6164c2cc87fd0b2e1ffc694859510021e1c24689790b3f13a404d87dc809f11040274049805e164c2cc87fd0b2e1ffc15487f508ae0e64194858903b6)) (q (ReplayFast.packedGroup 6 0x5e43d54073808a168435986410b2a164c2cc888304120f9401f85971102162421a842b10620e64039886b09ce15ac240845105ee0894131835c80eb1b6c112407380e6047c02285a10c06174c2ca85930b32220c10483e5022200fc2cb8881086a097412d82510492170c07680c300ee1fb403a86dd0116017c0f881fd0ea101d62cc859300de00c403a87aa80ef13a40ea81b880eb04ac04d801e80e701142d085d30b2a164c2cc888307ca044401f8597110210d412e825b011e1b74039886b00ea13a43f685c300621eac095807701361baa03bc03f0b26166421a825b04ba023c36e859511060f9408880450b42174c2e18033020201cc4358431088a33da03ac5990b2601142d0807310d61acc2e98595110608241f285890ace15ac240853b0b26166421a825b04ba00fc04786dd0b2a220c10483e5022210ac21185c301da00cc061810105ee0dbc1b383d512d60ee443c40738b26166421a825b04ba00fc04786dd0d6619042e98595110608241f281110b2e22042c4842b09ce0e542b584810b860d74019826105ee0402024c5930b321654441820907ca044407840458b26166408885971102172402286f1073a076c05b4045807e164c2cc843504ba096c02286dd017a023a022c5930b2e1664440807710e60e3c32885dd0b2a220c1f28111007e1624022823903a2012405380bd0ea20ff420e810900f201d444840458d3a164c2cc80450fda165c440807710e60e3c03986510c1617742ca888304120f94088803f0b120944124823f0b5602f4295850b0092029c3a883fd0432107440c81f1018603bc0828079112101ce2cc8593047a06640ca87750f56164c2cb8599110216242d580bd00e614ba03bc5930b3201143f6869d0c1616544418209022200fc2cb88810b1210d412e825b015202ac3a8804903a2087c11f85ab017a026c047886b0dba0e540cc81950a5e1dd43d5807388aa025a022c60b0bba17242ca85930b32220c1048111007e165c4408589086a097412d81d5008a1bc40738415071e21cc05480ab0ea2012410f823f0212014c04586dd00ee16642c9823b00e60424054875080ef164c2cc85971102039c1cc8831071e21cc20a85c9008a1bc40ea860b0bba16544418209022200fc2c480a901561d44024821f047e04240cc80770eea005444840ef8ca217742ca85930b32220c1f28111007e165c4408589086a097412d850b0092029c3a883fd083a0414029807501161b72073c5930b2e166444081d50b2a220c27485890d3a14bc2e480450de2194407784550b26165c2cc888103aa165444184e9036208241f2811101ce00fc2c484350856108c12e825b04ae02f404786dd006604042cf883106120cac0b2841d023e02940dc86f30c0a0d9c2d185d50d6e03b42b380c3076619122cfc43508620adc13680a481df11542c985970b3222040ea8595110613a410483e5007e096c12b8705017a047c4488165029a1dd2022c1d502220e7405b403f8b2a164c2cc88830b2e220401780ef0de2044c1ce81db0b3e16542c985991106165c440803f0fda13a402180450f56129411281bb0e3507f60638818832f173434285f8831f044c3ff403f8b2616640c787750b2616640cb87510b2e220407786f103b60e740898595110616241288249016e172c01185a303e2183440c81fd043208fc0cc81930dba00fc3d5418f8b2616640cb87510c86165c44080ef0de2076c1ce81130b2a220c2c482570dde08343d58207016e02b42e5813b0b461f543068221031e08fa377c1bb09ba164c2cb8599110203bc37881db073a044c2ca8883016e172402285a10e3202841f2820906de1bba3a9c6a10b95167e38c83e50b86167c05b47418c1a08fa0cbc25d032d191629d83d510f1190e2cc85950b26097412d82490042008c32181831a1e1f543a880550dba010401f8225094a1b6c49246438b2a164c2cc88830856108c12882490042008c0128caf03ea0f5c47088190a9221e22edcd15047d0c7e089831e8ba321ac04e87ec8b4f169c32240ef805e16642c985951106165c4408589086a10ac12e8021004600943a08d0f0e321d4408883e50412170c2ea85d90b46169c32186bb0b5603bc3b0856b009206ec24080ab05da21cc130836f071e0d7443545ab8b2a164c2cc88830b2e220427384e910d6026c3f640ef8b2a164c2cc888304120f9408885890856108c10f875301de17442ec85ab0b4e176c35d81070ace0fdc29d83d710f11d4e2c9859904a209243a947618b26166412e8d0f0ea2094412488f10ea7031c0f888188e8316542c985991106165c44080450086089425281bb0f560264248886b09ce25e238dc49112f11bce2cc8593086a10ac12e825b04a20bbc164802900560b1c43c808b01fa343c43086dd0e321d4402b80c911951bbe2c484350856174c35985c30ad600bc24082f68dc31a942e7c6590b9d194e48a8919051e2482325c45b0e81175e4a882ff12b1170e10480f0808f011c273859b888e249a184c5990b260c2422b879c861316642c987611061025e12d82571a15011e22480470612025c1aa843508560bbc200c42b04ba09446a780a086eb172c3508652812f0c2402283550141011e04b85970b26112418483dd086a10ac12e83750e3608240238753017a192c17781978046008468740478b2e) (q (ReplayFast.packedGroup 6 0xcbc21c404d820e0ef42d485de8097045401983e301e101261b483508083076c1ce841d06ea02da01bc5f5026d004600885950b2609441248027005207c440d8045006e0162008c011119d004e0b982ef0949004602685950b26165c12e84350846096c124801300820a9404686e30096004408580a9014e200428f8731115601c401188c6802301340098041054a09742c98595086a096c04686e304921d5402a87db031616542c987550026013421a825b04ba0104152808d0dc6015c433828110ea0ff42cb8885071e004414f82570862012c05980550fb600fc1968115009216242158251027606f43bd87f1087e027404c837105521c741a987af04020b2c0188d1305da0f8c429409d8022164c2ca80490b2e221443784eb11fe04843f2404b8022095c026801300820a7c025804904a210ac218837100d306f4051404b8b2a164c2cb88850dea0e740ed804d00260104152843504b6097404686e3022a09dc2118249067e0e1468c80b710ea02bc2e3810b0d82191c1bc83f310fa0f3418c4041802616542c98597110a00fc02084590ef6004412d825702ca013400a8161009209441248d1f1936039c0de828100d2027a020c011009225cc47d85950b26095c12881bd126206d43f84013809a09dc2ca85930b2e221401f88370652115c1cc8013053218b434285cd0082222c02586f503b602ea025c5930b2a00fc2cb8885106e115c0098041017a228a020c04d08860a1c024843108560e140208371017a1fec05040138b2a164c41b8011009a012412e8435086210ac12d8257000202343718071000e1dec0b28287050a0e14221837110de004c45d88c506ae22fa009c43508460422008c5950b26165c442803f04ba10d4215842304b6004404686e30026012c41b844508ae235c03888c1020a008c012809d12c5012e21a80110862111422882b68027004402684450025010644c8049114e16542c984310856227c1b8835710dd004e02488a70b2a164c2cb8885007e096c12b88a308b214943bd88ab02c60e2c35a4011823e16542c98597110a00fc00080410202012c00980110ef61bd422c81d9031e044c1ce81970175012e02485950b26165c442803f04b609240bc84590ef60544025890d01de236a025c5930b2a01042cb8885007e05e422c877b002a1bd40a886e3022a012c080800104b6092429485270176172c35085c100fa062c3ed81811211063e0ec814e82f3013402082a502f2054405e801682f3235c2ca859304b609240bc40418b2a164c2cb8885007e096c124883708ae111446b8041003605440bcc90b01df06040774041888a16542c9883704ba10d412d808b020a11440204105809a10d42118105050604260128318808300fc2ca85930b2e221422b8049086210ac4a08371008221ba082c385009901062ca859304c60104429404d84b6092421a842306360624073404b800216542c98597110a00fc12e843504b6106c20c832d064a1b8c429808b00260044026804b005e1dec37a87af0e3a0764102818e820300fc2ca8593033606743bd80130dc503be0c587da81cf16542c98867007e12c43ed40d58cb2171205cc113017102764ac83d311de0edc43e4049886a10ac0dd844d088e0f840244097870a02ba047c11303b60e7405b86e10a5d01de32c85d8809310d4215804880e701cc38b870b01aa1bf2039c0770e6e032440b4049889a0122022c8e5125607bc4894035806a00a402240598b2a164c2ab40378b2a164c21584230aaa0f5a01ac42b04a2097401b80fd086a096c124808b00e600b401a82c703120164223892480b310ac128825d01fa00fc2ca859300b21c74246870080b3097421a825b011600fc2ca8593011e123437187db10ce00c402c88ae811f00fc2c987a309621e0201ac5990b2a089425286db006901e667884c280ef033c063874e80e7096c128844702f1011e6758908806f00ac02240358b26096c12888c302f200d436280370d9900d601980350e01011621a842b011e06ea01fc5990b2610d4215825d04b6094401f80450e3203f403980770eb606ec02380270de6022c1508018808f094401f842b04ba164c2cc80450e3201dc0dd80fd0b2a220c21a802b0de60bcc1b7804710d501de128803f085609742c98599008a1c6403b80fd0b2a220c06d8d17103221e42a48557130101ce03b803f00f201cc462407980f200fc2ca8597012e140c1b786f2812f164c2cc80450e3200fc215875b00f210d404e8401011f111c17940738b26166421a825b04ba00fc04786dd00ee01cc45340798b26166421a825b04ba00fc04786dd00ee10ac12880450e3203f40dd88a7118a01c401388da80ef164c2cc80450e32165444185971102139c27485d080e701c446d842b007e094412e85930b32011438c802701f9012622382f6808b16542c9859911060f9402285a10b12165c44086b300921204104856b09ce21ac03b803f04e61bca024c0450b42174c02489250b26166401f825104b601cc0be87ab02d623ca03bc073007e16642c9825b04a2089403b817d0f561b6c01b88c280ef01cc2ca8599007e0b8a039c44b00e601142d086410b2a164c2cc888307ca00fc2cb8881086a10ac03b82f704c209b443584e719fd01de2c985990b2a220c02285a1044a174c1f28111007e096c12885c3006e) (ReplayFast.packedGroup 6 0x14ec128824903e6165c2c98435086210ac211837107a21e040b9819b07720c623d5c4450a76094412481f30b2610d4218842b084604f40a882b7050a0a1c18c838507a20ee601380450772205a3d1c7f90209152e2218920864b152c2cc85970b260c923c8c4ad0fa51e063c887810f9d1e761b985128f23139c27687b48f1f32cc3fa892c8f0313a43d9477f925615e4494477d92ee15e44ba477b894e10f23bac5ed02491dbe0fe860508c9041621f81048ed7339c15f475f8b6618aa0cbc5990b26065a2e0c2ff12310416224810480fb01f40ed839d0b821d4c05c454b82e616642cb85930fa212b43ec4105886210d415684230ebe0c5408245458a8a152c00840138b32165421a842b04b6094400941978ed6065c3c0476b82e616642c9879f095e1e8a3afc43f0ebe10c421a8449055a041632985990b2604140b987c1095a1f123b4ccb50ec3099c48a41d5851e075413d475f884610d4014831a8113022c04481a300391d6e07e820f01451d561f383d68ea300a40854187830e06240cf813e8e6308cc085471d897a1aac24b471b91a2234c21c44618a4a118238cc06f007118e617f82be8b7716ec31c47178ace34d4686470b838604da382c3730e030d541a746fd86e61bd61e783528c5b0b4c31646f38a4a1192278c52509e11bc60df81368ddf0c0415f46eb817a0062371c291134d1b861bb827c8b930a542e446dd8c6232d465646db86e619e2368c3851a320a1c19786d08dab0d541a846d1850e0d4c15186a883c3078429a46cd85420a1417c82bf059e09d2362c2d30d83198421e86350bd618b616083af0c591ad61b9827c8c5b0d441aa826a87ef0be4316404d87ee0132359c3cf06a11abe1b183508c230a2c30846ab8ce2170a354c3c1078e10e2350c367069d1a761b2834e8cbb198421e86350bd6197234bc43d06020c220acc159038a04fa34ac2ff0d051a3625e84628d13099c01c85bb0c411a16144828705f20a2c309467d828a049233dc2030cf30bfc13f427985fe09e233bc3af058519ce101827c8cd70b4c34146698c2e1722333c3a30a6919960da81288cc732dc15f465f851e09f232ec26b06860b02040c0810035196e05e801c8cb30a4c13e4655852a2682328c52509e519361808cbf057d191e16c864580e200e2321c29104f9184630882848c830534092463d82860492317c143027918b6142828b04cd18561698613998a0afa308c2f9057d162e16c82be82270c0413f404d821e0132020c113008102ee1cb80ba811f163c047408d8b1a02322c0c59719f914be2c7852e8a5b163c29640ed822203b2295c58b0b0104562c7852a80ff045403f407b822a01ea261c591098502de08980b68acf16342b345698b1a15a2304c6590c5d180630486008b7718242dd45b38c1216ca2dcc64d0b7116c632685b08c1f1a1431e460d8cf61a32305c6950ce516de34a85b68c0b1aac33545af8d5616ba301c6a90d1117e63548668887b199421e441d8cb610722fbc655083917d6328841c847f184411f45e18c1e08fa2efc57908f612e203ec11500f9091623d824481cf047407345dd8b2234ea2ecc1191a2d037e08b80de841b078c1064089823a0222045c11d011503f608c80fc898b166426245758b2a15d229cc5970a71161e2c985868a6f165c29b45358b2e14d2299c5970a65042e08b810a8b0b164c2c245838b26160a2b9c5950ae515c62ca85708adf16542b745d58d4217da2e9c23f083a342430945d1847e185430945cd828e04da2e5c47f08ee2f32122c47517cd063621e8ca30cf1061e0c382450319172616982668b8f11f423a895a8b8b18942f142f789a20bda2e1c65d087916f623e8cc08b57154c2d4c3af1991168e6a4827c8b4332f416144e589be13943f4459f9a9609ea0eacd4904cd06ee2af84928337066c0ea85950b2606ea2b5c28f0a530d5c1344527851e0992091c1b50245147e32685bc896b10d4218827105590bbe02282b385de0aca22bc5250a2509762cc825d08ae117422c882288af16642cb885d08b62092217c149026d107e2ca85930796154a20dc67b0d2d106633d86ae84bb16642cb825c8803157c00843fd85a633421f0c12907ab10f469085e087730ee469f88ec87730ee41da88ea876f0de431343b389ce1db2082c5990b2604121bcc6950cf10dd6245822486df185c135407592be256c2bc807486bb11fc1dd82c2865711ec65443298b32165c416887708ba1dba192c8650f9612bc42e41e58b32165c2ca81e4861318a413f42f789ae25b2177c1730b32164c40484af10190b8e32f8caa856716642c987b70f7a12b43dd42b18cc610f214fccdb026d098e494825b0492095c12889070da233d212ec7690ed6115c3af423d8d5619da09ccce3027108ee333843c83fb197c21e41e590fe1dcc22e882e83ab15342a480108377066c42d854310b106e617f8952833716542c98807101a150440541978efe12b43be418f851e099a0c5c7890a9a1e520bcc8c905b225f20b9c4b5096200fa071c5950b2615540718552821310f4653827a820f08942cc8595107212b43c8848d107904163df8829095e208a080c7270da902ee08881d7017503c623e84b7057e18dc33e40ef856210bc15940e78672022a04ec59503ca13e429a408d841215a202cc41f08420bca02ac3a1081a)))) (q (q (ReplayFast.packedGroup 6 0xa2c38b893b02962564220895d05b621a427581bd0fd50b6e022893b0372004c2e3843108560d541b88269196617ac3da414b8b32165421a80450856004c176884b05b60b742cb887f03b2171c22a814b08a610741aa850104d21fac30d81210c16125220ec4dd0b2a165c2cc887f002216244348503072a06c432b841d0d4a0454283857f07c205a42e84717808a110c1508959029a22722a5c045010223e417c81b90f9e16642cb854b088611344ac895d097a0a1413882a1113a0ece0a683b30ee1152e3e78045002610d421582ed0a960dd625683748a97011404088f9127610d4215801305da06e43e785c70b32165c2a5895d08a611cc14585c10922177c2fdc4cd0992255c659895e8bbf08ec2e18cdd196a04a427682688b8316642cb884904ce137c30b454b807e011404088f9127610d4215801305da06e43e785c70b32165c22089590b8212440b58763109222f422e82670bd6152c21e45c18102004c12d825102ea01142208959007e020447c893b086a10ac00982ed03721f3c2e385990b2e16543cb87a70eae0b7c22e88bd0a96170c1f08cb503621f74134454b808a16542c9842b084614f4283896112be154c659802307a506e602281b904bb170448d41b98102094412d801302ea011421a8423062a1f3c2cc8595085606e43d0885f097a123c2a5883c83730204128825b002605d4022843508460c543e7842b0372124408382ed04de110c12e892083730204128825b002605d4022843508460c543e7859908561e7c25e848b0a96041a0c6c5df09a20632040c013008a114422784450e2e250c4bc81b901020d541ab882112c90206228844f0e2e004c2228045037225e43e585c70102170c00984510ef2250a040c451089e1c5c009844512e201140dc80810bf610d4211828b08b60a1403587588bf7004c2fd897881031c5c009844f12f201142288445037225c404085fb8a4a1fe44bd40818e2e004c2288943008a256c2e38435085633e42278979088a25c42fd82d5118606e43e584230b8617e422f828b052a0a144528081063106e6009897112b610d42188423062a0ab40dc825c8e2f1c5c3e6c045123517ee2cc85970f9a21243b184df09ce11742fd4717886a01142158cf9088a113c22885990b2e16542c9871712e6250416982250bae1edc3fc89750af225dc2a987e7109621243f285090f5a210a3f3c5930b2a154c1d78013008a171c256877b8b3a0af22ebc435008a10ac67c8225088a113c4b980130b8e16642cb859508460c542eb883d057e20ec41c863709be1dea38bc71705a6114448a4717897a00fc21a8045085633e4222844f08a2004c2e385990b2e164c2c484310f9a21243b181d908ba207415687e7111e099441f839507ba1c5c4bf81150a3a1a9464c883907fe0bec32b471783b215e42bf85070e3a081c0c9871684cb2514218842b06aa0dc41328cb30bd625fc283843c8fcf16642cb8849086210ac29287e509be139c1b885c3196632d413289468fcb16642cb884909ce20fa3e6c5990b2e1654425876508b2213a355c6ab0931199622d8124808b1994022891e8f2300442cc85950f221f323eec3550a051dfe23a85c30e3a19c44ba84990882157c4bf4737828a00da20fc01311b2238446f8579007e004425e855f11ae110446d44018a821cda159c013124a1dfc159803f0597110425e8920856724ac3bf8401124d011620f825b04a20924165802b03ea0114014818905650b2e21a82cb070a00a468842cb85960d4a3edc369069d09ce2e082b9086a108c18a84bd08aa004c64e84dd0b32165c2ca825b04a2217c42e84e709be13a442a86610fce12d41bc825d0e7204bc0bf817508a6065c139849110711f2e00984c9099a1f2a2a5c54b05d91dae180876a8fb316642ca881d091a207a3eac92511e605ac45b47d392c20b4c4a447d185a624523e7c01312491f2e4b28cb312f51f1617c82848f8317bc48647bf8c06170a095c12b02e91ef648f809519e9066e265819a820b051c09a406b80d60c62009c10504b60924224816f00251eee0da89308f6f132426689751966258a3dac95f12ba1ece264843c83e71ecc65881f28f67096c12b8251049233d2332c095122517ee30b8264896711f466740138966112c0094109851e0422287c5250a1d166e332892c8967041412d824900520622192cd2d04cd0b16162897e862718a413d42c5996617ea0cdc4d9126904162cd810503361fe4494419b8892245426e843f033611242cb85950b2610c421582c508f624ac4908553079614941b8891f06ae21b425987ce858b13240cd81050b860ac42fc841b058a1ecc29283250626011c0a0813d037e050c28884af08c11ece21f8920858b10fc49084c90a0a165c2c98525064a1f643bf85950b2e1f5c3d984dd033611242cc8593086210ac2a983cb058a0dc425287cf02ce13b41f047b3889623ca3d7c78f128d115e26484568f5b10c4215834d06e11eae0c081348f47133c2e142f785ee1e063c089808337164c2ca819b0aa610ac21187a307a61124225802300251e8e2c9859519c2066e0cd892a8f0313242668985196625ba1dccd350be9098e30b8268833714ec224810504ae09443d1877f04c6111c49387ab002606f40cd41f3812a247a0cdc53b0856108c0cd838506a6008c1eb419b8022) (ReplayFast.packedGroup 6 0x18dc003825b04ae059400984530046249c492892111ca09cc366809306ce247a008c0451996170c669863d000f011400985990b2e171c04087cf037204840f284bd000e0b3c008847311f625641698941089a25cc13a87b706aa170c30187bb09e900463e781e5000e123c25e81b90102004449082d30886110447b8945009e13243d7404f85a6004c02285c7047633742cd401185161f3c0f28007091e048425e814b0372020400980450b8e165c2ca88f912b2110c220893b12ba17ec16d843d047617ac66e826902520d5c275895710c60a041a7400783ca1f3c25e81b9002601142e385990b2e001c4ac8443088211cc49d895d0516099c2fd8616800f048400881e5095e1f3c25e84c1029606e404080450b2e16542c98589086a108c003801b107a1f243b2884f06320a0403681d90a3a211439f8509071e0fec0878223120225d429684410d361a9c35f85d10a5605a40cd877e803701140098435085609bc1764007824200440f284af029601142cc85970b2a10d42118473000e218c3bb87d710660c64032801b0c961b7a003c5990b2e11cc090801103ca12bc0a580450b2a10d42118007104e01ac3e140078f9e079425e80811116048400884af097e052c0dc8277002601142e385890732001c304804f0d4a0a5c22689730f6e19843f3863512ee0af42bd83b10bed0a5e02280130b2a10d421582ed08a61d9426e81d90a5d001e0098595086a10ac211829705320984176883d0f921d9418c8065000e1b620f2c121029606e413b87cf008a16642cb85950b2610d4211887f10be1dcc18c81d900a60b2c282851d050211cc41781e50732256429686a3009e0b74154884a85bb0c8c1698296859710d402284230b2a1664090814b10be0c642cb887f002206e43e78081002610ac165844d08820bb442587670a1221c43e68c9905a607944a042cb80a6011400985990b2a096c12882a910960b74165802f05b205f447c816b0f510b762ca85970b3221fc00880450026114c3b384730a120a0443842cb80a616542cc87730b2e21fc008844305960a84140887105f61424480814d11550b2e22181e505b90aa60228013086a10ac17982ed04de00bc22181e505f504860a581b90f9e020402280130b32165c21a842b05520bb43e6812108a611cc165803f06060ca442488390502210c28489288653004c02285c705a61d9c4a2857909920ca43e943038b32165c2c9843108561474659828106e2217441c885505a6139c4a242cb851610d4022842b00260bb42cb859304b6094424582cb0a3a0a040ba8106859712342458435008a10ac00982ed044a171c1ba82cb130225243c085df12090b2e2ca85930aa60ebc15e87690c6104863e782cb08821f3421a80450856004c15482ed029606e43e780810b32165c2c9825b04a20484181851d19661e3c16981750d3e21243b188390f2e117414087d88607164c2ca8553075e1f3421a80450856004c15482ed02961f3c2e3830305a61d9c19484d512590ca62c985950b550c0e01f85990b2e21243b182bd0c6218d465a86610a0e25d41948946824300fc22087cd086a0114215801305520bb40a581b90f9e02042e385990b2e0c0c3be812106eb004c02285c70af214f42a087670ef50c0e01f8441086a0114215801305da16642118cb307a20c0c4a0897705a615044234303885601142118cb307a2164c2cb851d007e10d400982ed0b8e16641818541024325243e9890510921d8c090832988ba099a181c59910ae0a0419442a9889a0aa449342c58af20b12154c7cf0abe24ac2ca859304b6095c12882490aa632bc1e787bc840f164c2ca8553075e004c02285c7199105be2cc859709c9052e0dc87cf05f2081c0b7814b06ea09bc142414b82de081c226844302960be40dc87cf01020ecc142826f04e20a841ff8021055225cc46082d90fc90aa600985990552008418187d505b21e5a1ffc0130b321d8c24882a90ead0ece0b78207089a110c0a5830705f206e404085990b2e233446b88db050a09c415083b3112505be103844302960c1c0b982f903721f3c04085990b2a096c12480110f2212b43b9828504de0a8442582d905f605bc181c8b3029a224217dc8d705bb00844604207808a004c2cc8595086a10ac17682dd044a081c256884a85bb10d4215814b060e1f3c218842304b6095c128824905a60b6438d8265804222e2103c7cf086a0114215801305da0dd4040826508a60be40dc85c70b321d8c142828b11e610d4022842b00260bb42cc8597109200fc3b0812183b2137430d85eb0c1610f424b853d0a0e081c09087e30a0220fc1ee83950ace34dc08a4265886a0114215801305da052c0dc87cf010216642cb8455088211cc14582dd06ea10d4022842b00260bb417d830305f2171c12d825704a2092413288f511fe0b4c2e04265886a0114215801305da171c2cc8265083a1d8c3b682d307fd099601f8435008a10ac00982ed0b32165c24a82d31092170413244958b2a164c4a2855f12920a243d68552883b004c2cc825b04a2107441f849102ea1e9220ec5990b2e16241ee83ff05a621243f281d9072a223c38743ff928a1f9427184ed09220f8216ec5990b2a004425687d11095052e17c81b90f9e020402285990b2e165412b8251111223e42a58011095a0ffc43f8773050a)) (q (ReplayFast.packedGroup 6 0x5bc1d3880f072e02da002c5cf073600121d3c4dd09ee00d41f28566833304743698199033a1d7418a8810874310cc08b81d703a61c7c39684fd02dd0dd62198255022e1b0c35e852b0a0a14d426e84f706e90e6621282470a2e161a10dc1170232085410d872f071e01ca0f0c4f90ae9027608b8119018e0e3c039811d0d920cb40fd8433021a02740f083290e9a155c26e89830ace1aec2be8656871f109412385190b0d0dd62b3874c800b001405c40cb8196045c08c80d181a21bea03ac53b084a091c2c28074865f1c4c063874a8653031c1f2874c8647045c08c811b0dce031c3724315886e096423684c680eb045c08c8073085a093c29d8573060601d408b8733023203143834303822e04642a68543010101d608b81190a8201d439a42fb89aa133c5c3425f85ea097a17bc28f0ce50bd6143832f05110bce24384f485e315b42ac42ef8c0a178a176c2a1050d0b7623a85c285b705ac09242cb88f617ba162c291028a1a0204bc1170236025a15ec55f09961aaa159c0b70ea61d02154c295051e226a14dc1e303ba04fa132c2950a4a09a4132846482f70a94142417782ee09340bd429985aa1a2214bc01d002e0e8419c810684f30c2c66b427388fa18e20b1c1df033e04ec0b1426f874e0e7c14342658bd619b212fc2b7050d097612e830706162ff212eca8d05fe2a3a12dc4110e61095e2af84f484a30ee42b3424985aa198c1354225852a099a105c0710019081e5ff829117e507e61c580b083ef0bd421482f083eb16cc31041f38522099a0c5c18b08c907961e583528373056c09e419b860e0b0a0cbc28f08c609ec0c5c6290cd905e616982be82eb146c0f04173870e0d3a0b7c1e90b0105a6681816c82cf0e841d580b081bf104406f414b875a14e2098c3cb06a1001e00386d0825b001c3544055800e0152087c0070415041e003843881c7001c12f40cf83ee09040fc40c98a1a12e2040c0350e9901d6064870880db17ac347406b89ea34ac3484069826209a2032c4bd092d013e20182230c9d011e386873d018e2012022c6f70e4a033c390403f876a333a01ac815018e1c5200dc47f0776132c66740138ce218c2008c4790d05001e21a80450846004c18c8007004e32ba003c5930b2e00442188435000e11a401a8451055a004c140851d0565004e01a800708620044234843508a20adc0a8825b049206142ca859304a2004c01381f10aaa0bba009c431086a00440038469006a1144156803f01c634640098011000e10c42348435006a114415b8045025e0544156844f03e6096c1248185025a006c0a182f70b8e107c0238065060e1ec43e0403f807e0114016403f806a001c218801108d210d422882b7002a0ab4097844f008a10ac21180210632028c68c8370806b00440038469086a10c412d825704a2059400a8035055a12d42268068806b094412d801302ea011401a80230faa009c0274035808a246c008800704ae096c23481650856011421185930b2a00d42a983d319660ebc00982a10b8e006c2cc8597124a248448a8929097a0b4c01f88490a0e333a01ac7f908460114124825103ea001c00884690026095c12d81650542114c00d828b028610d401a80210632062417740358856108c1eb824904a207d412d801302ea095c3ea803500ca01ac4a481790d02240a035c0130af21e1c0c54065802601d44b04011808a004448d404f886a108c12d8249063206240cb401180221114128825b002605d43e78435008a10ac22182ed08820194169806b050a249c169844504a2096c0098175086a0114215844305da332c0278435008a108c18c8013088a00843ea406b886a108c18a825d020d019600884431229013e11285990b2e16543cd87990f2e137c25686828023004c4928011097a0192008c011089e113447d804f12810196008844f086a01142158013089a0bb403587d100c9013e008844f086a01142158013089a0bb416985970b2a013c28181b1044a332c00381430b26049c2f485e519a618dc305806d097a12b42e182bd075e15142a9897680db01940b38496809f0044226844f00d60d541698435008a10ac00982ed009e0192035c25b00260a6a032c25b008a004c2cc8435084609243cb87d500420c640c4810702e61f1a027c435008a10ac0098011089a0bb41698225199612b43318cac8023001c0228013086a10ac008845119f204bc027897112e6250416985d7044a01ac3db87f90fce1df2027c065009e001c008804508a2332c0a1801300da250c087828f0102254c46187c502430b54341410f8026165c2c9876f0a4a25ec28e8373087a18a413c87f912a50206009843508460a3c4a9828500420c62036c065000e00440978435008a10ac67c84510846096c12b8251049212f41398285063201ac16982d904c901ae2cc85970b2a212c42484e90fc501960278435008a10ac0088cf908a2332c0098979128a12f4169803f0e3a1f643298285058a0be41038980809f001c008812f124e004c26584cd009e12f44be8d1b12c9013e2cc85970b2a05bc3f584e110fd0046008804f12e6133c498404f924e004426784c9002624bc49b8933196609ca008c013008a332c21a8423002223f447f88fb04e60a1417c8319002623f412d825704a2092434182d9004222c2008c01100261f540228ccb087a) (q (ReplayFast.packedGroup 6 0xbfc66441ed88fe0bda0f0c3af07f9076e094849903af182c2f2417f99ba05fc3178126833f0dec137834e817f02f405f80ab027e05040cf816483a711e41488668839f0244532419d88ea0b4c34a419988ea10f20cac11b0232027a0c6c1cb027d06161f5856e83070e1c290417d88fa10f20bcc15b003905d60488a8e82df19e41b985a906a505b623e8a7e82d30a8c1bf828682c717a4093414f81222a320a5c269196e0b0a09dc1c308ad04e655b843f157504ae1be835f069d04362d9866e81d70df41a740e984d2352437040df8522353206bc3e7020d03561c5828681a30e0c1a740cd824e13ac23240c7836a01ae063806b04d6188430e8cdd0c1a0bcc094406b8912121403540c7856208ec1b7860d19ba13d42488128818b06fc0d740b988fe2a2205bc47905a60dba04ec28f04c502360a3828f00d1020635a834e80ff0a440a2806880fb11d438e407b88f219aa03cc4c909e101de26486508083163c020407388f205e2028c1eb0295013e1d1817480970ebc1b98352808f0a5413440458666022a01ac30b030204e2019c4d101d100c605e87f701be02b200fc3790be100260e58140800b067c116813b0305000e20485848003013c00080d70002013c066804f0002045c08c80d30df1000608c80010e0e013c08b80d08003013c01a8481022e031419180c7008e012c004823903da086c095839d00620204194808d0d6e1d4c05c804f018a031c08b811d0d920c8c023804b001208e401a848103da00c41948081011a1aec002873b0d7218ec10b8729042a1cbc00080030e3e058c22a846f0bba007a018c04f018a0c8c06380470096002410d812b073a045c08c82170e520854397811d0d9207ec01a8481084a043421b8051003e0cb4018804509461cf401983e300e61a1c06a863f0cae01ec170830500a60ae418c874280e7047408b86c9065a096412384c308b21c7c09d818480630cb4018816d0bfa340c06a867f00fe130c000800308aa058c38f4051822e047436481190936127439e8051006622d2025c11d022e013c06280c70d9200d408c85910b1a007c3a6849b093a1cf40288033110d011e08e8117009e031406386c9006a109408c8247032a0674022801f093a011c2ac8584808f047408b804f018a031c364819d003e00d408c8195008a127c39e849d065202040fd848100fa023435d80770095002608b804f018a031c0fd8323021a0464127842d0012105420b8391072e0e741cd87470e8a04ac39d8399074201cc2e883750a760c0c27b85708013045c02780c5018e0c8c01a84810232011c0e781db03a61cbc095872d071e01cc03c80810652155c181808d0d761ac435f80b707f61d1c28d8009013a007a05bc11d022e013c06280c70d92043432b832d0a56007c282800880f3093c21684f90ab615c2023c11d022e013c06280c70d9207ec1918035090210cc0868119086e1784686823f0c1e173c002873b029e02dc07585d306520f8c1ef804701721d1424d800104da007c15b845500f103ae02780c5018e045c39d841300a6045c02780c5018e047436480350902109408c8437048e0c343a1831906360ae4140874707f601cc2c2855909421cf401982e0816f043406281fb1a1a053c2e886bd0bc2169408e8117009e031c36480350902109408c824701d601ec20980310066011402384a3010215a429d80b6829f047408b804f018a031c36481fb006a120408c8327065a011c00f849f008a00c40b440eb8bc2174c2d280eb00f503160278117018a1cca03cc19d065a01e200fc11702321c4406387488013045c08c804f084a091c2c180730866095429b8323023a046c236846b003e05bc0a7800300121b5a0b7c11702321bfc063871e829f22b42bc88a88257013c09588128103013c08b8119010104ae08b8119065d040e23d818c81ff0e1c1a940e98af21452072c36506a1032e26a8660817711dc15e40b78b0a01f603e85490a861d3a03ec4010e6501d611f807701d9013e08b811901ca238a01ac11702320394471804f01ae00d2027c035022e046402780cd0df1013e0698035819610dc12c80bb0236032c376804f10260e740ed814f02321c1c08e86d3022e1ccc086824f085a09640ce832d00ea00d42ba807d016e080410280e90fbe1e3418f800302561d7203ec11b0dda047436981170e6603fc110821f00fa1ee43f984410002000c0b1875c816f06741594075833a0e740ed820900ea040c159407587ca0cb4020404f829e032c08d86ed02321c1c08e86d3022e1ccc03a843304aa0434127842d03c202dc0eb81cf03a61d743f987df062a0e3c4088073065a100c0be85750a6a05bc01a850510060f941cd804e82fb046c37681190e0e045c399810d09ba13f427c880f006a0f7c1cb8250829f032c21b82590b2202ee2628810816f032c11181e10332046c37681190e0e047436981170e6601d42198255021a093c2168259047e34343a080d50b9e001469a85d5100602dc3ae80030176203c1d385750a7200d422a846b07ca02340a78811023e0cb4246807f0f1a00bc0be40b78196088c0f0819900ea02da111c1170e660464111821f00e60e3c3f941e18232032c38381170e66093c216820104121f7c0f08034816f046c37681190e0e047436981170e6610cc086823f1a1a173c69a80051006) (ReplayFast.packedGroup 6 0x99c1928cb503520b72039c091012a1f6c579802b0fb6111c04a8bd70fb6113404a8475176a1f6c04a809100e60b4c16f8b21075b008c52240738fb6113c04a809100e60eb41338cb5177a1a145908b71004629140b583250352170a1d6c44105160a1c62e829513ae2c5405e815501b20284280809e80e71f6c220809501220eb4148828f13ca2cac63780bd02aa009c06c8ab101420c041aa8072875b1f6c1d683b7812a2f221d6c2670c3618d413940d781ae0d4a085c0230042042a0c4c241049a06221d4c2a105090e7e0d0808a86f329dc1808b9c86c30d841a8436d887619320f5c3ad03d614d21b5cb4b178205ac508435983022a2201fc4d7007d075e23e816b05b212f40eb4207840e0a4c14a8bec862f051c4e342f58c3e04a2128c25102150abe16984cd06dd0a765d481b517c90a5e04a8b4e85132b1c4f9816b15ed09665a78095168d09565eb8095175108460e58387016603841a94043817a027c021821101f9052e1488301029508861ac83f51a0905a61aa837307dd055e68c8ca5070a001c0b4840704420bd41e1810682ab02f405740e382aa055c07141f184e207c41434221869e08841a9424b8496078c07e424f8b96106c23c8bd2849301ec5bf4247812a2e8a0ffcce30269000600081fe841300041b541f180020e7a0f4c001052d001e0008006825b0004096405580020152083c001020d038e00080e2833f02f40bc40d780020a2420382f5069e067c06b419588ee157c26582b10c1a106427783d30a9d05960e5813f0a42119c0f484fb075214e20a9c29d0509047621d824882370e0c37a411988ee10f208bc47506f1040600c8143012f0a2c034405b88ea0eda002c145024d000648884ab0002127c2514001849e091c00081f1022e128c08d8255015a091c0578387039a009c12c8005031204f2002c1170946047408d8097023209540568247015e0e1c0e682af00320dcc0158425086e009c18b8259000a054c0b28101095a112c02d820882a7045c251811b015a095412380af070e0734127815308820652157c433023a10dc08d836d055d0466251811902360d9c05044b586ce05ca257c30b04f512862648cd0820312840808938895b10cc21b82b50942016c46e88d511a2135417b44ab922e025c251c09512391286080893f0526225a0cac1bd0329127e08b8119023602bc1a680a086db005c0ad82ac85530d540b8405b823a045c02d410185522284148894e80b71c9c08086cf00b61b1a080c11d022e04021b5c36b06da041a036c04700da01da24ec42905690fbe1478d4c87b70b5465c439f873e0fbc0834395804600941eb4251845e02c2116c0d9021507fe116825083a306840c441b7870e1bd20cbc147051e07540cb827b0b3e188c315862507b6334c2fc8ce5024e119409b813503fe07441ca84eb034a06dc30385a706b612ac1a2c34503f9126e2d885eb001e09a405a849986aa028a07ec09f01460fc407e449587020d4a248c2d5199d123e0158ac6891b0a4439b437988fa2f32186c3790619122e264850e890b11e4316446f8ada154a105c295029a082a236c15b027d11ae222843f17090ede39c83b704f511a61478ba6806f0a3c0a38036840311dc100445d88ee2f0222ccbc708fe2eea019c47b006510e60a18136886b11ec5cb443188f62f4a20dc47d08f631fa0ebc1d7024904562ed811480670ac420d8032885b14c428e442b87760b02211cbdd09b22e9220fcbad09a22eba20eca9b09962a5a115c22b0b0d105e18382be882b305c2648c148827315421f8c5288132d942228c5c880711e465d440189b6133c5b2844f18c10ffe1c5852084730b7c0b5823887f711ec646401f88ea007a039c6dd00e50e661cc8447087e2f821f5cbc1088e2f0a1f1c5eb0c6e184413343df9632111c58d40f1860e03c20f7c1ef178d0f4e29185770a390e9e1d3844d08922cea1e8c5bb05810ee618085a10225007e25e801e87670dcc08943b1876211442248b74876330f42258b5a874f2c342238b0a87470e8c63b8443187d0e8e220844d18750e861d0844b089e31ea1d0cb75088e2dda1cdc3a1088a0e6a1d0c3a115a50dee1bd8445089e31da1d0c44115ad0e6e2278b3487332f7c2208be4871f0e64225838e873331d42228b74872f2f5421f8bd687232f3421f8bca871f10fc5b9437f86fe10fc2208c7a86ff31d42238c7686f72ddc2208b7286eb2c942208b22862b0dd4225831486f3113c2268aca86eb2b2c2248ad4865f28cc2288a06865b0cb45c0844b19150cb6227844716fd0ca61948b8108a23112194c44f089a2d72193cb4f089e2f62191c323170211146444323889e11045be431f93f611344fa431b87962d0218cc319087e110459d4319966a111c599431588a22c2a186cad708a22c32179c2f30b8501160d18044860b005c073801c86070b7c0c742f3996a063a170cafd08ee2bda15ec475176d0ade23a8ba8819b053406642b3852209ea151c295029a1a0211cc43d0cc2170c2f5860b19a608e413341d783ae125a140c47517ad09b6148859e803f12dc00f810484a30684071423f88ea2f0211cc665092d088e14582748443101c3aa421f828e05144ca421b837a083c050421788fa19ea05cc0b914fd08560a6806883e704a424481f2841329fc23c8a848403157c2a841fb88fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c6224011812a00445da8223088a004423c804d032a08041c381730dea0d4c1aa83af072a337c66782d9063e069c0f0439589b2133c626420188f200441118445032a01341008c4b09aa009c21e8aa10c52337c0258112840311e40088223088a065426785c3087a07f430186290d260e541aa81a704020dcc37a8353075e337c0138aa48403044c10083eb07eb115c0d2807687d7009c5514201888a009c54e41a788f2133c33086ad087a18a42e186030abe13d40d38201075e1b6c1a9439588f200441118445099e10f431481950db60d3a0f0c0231471065606e804d185e30cc26785c303fa198430186930d5a065461a839506aa0d44359834f075e30dc1b981e0835706ac22b43958a4a133c03b84ef034a157c22b86fd186d065606e838702e61bd41a98355186e0ebc0ca4223802201342408453057202545ae815716b22d7c26784790b8610f433086030c521ab41118355072a0d4c1b98113004e29a21cac4cf012a2d741d783cf16c2157c100832f834e13d2111c47906a20ebc66782d90046280a008c479009a110c2288011044633bc1b380a501ba0f3c0b981b116ce2dac5b782fb16da0ca62af87bf00f1088e22882968023009c228809504460ca453584cf00220b64011832e8447009c228844308f201346778367014a0ebc1e7834f02e606c41b982fb072a337c1118a6e872b0ee4536422388f2337c2e18a7114e6180c079c55f00f103761c280d680230c04008407d809a025411181b1035206d41ca8443009a02540528c8900fa027c05e89e70c8205ac0118a5280fb013404a80f314a605ac16c807c814b33bc1b380dd01490e5608f847909020ae42298c4502ae30cc0118a3705b21a0c180831f804e2a82111c129024e05ac11182398046110c5074223823e1204026809508a6008c50a8cef06ce088c0b984d5099e2982111c11f0902114c0a18479044605341d78023004e28541e483c306ce0d3c1c28239017a07a211cc98f19be261a111c3af0046293c1b38027069e0dcc1c28023147e0ee44f841ed88f2133c1ea41e188ae06ac1004073887a333c31482cf044609f2037c3670d6501360f6806f08f208e40f0804d00e611341c28387063e30d4024802309aa0ebc1fa8a2e863f0134039838700de08e40f081ed06e611340248023075e0f3c18f84d909aa313a18fc4790772333c16c802713dd01be039804d047200ac0f0806f03da0dcc227844d16b601240118385070e0f3c5188c2d1882310c0b584d508ee0f842e1843d03fa069466986290d26144c67481248473078403781ed009a01cc1b9844d09ba02441c2838700920da45818b0f075e135411c8b05077e0f2c5888477087a18a413e829307d6267a11cc479199e337c16c8a6700420c7a0f0c06f03da013403983730122109411c82d3031e0e141c38b1d009213540f04239884a01bc0f6804d00e60dcc2278091070a0e1c233839505462b3458e804909aa0f2c11c8477163d0e560268073070a10940488395004a27da1cac073009a0e04212806f03da0dcc048828f090a09f43118cb504d20d541a88131077e0e544fe4467884a10de0488af0884b01bc0f6804d00e60dcc0158425086e0a3c151827d0c4632d413483550d66119c242c4d908ee0bda233c023149910de2128073009a00ac03781ed089e10cc26a838516c6012401183cf1476316c23b823888670e1c1c28c58884b01bc0f6804d00e60dcc169841909b213540c78387070a10920c7c28f0b46063a212cc6d06d21aca20cc4790d89101e31b848480df0134039838503da01340398441089a02440378b09070e008c024802b189228d41d78c3b09aa33521fac2d9199d01be0f6804d00e60dcc220809100de2c5c0248369070e0ebc59b84d507fa2c8c1df8131167211dc21e86290c86269c1f5c0bd07bb009419ec75b014101be0f6804d00e60dcc2208447089a137401583eb18a60dec024837d0702008c1e783c3020e291c0fb8c7907ba0b7c0b584770b8610f42da8cb50ce218a401c8267092e09fc037828b09760be419e43eb809a0da40f6804d00e611041a886b3075e0ff41eec4d909aa0e1c64943d381ba02820f6c04d0882111c22684dd012207b46238b3300920da401586b300460ebc1bf8c9114aa136423f849083db01340398385088e024457b804d089a111c039837306d20d441d7802b0d66009c12783d303da31fc62a84d905ed07b6223807306e60134015844d06d21acc1a883af004e093c1e984dd03da0faa1e9cc3d18620ee454f41ed851e01cc1b9827d0c4632d40c782d503da111c0118a5e83db13640f6404d809a111c193c09517ad0a8e14785a306050136048809515e60254026829980462852026c09501222bcc226804d01b702545da404d889e025416f804d0532036c16f802f07ea01cc2278095054626bc14a82670c3616dc322802914d50a8e04a82a307a60a3c4eb838b13d2135403e429985be00bc1fa844f012a11d419383dd16e226bc14a829900e2009c53543dd812a0a8c4ed83d3051e275c1f1867500c90c9e04a80db82d62d3a026c02f089e111c22684dd012a02f401581f702ee01340b58326809b025404884070a0213fc3c980a101ba036c06c879b07ba1e543c487230a9208640264407813e1e0c06d81a70f110fd604a844117a90f4e04a899105be) (ReplayFast.packedGroup 6 0x49a027c03901ba004402681a9009e069c0be8221004628140da8a42844303742258023083229020bec1a7009e06a401c801102fa112c01184191431080616981db86aa0d4c1d78cb882fb069c02781a90072004402681db036a08040ee817c84030a3c0118a57087e106452d41db809e008c4ff41a7809e03de01580231425013e01c80dd0056013c5dd804f035200e40158011009a03dc0da8bce81ef00ac0d3844b03b60a3c07b81dd049e10f20fbc3a108ee320a0eec6290bd6040413e41db888a00ac5e541a780562d32080c3730e0209a207bc6f502d21aca027c1a90072004416a804f011f037404780f716960bcc5a8843f08322d4a07bc44b088a03dc179841917bd03de22580dd08322f02047c47908fe023c225844517ce2f045ef86f506e6063a047cb4b16ae2d4c37a843f06e6063c5a8404f80220b540d2803901ba00ac130804d036a03dc1b9804f1786063c1cc404f823e00bc240816b02ee07dc229878508aa013c0558799011e1ba207bc2d50dea0d4c1a783af06aa32e423f8be881eb11ac07b844b157a319c07a8c9081ef2dbc5c18a7301eb0c040ea4039809a02541008039036a2f6201cc0950022080401c80f501ee0a6416a81a7020217a41f18479072d0406094816b072d03de04a80f7017a26da07bc039040200440268095136e008c08f8261004e03641aa826f06e210a407b809f032a0c140458100812f025c00c4195849a094c0de40f580560eda06cc0bd0142028c07a80d9037a07740564039805602545e4809500722ef4008819503570bfc0ea41958022025416a829881e7053407940398022025401c82d305aa065421f8023149d065604a802314a100e60268095007203b62678bd8807302540d5803880770a440a285be807302545eb84790402047c008804d012a0244168894d129606546308023147a05ac09481db0bd215942b185b90bd618dc01d8039195a162c16080ed06420882168c19d00210926180807a84470b4c3b542018056080404a822318a210045b2847d02fa112c011863718be28f4013858b060e2a9a111c01100560804111804d012a09242678c73065a0b0e17f82d303a90926147823916e2008c2258a4518e20c0c65a82dc84730bfc189817c844702541918409099e088c5b88b7d05fe10fc124422388961114643819d18dd08060158011012a08040268095087613542678c73065a323c169838b0d0908065e4802308fa170c3308cb50c6a08041118a0705aa0fdc341422388fa008c225802714a22acc16a841684030b4c1fb807a83db0e2c0e580b100a214820ddc2df0375078623a83fa837705ac19241ab887e2f520d3c295029a16fa0cacb65036a3182079c12701960f52008c02b002101ce66982dc802301cc008804d012a31cc61c84cf08a211245b88c71036a11d41f0844918e211445b8816b075901ce079844900e600ac10040f3805600445d940cb829a0a4c09385e30c4a181413d80a58952118a039c02b002202940398449087e30ea039c011005602941d184cf00e6032c61d844516b606d41ea812902d608e2065c02b08862f2a052c02b0022029406580dd08921144015804d18aa315c5b184cf036a33bc1b383cf069e316c19484328197037461640a58056004402680a5076201cc2248c3f034e06d42e181fd19a6180c3498194814b00ac008804d014a33bc1a88353187e069c1aa8373070e170c0fe8c410c061a4c1fa40a58056004402683af079e02941a7835506ce30fc0d38c430b8619842af86030d5a0cbc2a840a5879e0ebc0158011009a0dcc0528c3f034e310c1c381fd0cc2157c62086930d5a06ac2a840a5802211441a68373079e0f0c1e4802b009a02941be83870362041c0f084d50196170c21e860b0c0618a413e828b04ea0b3c17581bb16ee03cc5bd41bb8b86334c1f0812702d6116c52481bb149907862288c8516f213641f0816b00fb008c525407380562f34008c01100fa07840f6804d044611246778367004e0ebc1a7837307722ae4267807284470ae4224820199de0f3c12741ed83c21124008832683c302545da847d03c105be21e862902dd078602681a700fa10f431486db087a18dc1a983af193d06560938143028e053401181e113a206545cc41e19716059409f81bf032a274c03b870508ad065609e80bd03c101f603e819501ba2ec20f0c027002e0c14043839e832b036c03ec011012a11245eb844908a2110c02680dd18ca318c5b484cf036a33bc1b383af07920f0c1e7834f18ce0df423f81070b86333c66982cf024e09d40a682a713b100460f08195002201f42f486370b72334c23c809503da08041118023142a11e40b582d90b16191417c8285054226da111c04d012a1e8c630420188f2013406e8cef075e0b0416c87a30046290a0f6c02719a6013410080dd03da2aa2100c02708f2013404a822283c30654008807d19a611e4026809503c2080401382238f462ad2100c5c309b213546778367004e0f3c0b98ac283c3004403e85e90c6e178c312847906020b0c1d781e1002201f42f4863708f20c0415f82d105ae0b0c2f1862519a6013404a80910b86044c13d84d9099e0fcc1c683bd12d2259c3244195802201f46698479032907861d98352832b01340ca85c3034f13542678395036e312a0b2c38702ca05ca0cac04d012a)) (q (ReplayFast.packedGroup 6 0xc3418a804115da03742678091009a002c2288367159a0d3c043837313360a4c13e862503fa11e4047c48f159d0106583845115a100060488095009a002c00083a7099e06d40208b0708922cb2020c3a701ba0104581808f01e6267a047c0dd023e115405e808706aa0d7c0458143024e178c2f38ca10c1a01dc2798b0f0a4605940c186f115bd022e00e801706720ab2043c0bd06a20d3c05180a10702083c1f681bd03c607a2020c4490082049c1b385e319a60d3c0b986050d26170c1b98b3d08c2129c2454001823e024404a804d00161154240845300022cbc677836701ba0ebc1a7817316360dcc59f84d5009e10f4314863704fa0a2c13a82cf05820b24592404f88f211dc18d8b2480031154026811f0902114c04880950016133c0da80010082049c0278cd30b8611e423b84b5164e2d0c03ec3cb19dd010608f8455028605340a38041027e07141b3834f017e01e610d80a280e7083c0de4041933a33bc1b380bd0146028400b820f007a1762000c455023e120422980411662013c0a1814d134a00040a38ae2800302f409e813f038a007400b8271054e01840d08001014203e4045404f824e178c2f38cd30c0a18342e18461090601e2020c04f15c6072c09f81430081013e0a3804180e6049a01dc0dd15c2059458e4039828e00c60e1817c80230d4c1a783af06aa100a005c03b009e00e406e802b0022002c05e80270082021c1b98381070e023c1a886af03d2050c1aa807d071e0e840a584cf00ee1494345860d0c0a1a4c158846508ae122c14781bf0aee1164018855a80fb004403e82df001600e40158087017a0dcc020803b009e037413586190c36187465a86250b6e18345dd83ef04fa0dec14584cf09ea00642e184870e31023e1a683d2810f03841a9407d807603da020c00b017a008c01d804f00560044026811f01b20d540208087051600740a1807c810f06ec509407d82e20b7c5094041807600ac020845507210106027801104c200e406e800b004602f4013804d023e03641af804102860d54034803b00562eec015828f0721010600e8017060a021c156400b801600ec01589b48017010401c800b070e0dcc01d804f00560044026829100fa09f40ee86230d1e1a6465a826906aa1acc09c843d03ee023c240824e811f0e3c0a58079091614fc63f844b16f501f60088041052200ec0278039005601f40ee85e9024e05341c8407d80220104148803900160e1c1b9803b009e00ac0dd807d0072004426a806d8522190c0ee86230bd210f465a81f2808300e4005838706fa00ec02780dd005600440268c57036e2754219808f18b61acc01183551476010403682df18a609ac22280c50c41023e06e802b13aa315c130853b01960d541a8808f16c6112c2228c55030a314c07785330abe0a542928832811f023c209818f8a4a094a047c47707aa023a065c04100da157c62984f5088a1a44062cb6319ba023e094816b011d002e01d804f007203740158011009a1bd41a783550272002c62b89d518b601042af84f50c1a187413582df011f008c51d404198aa104c2258295042a2d8a005c04d007200ac01d86f502720d3c1aa804f0022023c005847b13c5002e0268039005600ec37a8139069e0d540278011052209a40ee859f0c3217cc2ff868f0c4a09f40058041031e03146418b9d09e601fc2918b7b030611140df842f18f103160268039005600ec37a8139069e0d540278477019613cc27a85230a8e03140c1418f990a2e6c23b807f029731f42258b788083013401c802b00761bd409c834f06aa013c008804119062e7403b807f18f211145bd400b87f200e41a7835500220a4413486190b5e0134015803b0dea04e41a983c907860d7c083831d004e013c0b28023001601041858aae808311dc02080cb8742032c1bf404189e613d42858547035d002e6408c85155a292c27984f50ac201c4020800a811f10f415881dd0c1a0a4404789e104ae278a09cc4d9099e320a047c28f0522277421f89de8077013c01c801104420aa40478139070e05cc0b286f506a60d541d7802701c200ec0a584d9087a05bc0ee8301051e0a444ca843f132d052e01c8011009a063c148814b03ba2b04267843c831f01344f58999099e03d6180816e80770374015847f0076167c14889bc807711fc18082bb06f2266401d80f481c303840aa408f89aa0aa4110804f00720044026802305fe05bc23f808f0b3e09ec1aa86230d6632d413382d51439023e145828f0522063c225843f137202f406c801d06aa050c04782d5142d023e0b8808e831f286416a89bb005602f400e808f0836050c14c41398552088401c8011009a04e416a818f05a20b5c21e81dd051e008c52e843f14b1063e008813905aa0aa41108039009a1bd4359837306aa008c52e843f14c22964267828f05ee0aec2cf41398552088401380390022013409c82d105ba11fc36041398dea1acc1b98355031e09ac30c8625022604e216ecac3192a0c0421f81d519250b5e23f8bea85a313642678c968553088401c8011009a106416981a709b213542678c970dea0dcc1b68027157d0a6615486b28443008c026803901ba06dc00880dd04422842129c295029a049c177846484430b5423e86c0840317ac20341b789b213542678c6b036e31a20d3c479070e08040b9417d8bda) (q (ReplayFast.packedGroup 6 0x4130803b08a6010c0478159007a0dcc036826906aa01e4055813f028602d41a882670122059405280dd05a60b7c03a827d0c4618a421e85ad19a6013c244800f0246266a047c03101220134005807f02ca029401e800106a60d3c1aa82690bd60264008808e814b13542678b3e811f0004005804d012210f402780c7011d026601d800b01222bda036c07f01ba002c0488aef0c32189401e827c808702f4043815b002e00741af8363067202641c08106807b013400082610076114c018828b033e01fc036834f06aa00ec06e800100160134048803d0086029403f80dd014d01b603f80dd00da029e005809b81222bba036c091009a002c000807f01ba026c0438043007600f41a883730522266c4d584cf0832052c036409b809a00c400082610076114c0ac807f02ca199c1be838105160374005809106aa0d8c1a68107013604fc23980ab066a0cc400e82cd007a02dc58d80a7162502de000800b009a024414889ab1346029e26784188137050c0ad803d0086026c052c2910196266a04dcacd02e20b7c169807593ee0094589404380860a4458d81b51599010e4cd81b5135500f658c8291135100ee03f80dd0002002c0268091087e00ec0d880750516019c05e80870086027c00c835f06c6026401e838101fa041c109833b066e129203ac03b0352069421f803100fe059406e800100160134048807515ae2b4c5668ad90a4a077421e866d0d32117c045c4a70a2101d601d81a9036210fc240803100fe037400082610016013404881b507be0c640ee843d0cda01d44d580bd010e0d541af859f0116050c0524075829a118c03a834f06aa12a42cf407586e602fc13e8623196a1264134403b887e1204018807f02ca0374000800b009a024401d8ad707be0c6459f828f09aa01d407989aa807710fc018807f02ca0374000800b0122133c01d8ad3159a2b64147852503ba19b4347869908ca13cc0a18355027e0d3c0df879c8077133c21f807f01ba0004005804d012200ec1458067017a021c00e801906aa0d7c1b1814302e2049c16785e70c1a13d42ae80990702041c19d84a5041a010a04cc0bd06a6055402f840b04a1019e033828f0dc5019e32a8b16807710fc03f80dd006204cc000826100160134048807501de019c01d8b17031e268203ac261017a021c1aa835f00d2050c0454067899e10fc018807f02ca0004005804d0122019c05f81eb069e0d5404c809b00d209a417a87e10e06050c310861d0326163c0ec8111040a04fc300860d037e029c27a81af0e560f9410c8074811b002c039c09115e9019e033835500e60d3a033c06904d2050c30c813d0c4a09f41b98353015e102c033825080ff002c01bc095006702445794031801602540488af300020984005809101ba00c422a8037158a2b3414781dd0be61a3c03f835506be00cc09b842f0286025c4cd40338122002c0268ad7099e06fc0d281c309e600cc56c407f8002024406e800b159a013414781dd0d322b5c1a7817306e604ec56c4037809a00040188091001601fc14781dd0bd219b4046834f010e0dcc13e8623196a09a405b8147006e03660d28126816f2ba4066899c811b000403f8091009a002c14781dd0be617a422a80dd04c20d541af808d15d2133c0da80f3024e26740a18097817a022a046c08d034a173203fc091009a002c06e8b1b15c2133c0da81470072049c58e85e30bce05cc650860d06aa04dc279806b837e00ce291818280630374000800b009a0244018843f012e0dcc1c380f700fe2c6c58c8ae1163a133c0da81c300d610641aa8b13026200cc58f407f81ee025c1c3837d07020dcc018843f0002002c026809100fe02f4043835506c60d3408381e90556050c00c833706660b3406c80010016013404880e1024e06a40da8b3b016e0dd2070c00b0122178c6698ca1026e06b40e185c3167a11e4593407f8002002c026809101c201fc07c81191356133c20c814b804a268a08cc0010522051424681dd034a058a07bc097070e00c421f8001001601340488ad505f61064047407f81ba002c04880e100fe2c644d089f7163a05140b581c30ee901fe000800b009a024403f89ab01ee2cfa03fc0910016000407c804d099e06d403f806d0da903e64d48b3d01ef070c246406d875e0ff4036898913460b7c0b583cb017626b2070c0dd0002002c026809115d22b9c4ce8ae1099e06d403640c585be0dba04bc34f06be0d4c1f38031087e0374000800b0122025c062899b07362b545668291099e00440ee8acf0232079456d40c5869e0d54000800b009a024406280d995d22b9c26780c6818b0d4c06e80010016013404880c5036206a40da8b3b1636013c4d5843d0522051424d40c5869e0d5406e800100160134048807f1636031458c407f80fe26a4065c9ab018b133c0354097817a05542058251020e020c1558018806303740008261001601340488b3515a62b9458b81b500620d4c1a783e706aa0d7c03f89a7017a0554045840b04a2050c0838083012d00c606e809100162c5c0268b35036a0004130837306fa0e1c59b81c3091a269c05e808b028605f2000c00b009a02540488001018a110c2288b3515a62cac0da8367069e05cc0438b37134e01cc5728145006101ce05f80a301420a6c03940c5801601060488aec8003024404a800b0002) (ReplayFast.packedGroup 6 0x392068c11d0e0a03420d9c04903461f6a0d8c367069e068c677419185a603441a4819c82ff167c13d816386aa189c1a886350ced04560a685e90cda05fc0b140a387821aba007c1470526058c00780a308ca0e740c8811482cf0f540b341af95f2133c57541ad828e0a3c17f827b032e04fa0d4cafd09b22baa0d2c47906ae0aba0c7c28b003b063c05f87f7082200720d1c3af06e605720d0c2d30ddd066e0d8849a83330004575414385aa1b02058c1430cb500e657c8aeb00722bd2056c0ad04b602c20c5c2a10315064e185818103fd05661ea8158831f1bac0c7865a83171bac32d818b031f068c0ef816083171fdc05f8389003906161b38086807306d401c417f89c21192081c47b020605fc11d417d839611b202dc18100b5029614780a482e3060416541498542023a090c2ff024104562c781b503660452096c1b506d22be2086c3ef174d00661d482a105da0c3c055801880ab1a841b3805504e9041e1df8360801b043400640ef974207bc57740e9820e04b424a40e782e60e1c0ed40d181de09ca066c2e905ce041a053c0911749028e0a48462808301045cf408d80662e9203bc037027901a604a8b9e80bf0ddc08940518002289c000805108962802028c00101ce111c514807701ce05c402f80010892111c22a8a1f014601444c6808d03da282c0a3806880a3112450f80a3029a112450f80470c323284223845503da01443788a0a81470d541ab80d1144501de0738449088e05c402f8001145601dc06e8a2280ef287c5148357014e263403b85eb01d214a203bca29143e0d5c053898d0d1e01dc0d8833f019901a605e80a3036201a4074c28b00c5033605e80a280c7196c14286eb00c60112065c5f919a60a540a680cd04c9029e0a6826480bf05c402f800102fa28a40c280e90196029c0008a23051e15ac30c86250c0a28ac0c681cb0286119429186b50a4106160008a2081d30004510805f019600040be828f1452288c1ab80e8819700040be8a29019606140008a2a830b039c21f805f04c200040b8852514420a3c0ee866d08ca050c0a6806d131904d60a6829303161962065c165014f05c40008a0b0002017c0be81471452288414780a70bc61864093856b04d2288c275818b0195029e65081350c0a1894147827b0962118a02fc05f0002287a02fc0010892289a00ec0bd0dd600740d1805f02c2090c0f1822d013d028e051809f04de029a028c1f900a20ffa0c1c3551a9905f622380e78002289a030c01d002e01840d080e682e30004513843f144904661d28118800714c421685210462000a0b3c1b502c503c60c080f080b30fa402c83d68167072c05940c7851e031c2934163829a049a0aec47d198503e614780f8807f11fc01f408989aa0b42035c4db00d500660148019004a02220acc16b0cf9054e0b58a8482970ccc375413f8b8a049209ecba50277024c5754137846a089c2aa4123881e08aa08cc3e9080a041a088c30b0655019623a8064821f03540e5818d08e20ffa085c3cb0599040604a8a8081f309ec2cf8625068903de0b5864681e705140a389b881df18cc312867881d7135c2e140e1861e054a06cc19906160c2206bc0911365032e14781010cbd031e382827c817f02f405640b78002243a05ac479077102be1b986a0814f0fc41b840a588f2088a02dc30b00b500d60e18034813311f40cd409788161cc2047c275058e0a12046c38301ad022e1c48311050501e6180827a80eb0c1c23e82d5057d01ae26a84cf191d013e26c8477009d019e0d681a902f9013e0a3804d83fa170c6508cd301b204da01ec2d50c2500ee23e8682806311d40fe8625095d002e0b3825e80030244005809515e60004018844501190006005800101ba00c42228091007a019c01d804d009e01ac03a8b25099e066203ac03b0002002c0268091034e029420c406b83ba0804589404f8122002c00080dd0062111401e806700760ae402785eb03ba099c16f8074809f01ac048800b01ba10f40278aee80d7002c026809109b2133c0528b41070e0792027c0010122002c01d847715fa07941b98025054627ca01ec03d09aa141401880dd0076111400082610016024405e804f06e60e041be809702a204bc0ae815f0146027c20c834d00f202b4035810b0ea227e459182a3162501ae018803b088a00040058091048208a411b806a80f300c401d84450002002c04881cd021e0904118806b81fa156c017802500ea2c8c2428b28809f0d3c3fb815500d608bc0a8815f039900f6018803b088a00040058091007a2cdc1c381a706a61fdc0aa804f164500f6000803101ba1114130803d028601b604b80eb00d70d7c04b403d80020244005803b007a037458e80bd070e069c05880af06a62c4c027c1c908161d4201ec03b00020a3c0ee866d0d1900ee018844508960004130800b012a02445968b3301ba2c6414781dd0be619b401d8b3d070e05cc0b2835f15ce00f44d487f7012e010e0df8438807b0524217806b08c900ee0488095009a002c018844b088a2ccc59d84cf00022cb406e8b19051e077421e86990cda1494232845f0286022c0df81c3027e2b9a018c04d001600c403f800104c200ec2298043007a056406e8091011e0dcc036826906aa01e405a80ab027e050c0278b19135209f43af800e809f00c4026800b00fe)))) (q (q (ReplayFast.packedGroup 6 0x18a408a401380ca004c13941b3804228520c5c349069605720c3c47515ed03260648027011905860498afc82af055c5d1414188f62eba09bc4db09ae2eba047c47b15f90066070802905420a1c142840d011e00640f88141026e061a071c28f01c5035612c816116922d1c06a8b4d0316133c0d98b54831711f417f8109033a2d4c21f8b5083130a44071c1fd0c4a09f4382826281670e1c004818d016608cc0714155817a0e1c07f8155078a094204bc387001203fc04b80b283070dcc0c14017817a11b40ad81b9038e074400b40e38312038a0b0cb4702c20a5c0d88b4c830b11340c24161968e03560158091158d031e21e86290bd6031a005c0d50716072c00540f18046066201cc2d5007100fe1ea82da807700045d1803f08a200ec0c5803f800200ec01f8445173e05840118027141a2e9c53c82d501e1071623e813481e3112c0788ba882c300040b08aea826b0b5432e403f800200ec0b0819900c604d45cf82d5007e2d1c0e1c007175d018e0118a0c807705840cc803b0046018a01dc1610332009c0b08199037e00045cf8b8914f200540118001141a0b545d684d3007506fe06e81bd80022e92031c2a100c5062e2218133031506ee16c803e836f0b5401f401581aa06340e5801503f106565a9800717cd00ee183803a82c3024c048813581ba2e92078c4bd01e1042e0ca8161026a0c12035c10b00d5069e23e8430834b13542648baa834311d40624167899e059a0cbc02b039d064e3808cac8323135426c8ac2831f307c2658c1a82ff2eac2658bae82f713642678ac0811302240a7417589aa133c55f415788fe2eba0a7c14f09961324615414f984e1344614413f984a132c610412b85aa04aa09ec0f7141904d60f3824a803b14ec00e410b89b6042a095c47f0855001e08f8006803b136420f4007803a009c0918006816b024405a412381220662069c021141d001e09180d3000e0074095812d80422832095c035174604ac226836719de2eac2248173075e2ea45d682d9094104ae5cf81ad0341048e069811b81ba2e82069c0d31749044e0108a24820b008450b4007800e2e9a069c01d0193024c05ac0270331019e17f8082800f00740138006809b019c02640a7812a2ef2041c1fd199218941a3827e800f110c0208077000e066400e80a7012204ac05180e9010600b44d940a7806a034c0cc408381060aac375406b80d61052003c19901222e84003813c8133024c0cc408589a62eb2021c3730516010a00ec001003901160bd82a50dd6011432d405f89aa2f6a021c65b00861fda00eca79003a00d40538ba317520604183801e803b29e40d08085003a066404c80b5028e017c5d2811b025a2e8202fc18108fa051c2f78ba5175a0f3c37a84c900be2eaa05acc110dea0f3c1c38c1d00be306c064838517fd02660d080a7028e11f40c085ef020a02642f940a7974e021621f81a1003a06640538a79010a11f45d48ba50dea0dcc05a864c810b2ea40c88084814f068421f8035014e2e840ab8ba4816b0b4c0424099869618dc04c40a7975211045d581a5010b110c5cf405f85e2048c237405d80be134c101401d806a029c02e8085003a02d40ba802d01222a2c5498367069e05cc226837315322a5c2928134816b0074042805d014e02d4221818f005b0a4417f847d02fd007605380a3025603a4042805d006a04cc01680b50122264c549801d054e06b454540b5806a01740ba402d818602440168992810b017405380dd029d017604280a7006a017405a8113028a04b2089c03501a702445d140b58122034c4e189c7027e26fc1b38cef08920d3c1d780b51391034e0488113088626fc0d989cb0192273421f81a71391032623e80c905c501760488085014e00d4069814500ba03745fe40d38226034c048831700b9044e04889c281a7034c0a2811300bb0604183805d0f55044e048811281a702440c9405d8be6147c31b805d01a602620c9c157138104b63d581930be60dcc31b8353075e0262042c091006a029c09681a1010a2e9c09f8b9f06ce33bc224834f075e2ea405ac373016904fe0a38301051e065c09f8078834300d45d1416182c20c120cac24d032a03f2096cba1014e030c6528385017a04b41e38250825b0e140aa4085818600b6051812b005a03a415580850dd5044e0ab8bfc8217134c2668c2681bf18ac67287aa819306041808625194208f408980c919b1035e23c81a0814f024c053407580ea11f42ce4039841607d411240358052035c01c802b14c6037c015803902162b341e5835306e62b241c3803515b1042e08580df8072037c5a74039804a00ac06b812d01be2bcc1e5835306a22bb41c3836515f6110c01c412d8056035c06f81b703762bcc1e5835106aa27cc096828915ee0b7c69741bb8376035c06f8af307960d4c1a8837306aa0fbc21f8af4837700ac06f80d715e62bbc085c3cb194903360f2810b06fa0e0406641b781ae2baa06fc09501ae00ac57540d781ae024c06f809100fa2e920c7c0911515037e0488b9e81af06dc0c7809301ae02445d281e502620dcc1aa80de831f06ec04981b70266063c053416983ca04c40b48ba6831f0794098837306aa063c6a641bb812602445d283cb02620d7c35780e905561bac19b8333021506de04980a701ba02445d041a3852608e208ec69d0346) (q (ReplayFast.packedGroup 6 0x44018805d001229ec0918023032229fc05c812113d901760088196806300c40088a788063005c00180b3002a00240088017024629ec3598355005605b4011805d087e111c0188175013901760088009002e048c53d802b14fe2a1c05a8a8480632aac4f88ab709aa048200bc01114f20404008c031002a00240088001002e0184015806704ee097421f815708d2167c1aa834f06a20dcc1d7805c80cf10fc37a86b306e60d540868b9e80c3005c0008011000600c4030801504ee097421f8ba7051e167c1aa8447010d018601880170002004400a843f00c205045d3830b0212111c0534061887e05a2018c00100122e7a00bc001002a0024001803100ce01845d2843b04ee09741a5834901f20ee400b40678002005413b803104ba0044004800300d6019c603847d021210fc608406784ee0974038810900ce005e00b8c0880d7005413b825d00de2fc2030cbef03162fc2018c02b00ed00460008ba9000201840568009006200545cf8ba305a619341b9801080c300240008031002a000c01282b7173e01ac0128a0d06160b7c0ea8ba700c211040bf4061837211b40ad802500c101ae50680d90e0a0312018c06b174a01ac00a8031027610ec1a5834900bb0ee45d1403180d600240018015010600c45f88c130492301a018c083015a025c0188c0b060201740848c2302fa3062018c0ad04ee097408480670061025e056809717dd020e5d28083012602ac0158b008157009415b80d9068203145064083812600ac57f4031981202f4055803080df032c5f7406b802a0024001806b09b613540068bb517922f5c052806e80d700540048003001a025408a8bc900d62ed2037cbd502fa2f6a035c301021207f403d8625190e067c03c40098002002453c40379452132c5164009801200dc000801500d61134037817e80d700ac5d2818b174500260018185000600dc05e844d001201aa01bc449000200540418037015a039607a8ba2806f00dc5d140838056020a056c47d02dd020e001818500ed01c623e8ba2806f0c0423e8083174900b60488186801b00ac01b400380e20ae400a80010006264c13b825d08fa00b4006811115150036006802d00e200040018015132602b408e841d0346110c54940ad88fa1bd41e7837301ca19e454b86290f66084454c402d8002000c5488071000211f400a82b904ee09740164065974a0d5c5d54003802a01c4180800301ee00044d980ad00ca11f4088c2910566058c2cf4065860209dc223843f17ee012c5f9820700ca077a016c18b0105000e07b801500020034038847d022204f40ec802d137e0294169819d138e0db41b986f506a6000c0e7413d822211f409e81d9005b00b45cf413d937e272c4e482d3033a0db426583730dea273a088c47d060204f40bc8111182505e6180802d02222fc20b7c4751815053e60684cb181d05362668baa82870dcc1d7847d077103de00a80f700e104f64e281118316032a081cbaf08ee2ea207bc1b1015902be0578110815b00040568ba4819711f404140ad802a01c40c5847d012f0c040414071801a00040158ba28097085c02581fa805b0c041488614801b048c575812314f2048c00a800d00e22e8c4d9844d173e024c0168ba480e3003400a8123174626cc5d5830100e22e7c0498ba502ca2eb40d282b303a6188c5d480cb00ff10fc5d34071802a048c0068ba30602024c5d28165175a06942248ba908f205ba006c015024626cc006844d173e0a440498ba5012e1f6c03f8373175e107c088400d824626cc00a800d173e024c5d28097175a0694038407f8262060c0f2407185220c2c03f859f0c4a0d540fe8131028100360918bab136600540498ba5012e00945d68443141a2e9c0388293029a003437940a7812e053a03fc30b05650066180835c802b00545a5801500322d1a031c0250075006606e8297002b00545d08015003229f2004c009039602b200cc01500c6006403f809103322eec5e384d908b2008c50880a7089a050c5d840a784222f145e181b509b20c1c081407f802a029a031c0150122072201cc3ab0569005600a8a79002a037400c803900fe2e8c5d28137012606642218063173d01fe00a81d0807303740de801500fe0744078803b141a2e9c4d98ba300722e7c0dd81da80ff005400c8bae802b037403f400b802a002a078c09301e102ae145817880c307940558060803300045d0800101ba00645a38b9f174a29e40e88ba3007626cc0eb8447175211e416980930332008c09e8a0d06860f4407b41d797462e7c06e8ba50126066406e8ba517561334031413d995a186c01185b70279018e23e813500c5006600081d1174603745d280930332008c2218a0d003226cc5a38ba7029a075c0ed41d181ba04ee5d2810f805604ea02fc4db00bd03b626d80ec8033006401d400b821e002a0e4c02b15dd02d626a8418807b03240b280c901ba02d45d080b503a2008450681c903ba2eb40d2844d173e0b5421d82ff035600f45d3819f8516067a0e8c0b5136603240e481d1005a2e7a0efc20704f507760e480b50042283423e82ff02422e7c34182d903b711245d441d9939200b45fa41d1819206c40e441cf829e073c26889cd005a04745fc41cf823a273c0168bfa839300a405a8ba2803b007426a8bea838f037406a8b4a822b11f423a8c7080cb) (ReplayFast.packedGroup 6 0x33417c813106aa0024001844901ba0054020826d0135004603b80098002021a001c009022e004401484450005004608b804704890026004823f01ba0042023c03500c500261228011022e00d400a8029026207941aa8373001219643118cb5008e0164031c475172501660018451057900d60068034802b00540068057005b069c016802b011d00b60488140802b005402c82b7005600b202cc117002b0054225803c802b26c423a8b93002a11245c54015886a01645c8847d171e00ac23a8b930796009406e8b8d014600541a8802906aa29d4185859f051603340a580e880b311f45c7802b00b1017601f8b4480b7003400b405981262b72009c16b002500160a2829103360012027ca1505aa2f2201bc47f0776331a019c28f006500c61ca8bfb09962fda006c00f001a025a00cc00f14f5003602c800d01ba0064000844f08961114031813f031e00c4147804f006e008402d805c809f0a3c044843b05460dcc1a983af198e013c014802b02a9018e000800d023611142258001001a00640818063004200940728a8f152a022c5494063800200642258103088a00340548ba300b20034007813300c5005606084270029018e01584450052037405e806d02aa04bc0af809f01fa09040e687f7017e0e0411640598896113c00680dd0032003c0008103173e2e8401c8189136501460128ba28063300c2658c04801b00640308051174a00340184051806200ee04a810e80670a444dc4031889e0064225824f088a00cc007803117922ed45eb8bd50cc210f431a85eb00b2172401d89b6806301e42258445048e0064127843d0bd600c45f483b500a100c61ab8031076a2f9c5f182d30b92149c4de8063178d00c6018809300462bda028c095175200c45d54033803200cc0288157175e2e8c0328ba5141a0ed41ed403380a2025450a8bc900ea00cc5404051801e019c5cf4019801e01cc2278051003203740528ba1099e2f0a052c44f014a07941b9813106aa1114053800107de306a053c4c9099e07941b9813106aa0fbc1e580ff183902965dc84cf173d014600c80510107000408d4051813a112c000807900a2020c0178ba9014a02aa041c001088a01cc2278c1b0992307404e80790896306416980830031014604e8079014e01440d540a7800202862228ba6813b00045d140198002113c00c8072810b0d5435981ae810710ec073405f80be020a009c2d90025020e0428ba480e7020c06e809d00e6112c222823f03ca0dcc098835500f20004086409780022e7a039c083013a00ac06e809b088a020c04e81e506e600ac04b82f700e5025e04e802b012d026e04d8ba0813b0274225808301ba003c0008bed17fa1064600409d814211142258083014e000405680f5015200bc04e80c705a6008454a40a980a2031c20c8c18814f0284222844b0106000405680e318110286041804b001e00045f7409d82262a4a04bc00f008101c621b807081170b4c063407380e62e9a02ccbd717aa2f245de830303660162041c1bd00f20004041809315d6021e01580708107024c57580230056283409a8ba280f30004037c00f173d014616982d500a1010e0fe8ca1087a18a434b804300f101ae06f827880cf003c06d4059976a2a0406b8bd680af001c00b4055889e009a007c00f000e01aa013c0ed003305345d240118502025415b400f88a2004401084490032003c00880290886009c350836701ba0e041be8cef00b20f5c24e8274807305fc26c84cf17d100462248017001e110c0088019007210a4210805500460f5c6774039803200440078443002e0d9c01c80a100aa008c07d834f19de0e041eb4055801e0d9c127844d02e602240434019830a003a008c00f089a110c00b836701ba041c01580cf003212d4044806705ca09d4350805505160ce41b9802502ee0cf4054806f01de0dac00887210d961e2c02b821e80df09f431281fd0206024417040678056041c1b383dd00730d9c06e80390d42019c13a4019888604cc012801880cf0464677404f8272053a007c449001e047c035400f801e095200cc44d00dd003e2218061002e0064041804f0116019c05b800f089a04cc037c029005602f4085400f847633942e185f919a616b4079806f0bde0a7c16d821d141a262c38581c1001d022e0128018809f2f1c5de8bbf08ee03ac0a38cd305b60094508401984aa110c1278061087a18dc2e18cd30106005c0278bdd177a2f545e4814705b628540108a8100460064579404f888601840418017049e170c669808b028e0b6c04e804f1746284c0488096809f170c669814705b60ed40538cdf009e02ae0968a78814f013c5d0409d943a008c0b0409780462bc2045cbbf17962f8c1da8cd519be04145414083802e110c041806101c200a4012808b01e6025a045c2a10292022c1044097848a170c2f78cd3012e0b6c092815302e22f9a04bc18113d9020e2218017049e00ec0308083010f03cc2e1806f19a6113404382db053a049a043c98b141a059c50d408381e206fa037c9b917be056450b4033804e00ca033c067020501ae228801680cf02540f04061826e108a00ec01d083d01760bd841c807b00f4001403f8192000a018c3570805005e0e38258802b0d7c19e4011978e28445e0845d007d002623a8bde8007005406a801114f2005c00180b3002a))) (q (ReplayFast.packedGroup 5 0x224003801b00a62e940308091009a2bcc0a3814517aa26dc022802b00fe000c5e4401b80020064011808c8033000408f803f0112001c01d800f01e202545cf8baf141a06dc5d140138002013a004c001001e2e42000c001002601bc004401384c20004009805104c2020c000801300d62ea403b808a8013022401e84450011004e041800100d62ea45cf801b1419002606e807f001203542288025012d00260168025023e00f40048079008500260098009171629d400c8b9700fa01cc5c74019899602ba004c1470012132c0b88018801300245448075003a0c2c00f401389ba01ac0098bb71716051c00380310082334c16d80d2802701ac010802f001e2e4c009807a805f003c5044025804a00b60008ba6804b0094016800114190096012802f05860272017c06b005d00b6000801b00d62ea200dc04909ba006c02583af007200d4016805700b60f340cc405b80b62e3a01cc2df0966100c0428038805b00f402582df003600d403184450059012e025801b0331012e1a882df06aa09ac02580490bd6019c036806580022eb2025c04905be0d5413585eb00ce03fc0158bd0809300dc1b48048806b012c01a83cd09b22e8a025caf1079606a2024c2df0092099c30c862501010126147801b06a20d3c1b98049075e11040ae802c80930d3c1b98351075e2be41e6815d179d00de0008baa806b0f3c043402d97960f3457a401b805a00045c4800100d62ea401a801b000205a416f803500022e9c0d58ba2806b111401e401b8002006c5d7402d8002006c006804b005a2d5c01a8b4c805b006c0e1401d801a01ac0ca401b818601ac19f853b003a0ae409582d5077618c433880b700ca00dc00d835507260a341a8834f06e610142de83d705fa0f641ad8d010bea16442c6802d12450076035801d005f00045d4401d80020b7c29d80c3005e2e8c00e803d168e2e240b582c5017626cc5d58369009202f41df833c803b0b7c0068b8902ca007403180a080d701ac041407f80022e82035c00100d6112c5a3406b800201ac03f408b804229e2035c08b000211245cf8147035a01ac5d1802914f1022e08f803d011300045c44087879a2f4a03dc029171d015e0208cd302d60b7c0d0812909da015a03bc30105a6035c03d836d0c620dcc65a819280970b5417f80d1009501d6004835880e70d9c1a7814306a1010e5c5844d1729000e001804280e3000c131404d80060132036c00301cd019e00187b280cb000c65c406380060bca02cc00305ed015e00186aa808f000c11d40418006170a016c00309250056001843c8023000c6914009801a015a001c47d001201c401680030022) (q (ReplayFast.packedGroup 3 0x24001800b00fe001c0028027006e00342228032801b0d5c03840038006005c0008055001a02240a88445001601fc0038005031a01941bb809500b22e9a005c00b0056003a005c0110016001c00280951746071450640118046003e04c800680170024006800709b62e24000800504c2002c02f40098006005a003c00103790016000800500062d3c2288bb4800b01a4000800308a2003c02e40038032000408f803f0012000c0df807e8007000408f803f0112001c030804719ba00545da8003000a26da001c00100062a040148001023e00fc0448ba5000e01845da801b0026004414580b10099000e000811f007e) (ReplayFast.packedGroup 0 0x4844f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22023 : (runProg 6 (evenMask 217) (s22023,get4 s22023 0) p22023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s22023 := ⟨⟨⟨⟨⟨⟨Z141,Z5707,Z141,Z141⟩,⟨(R u32 Z1531 32),(R Z6948 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2410 48),(R Z7700 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3561⟩,⟨⟨Z380,Z5870,Z380,Z380⟩,⟨Z1796,(R (R Z7111 u21 21) u85 85),Z1796,Z1796⟩,⟨Z2734,Z7815,Z2734,Z2734⟩,Z3828⟩,⟨⟨Z739,Z6396,Z739,Z739⟩,⟨Z1990,(R Z7439 u89 89),Z1990,Z1990⟩,(R u114 Z2992 114),Z5101⟩,⟨⟨(R u55 Z1167 55),Z6708,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u75 Z2228 75),Z7549,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3234,Z5430⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5760,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1580 32),(R Z6983 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2474 112),(R Z7724 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3641⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6006,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1848,Z7134,Z1848,Z1848⟩,(R u114 Z2777 114),Z3861⟩,⟨⟨Z894,(R (R Z6472 u21 21) u85 85),Z894,Z894⟩,⟨(R u48 Z2039 48),Z7461,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3049 u115 115) u121 121),Z5211⟩,⟨⟨(R u96 Z1235 96),Z6784,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3331,Z5486⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5801,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1643 96),Z7004,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u114 (R u113 Z2550 113) 114),Z7746,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3708⟩,⟨⟨(R u74 Z606 74),Z6080,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7171,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u55 Z2844 55),Z3881⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6548,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u9 Z2087 9),Z7487,(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3108,Z5284⟩,⟨⟨Z1362,(R Z6830 u89 89),Z1362,Z1362⟩,⟨Z2327,(R (R Z7655 u21 21) u85 85),Z2327,Z2327⟩,Z3394,Z5547⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5834,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1712,Z7034,Z1712,Z1712⟩,⟨(R (R Z2650 u50 50) u51 51),Z7779,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3769⟩,⟨⟨(R u69 Z659 69),Z6168,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨Z1948,Z7414,Z1948,Z1948⟩,Z2950,Z4902⟩,⟨⟨Z1037,Z6628,Z1037,Z1037⟩,⟨Z2167,Z7530,Z2167,Z2167⟩,Z3164,Z5381⟩,⟨⟨(R u96 Z1446 96),Z6860,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2362 48),(R (R Z7675 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3488,Z5614⟩⟩⟩,⟨⟨⟨⟨Z161,Z5728,Z161,Z161⟩,⟨(R u32 Z1535 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2430 112),(R Z7706 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3613⟩,⟨⟨Z401,Z5922,Z401,Z401⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7117 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2744,Z7820,Z2744,Z2744⟩,Z3842⟩,⟨⟨(R Z749 u11 11),(R (R Z6404 u21 21) u85 85),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u55 Z1994 55),Z7447,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3005,Z5146⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6716,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u75 Z2233 75),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3264,Z5455⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5767,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z1601 96),(R Z6989 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2478 112),(R Z7731 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩,⟨⟨(R u75 Z545 75),Z6022,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1860,Z7142,Z1860,Z1860⟩,(R u55 Z2790 55),Z3866⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6488 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),Z7467,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3067,Z5230⟩,⟨⟨(R u9 Z1264 9),Z6788,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2280 112),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3339,Z5504⟩⟩,⟨⟨⟨Z287,Z5811,Z287,Z287⟩,⟨(R u96 Z1647 96),Z7013,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u114 (R u113 Z2554 113) 114),Z7757,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3733⟩,⟨⟨Z622,Z6100,Z622,Z622⟩,⟨(R u69 Z1906 69),(R Z7400 u89 89),(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R u49 Z2895 49),Z4779⟩,⟨⟨Z999,Z6568,Z999,Z999⟩,⟨(R u9 Z2099 9),(R (R Z7502 u21 21) u85 85),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3115,Z5303⟩,⟨⟨(R u75 Z1405 75),(R Z6834 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2334,(R (R Z7660 u21 21) u85 85),Z2334,Z2334⟩,Z3433,Z5557⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5848,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7085,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u114 Z2670 114),Z7794,(R u114 Z2670 114),(R u114 Z2670 114)⟩,Z3793⟩,⟨⟨Z679,Z6316,Z679,Z679⟩,⟨Z1958,Z7420,Z1958,Z1958⟩,Z2959,Z4957⟩,⟨⟨Z1113,Z6643,Z1113,Z1113⟩,⟨(R u74 Z2172 74),Z7534,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3182,Z5393⟩,⟨⟨(R u96 Z1457 96),Z6867,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2376 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3495,Z5647⟩⟩⟩,⟨⟨⟨⟨Z185,Z5743,Z185,Z185⟩,⟨(R u96 Z1559 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R Z7712 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5956,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1822,(R Z7121 u89 89),Z1822,Z1822⟩,⟨Z2754,Z7836,Z2754,Z2754⟩,Z3849⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2014,Z7452,Z2014,Z2014⟩,(R Z3021 u51 51),Z5183⟩,⟨⟨(R u32 Z1210 32),Z6724,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2249 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5473⟩⟩,⟨⟨⟨Z261,Z5785,Z261,Z261⟩,⟨(R u96 Z1605 96),Z6993,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2482 112),Z7736,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3661⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6046,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1867,Z7152,Z1867,Z1867⟩,(R u55 Z2797 55),Z3873⟩,⟨⟨(R u114 Z927 114),(R Z6512 u89 89),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u112 Z2064 112),Z7472,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3080,Z5257⟩,⟨⟨Z1307,(R (R Z6806 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2303,(R (R Z7643 u21 21) u85 85),Z2303,Z2303⟩,Z3357,Z5513⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5815,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1651 96),Z7017,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u114 (R u113 Z2558 113) 114),Z7769,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3759⟩,⟨⟨(R u9 Z630 9),Z6130,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1927,Z7404,Z1927,Z1927⟩,(R u49 Z2904 49),Z4848⟩,⟨⟨Z1018,Z6580,Z1018,Z1018⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7506 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3130,Z5309⟩,⟨⟨(R u32 Z1420 32),Z6845,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2342,(R (R Z7665 u21 21) u85 85),Z2342,Z2342⟩,Z3451,Z5581⟩⟩,⟨⟨⟨Z354,Z5858,Z354,Z354⟩,⟨(R u114 Z1752 114),Z7093,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2674,Z7798,Z2674,Z2674⟩,Z3810⟩,⟨⟨(R Z697 u10 10),Z6340,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1973,(R (R Z7426 u21 21) u85 85),Z1973,Z1973⟩,(R Z2968 u50 50),Z5053⟩,⟨⟨Z1140,Z6656,Z1140,Z1140⟩,⟨Z2183,Z7539,Z2183,Z2183⟩,Z3207,Z5412⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z6895,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2387 112),(R Z7690 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3501,Z5652⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5749,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1575 32),(R (R Z6977 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R Z7718 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3633⟩,⟨⟨(R u74 Z498 74),Z5992,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1843,(R Z7126 u89 89),Z1843,Z1843⟩,(R Z2759 u50 50),Z3856⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6460 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2027 u119 119),Z7456,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3032,Z5189⟩,⟨⟨(R u32 Z1218 32),Z6747,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2259 48),Z7594,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5478⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5792,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1628 32),Z7000,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2487 112),Z7741,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3670⟩,⟨⟨(R Z590 u11 11),Z6062,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1871,Z7164,Z1871,Z1871⟩,(R u55 (R Z2813 u51 51) 55),Z3877⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6534,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2074 112),Z7478,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3104,Z5269⟩,⟨⟨(R Z1333 u10 10),(R (R Z6823 u21 21) u85 85),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2314,(R (R Z7649 u21 21) u85 85),Z2314,Z2314⟩,Z3378,Z5537⟩⟩,⟨⟨⟨Z310,Z5830,Z310,Z310⟩,⟨(R u96 Z1655 96),Z7025,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,Z7774,Z2646,Z2646⟩,Z3763⟩,⟨⟨(R u69 Z646 69),Z6152,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨Z1934,Z7409,Z1934,Z1934⟩,(R u49 Z2911 49),Z4874⟩,⟨⟨Z1024,Z6608,Z1024,Z1024⟩,⟨Z2150,Z7522,Z2150,Z2150⟩,(R (R Z3156 u117 117) u121 121),Z5337⟩,⟨⟨(R u32 Z1431 32),Z6851,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2348,(R (R Z7670 u21 21) u85 85),Z2348,Z2348⟩,Z3456,Z5585⟩⟩,⟨⟨⟨Z360,Z5865,Z360,Z360⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2687 49),Z7807,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3821⟩,⟨⟨(R u74 Z714 74),Z6372,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1977,(R (R Z7431 u21 21) u85 85),Z1977,Z1977⟩,Z2985,Z5062⟩,⟨⟨(R Z1145 u85 85),Z6680,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2211 u11 11),Z7544,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u55 Z3222 55),Z5416⟩,⟨⟨(R (R Z1518 u85 85) u89 89),Z6938,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R Z7695 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3512,Z5686⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5712,Z158,Z158⟩,⟨(R u32 Z1532 32),Z6949,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2411 48),(R Z7702 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564⟩,⟨⟨Z386,Z5871,Z386,Z386⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7112 u21 21) u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2736,Z7816,Z2736,Z2736⟩,Z3829⟩,⟨⟨Z740,Z6398,Z740,Z740⟩,⟨(R u55 Z1991 55),Z7444,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R Z2995 u121 121),Z5117⟩,⟨⟨(R Z1195 u85 85),Z6710,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2229,Z7556,Z2229,Z2229⟩,Z3260,Z5434⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5764,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1582 32),(R Z6985 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R Z7725 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3642⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6008,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1852,Z7135,Z1852,Z1852⟩,Z2780,Z3862⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6475 u21 21) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u48 Z2041 48),Z7462,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3052,Z5213⟩,⟨⟨(R u96 Z1244 96),Z6785,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3333,Z5487⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5803,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u96 Z1644 96),Z7006,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7747,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3710⟩,⟨⟨Z618,Z6084,Z618,Z618⟩,⟨(R (R Z1897 u5 5) u33 33),Z7172,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2866,Z3886⟩,⟨⟨Z989,Z6552,Z989,Z989⟩,⟨(R u9 Z2090 9),Z7488,(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3109,Z5287⟩,⟨⟨Z1375,(R Z6831 u89 89),Z1375,Z1375⟩,⟨Z2328,(R (R Z7657 u21 21) u85 85),Z2328,Z2328⟩,Z3395,Z5549⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5835,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨Z1723,Z7068,Z1723,Z1723⟩,⟨(R (R Z2651 u50 50) u51 51),Z7782,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R u69 Z664 69),(R (R Z6302 u21 21) u85 85),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1950,Z7416,Z1950,Z1950⟩,Z2952,Z4903⟩,⟨⟨Z1040,Z6632,Z1040,Z1040⟩,⟨(R u74 Z2169 74),Z7531,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3175,Z5386⟩,⟨⟨(R u96 Z1450 96),Z6862,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2363 48),(R (R Z7677 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3489,Z5621⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5730,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1548 96),(R Z6960 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7707 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3615⟩,⟨⟨Z403,Z5930,Z403,Z403⟩,⟨Z1818,(R Z7118 u89 89),Z1818,Z1818⟩,⟨Z2748,Z7824,Z2748,Z2748⟩,Z3843⟩,⟨⟨Z774,Z6428,Z774,Z774⟩,⟨(R u55 Z1996 55),Z7448,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3009,Z5147⟩,⟨⟨(R Z1199 u119 119),(R (R Z6719 u21 21) u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u75 Z2235 75),(R (R Z7568 u21 21) u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3274 32) 48),Z5456⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5773,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1602 96),(R Z6990 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2479 112),(R Z7732 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩,⟨⟨(R u75 Z548 75),Z6024,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1863,Z7146,Z1863,Z1863⟩,(R u55 Z2791 55),Z3868⟩,⟨⟨Z920,(R (R Z6492 u21 21) u85 85),Z920,Z920⟩,⟨(R u48 Z2048 48),Z7468,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z5237⟩,⟨⟨(R u9 Z1266 9),Z6790,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2286 112),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3341,Z5505⟩⟩,⟨⟨⟨Z288,Z5812,Z288,Z288⟩,⟨(R u96 Z1648 96),Z7014,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7766,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3741⟩,⟨⟨(R u9 Z624 9),Z6112,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u69 Z1912 69),Z7401,(R u69 Z1912 69),(R u69 Z1912 69)⟩,(R u49 Z2898 49),Z4802⟩,⟨⟨Z1002,Z6573,Z1002,Z1002⟩,⟨(R u9 Z2102 9),(R (R Z7503 u21 21) u85 85),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3117,Z5304⟩,⟨⟨(R u75 Z1406 75),(R Z6836 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2338,(R (R Z7661 u21 21) u85 85),Z2338,Z2338⟩,Z3434,Z5563⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5849,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7088,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2671,Z7795,Z2671,Z2671⟩,Z3794⟩,⟨⟨Z680,Z6320,Z680,Z680⟩,⟨Z1963,(R (R (R Z7423 u21 21) u85 85) u89 89),Z1963,Z1963⟩,Z2962,Z5001⟩,⟨⟨Z1114,Z6644,Z1114,Z1114⟩,⟨(R u74 Z2177 74),Z7536,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3184,Z5394⟩,⟨⟨(R u96 Z1458 96),Z6882,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2377 112),(R (R Z7687 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3496,Z5648⟩⟩⟩,⟨⟨⟨⟨Z186,Z5744,Z186,Z186⟩,⟨(R u96 Z1561 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2456 48),(R Z7713 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3619⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5960,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1828,(R Z7122 u89 89),Z1828,Z1828⟩,⟨(R Z2755 u50 50),Z7842,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3852⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2016,Z7453,Z2016,Z2016⟩,(R Z3023 u51 51),Z5184⟩,⟨⟨(R u32 Z1212 32),(R Z6737 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2253 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5474⟩⟩,⟨⟨⟨Z262,Z5786,Z262,Z262⟩,⟨(R u96 Z1606 96),Z6994,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2483 112),Z7738,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6048,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1868,Z7153,Z1868,Z1868⟩,(R u55 Z2802 55),Z3874⟩,⟨⟨Z936,(R Z6516 u89 89),Z936,Z936⟩,⟨(R u112 Z2065 112),Z7474,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3099,Z5263⟩,⟨⟨Z1312,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1312,Z1312⟩,⟨Z2311,(R (R Z7644 u21 21) u85 85),Z2311,Z2311⟩,Z3359,Z5514⟩⟩,⟨⟨⟨Z300,Z5816,Z300,Z300⟩,⟨(R u96 Z1652 96),Z7019,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u114 Z2574 114),Z7770,(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3760⟩,⟨⟨(R u9 Z631 9),Z6132,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1930,Z7405,Z1930,Z1930⟩,(R u49 Z2907 49),Z4854⟩,⟨⟨Z1019,Z6584,Z1019,Z1019⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7507 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z3152 u117 117) u121 121),Z5311⟩,⟨⟨(R u32 Z1425 32),Z6846,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2343,(R (R Z7666 u21 21) u85 85),Z2343,Z2343⟩,Z3452,Z5582⟩⟩,⟨⟨⟨Z356,Z5859,Z356,Z356⟩,⟨(R u114 Z1755 114),Z7094,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2679 u115 115),Z7800,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3813⟩,⟨⟨(R u74 Z702 74),(R (R Z6356 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1974,(R (R Z7427 u21 21) u85 85),Z1974,Z1974⟩,(R Z2970 u50 50),Z5055⟩,⟨⟨(R Z1142 u85 85),Z6664,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2189,Z7540,Z2189,Z2189⟩,Z3208,Z5413⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z6934 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R Z7691 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3505,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5752,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1576 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2465 48),(R Z7720 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635⟩,⟨⟨(R u74 Z501 74),Z5994,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1844,(R Z7127 u89 89),Z1844,Z1844⟩,Z2774,Z3858⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6464 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z2028 u119 119),Z7458,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3035,Z5191⟩,⟨⟨(R u32 Z1219 32),Z6779,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2260 48),Z7610,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3318,Z5479⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5793,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1629 32),Z7001,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2499 49),Z7742,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3672⟩,⟨⟨(R Z591 u10 10),Z6064,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1874,Z7165,Z1874,Z1874⟩,Z2840,Z3878⟩,⟨⟨Z967,Z6540,Z967,Z967⟩,⟨(R u112 Z2076 112),Z7480,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3105,Z5272⟩,⟨⟨(R u74 Z1353 74),(R (R Z6824 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2315,(R (R Z7652 u21 21) u85 85),Z2315,Z2315⟩,Z3380,Z5538⟩⟩,⟨⟨⟨Z320,Z5831,Z320,Z320⟩,⟨(R u96 Z1656 96),Z7028,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,Z7775,Z2647,Z2647⟩,Z3764⟩,⟨⟨(R u69 Z652 69),Z6160,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1936,Z7410,Z1936,Z1936⟩,(R u49 Z2913 49),Z4875⟩,⟨⟨Z1025,Z6612,Z1025,Z1025⟩,⟨(R Z2159 u10 10),Z7523,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3157 u117 117) u121 121),Z5362⟩,⟨⟨(R u32 Z1432 32),Z6856,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2359 48),(R (R Z7671 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3460,Z5586⟩⟩,⟨⟨⟨Z377,Z5867,Z377,Z377⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7108 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7809,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3823⟩,⟨⟨(R u74 Z715 74),Z6380,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u55 Z1980 55),(R (R Z7432 u21 21) u85 85),(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R u114 Z2986 114),Z5068⟩,⟨⟨(R Z1146 u85 85),Z6684,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2217,Z7545,Z2217,Z2217⟩,(R u55 Z3225 55),Z5417⟩,⟨⟨(R u32 Z1522 32),Z6943,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),(R Z7696 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3528,Z5692⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5720,Z159,Z159⟩,⟨(R u32 Z1533 32),Z6950,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2428 112),(R Z7704 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩,⟨⟨Z392,Z5872,Z392,Z392⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7113 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2742,Z7817,Z2742,Z2742⟩,Z3830⟩,⟨⟨(R Z746 u11 11),Z6400,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1992,Z7445,Z1992,Z1992⟩,Z2999,Z5137⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6712,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u75 Z2230 75),Z7560,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3261 u119 119),Z5445⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5765,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1599 96),(R Z6986 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),(R Z7726 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3644⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6012,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1854,Z7136,Z1854,Z1854⟩,(R Z2784 u117 117),Z3863⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6476 u21 21) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2044 48),Z7465,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3054,Z5217⟩,⟨⟨(R u9 Z1257 9),Z6786,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2275 112),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3335,Z5490⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5805,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1645 96),Z7009,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7751,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3713⟩,⟨⟨(R u9 Z619 9),Z6092,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1899,Z7398,Z1899,Z1899⟩,(R Z2890 u119 119),Z4767⟩,⟨⟨Z992,Z6560,Z992,Z992⟩,⟨(R u9 Z2093 9),(R (R Z7489 u21 21) u85 85),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3111,Z5293⟩,⟨⟨(R u75 Z1394 75),(R Z6832 u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2332,(R (R Z7658 u21 21) u85 85),Z2332,Z2332⟩,Z3397,Z5550⟩⟩,⟨⟨⟨Z336,Z5836,Z336,Z336⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7070 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7788,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R Z667 u73 73),(R (R Z6304 u21 21) u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1951,Z7417,Z1951,Z1951⟩,Z2953,Z4916⟩,⟨⟨Z1041,Z6636,Z1041,Z1041⟩,⟨Z2170,Z7532,Z2170,Z2170⟩,Z3176,Z5388⟩,⟨⟨(R u96 Z1452 96),Z6863,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R (R Z7679 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3491,Z5624⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5731,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1556 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R Z7709 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3616⟩,⟨⟨Z404,Z5934,Z404,Z404⟩,⟨Z1819,(R Z7119 u89 89),Z1819,Z1819⟩,⟨Z2749,Z7826,Z2749,Z2749⟩,Z3847⟩,⟨⟨Z777,Z6440,Z777,Z777⟩,⟨(R u55 Z1997 55),Z7450,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z3018,Z5160⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z6720 u89 89),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2247 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5459⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5779,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u96 Z1603 96),(R Z6991 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2480 112),Z7733,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3656⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6026,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1865,Z7150,Z1865,Z1865⟩,(R u55 Z2795 55),Z3869⟩,⟨⟨(R u114 Z922 114),(R Z6496 u89 89),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u48 Z2050 48),Z7469,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z5242⟩,⟨⟨(R u9 Z1270 9),Z6792,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2287 112),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3351,Z5507⟩⟩,⟨⟨⟨Z289,Z5813,Z289,Z289⟩,⟨(R u96 Z1649 96),Z7015,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u114 (R u113 Z2556 113) 114),Z7767,(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3756⟩,⟨⟨(R u9 Z625 9),Z6116,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7402,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u49 Z2901 49),Z4812⟩,⟨⟨Z1005,Z6575,Z1005,Z1005⟩,⟨Z2110,(R (R Z7504 u21 21) u85 85),Z2110,Z2110⟩,Z3121,Z5305⟩,⟨⟨(R Z1408 u89 89),(R Z6837 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2339,(R (R Z7662 u21 21) u85 85),Z2339,Z2339⟩,Z3436,Z5564⟩⟩,⟨⟨⟨Z346,Z5851,Z346,Z346⟩,⟨Z1749,Z7089,Z1749,Z1749⟩,⟨Z2672,Z7796,Z2672,Z2672⟩,Z3799⟩,⟨⟨(R Z694 u10 10),Z6324,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1971,(R (R Z7424 u21 21) u85 85),Z1971,Z1971⟩,Z2965,Z5007⟩,⟨⟨(R Z1119 u21 21),Z6648,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u74 Z2180 74),Z7537,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3189,Z5399⟩,⟨⟨Z1482,(R (R Z6889 u21 21) u85 85),Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R Z7688 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3498,Z5649⟩⟩⟩,⟨⟨⟨⟨Z187,Z5745,Z187,Z187⟩,⟨(R u32 Z1573 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),(R Z7715 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3620⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5972,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1834,(R Z7123 u89 89),Z1834,Z1834⟩,⟨(R Z2756 u50 50),Z7848,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3854⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6456 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z2024 u119 119),Z7454,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z3025 u51 51),Z5185⟩,⟨⟨(R u32 Z1215 32),Z6742,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2254 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5476⟩⟩,⟨⟨⟨Z263,Z5787,Z263,Z263⟩,⟨(R u96 Z1607 96),Z6995,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),Z7739,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩,⟨⟨Z565,(R (R Z6054 u21 21) u85 85),Z565,Z565⟩,⟨Z1869,Z7155,Z1869,Z1869⟩,(R u55 Z2807 55),Z3875⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6524 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2070 112),Z7476,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3101,Z5266⟩,⟨⟨Z1316,(R (R Z6821 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2312,(R (R Z7645 u21 21) u85 85),Z2312,Z2312⟩,Z3372,Z5518⟩⟩,⟨⟨⟨Z308,Z5819,Z308,Z308⟩,⟨(R u96 Z1653 96),Z7022,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,Z7771,Z2628,Z2628⟩,Z3761⟩,⟨⟨Z634,Z6146,Z634,Z634⟩,⟨Z1931,Z7406,Z1931,Z1931⟩,(R u49 Z2908 49),Z4860⟩,⟨⟨Z1021,Z6592,Z1021,Z1021⟩,⟨Z2136,(R (R Z7509 u21 21) u85 85),Z2136,Z2136⟩,(R (R Z3153 u117 117) u121 121),Z5312⟩,⟨⟨(R u32 Z1426 32),Z6848,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2344,(R (R Z7667 u21 21) u85 85),Z2344,Z2344⟩,Z3454,Z5583⟩⟩,⟨⟨⟨Z357,Z5862,Z357,Z357⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7095 u21 21) u85 85),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7803,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3816⟩,⟨⟨(R u74 Z703 74),Z6362,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1975,(R (R Z7428 u21 21) u85 85),Z1975,Z1975⟩,(R Z2971 u50 50),Z5056⟩,⟨⟨(R Z1143 u85 85),Z6668,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2200,Z7541,Z2200,Z2200⟩,Z3210,Z5414⟩,⟨⟨(R Z1516 u85 85),Z6936,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2403 48),(R Z7692 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506,Z5671⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5757,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1577 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2471 48),(R Z7721 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3637⟩,⟨⟨(R u74 Z504 74),Z6000,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1845,Z7131,Z1845,Z1845⟩,Z2775,Z3859⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6466 u21 21) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2030,Z7459,Z2030,Z2030⟩,(R (R Z3046 u115 115) u121 121),Z5192⟩,⟨⟨(R u32 Z1221 32),Z6780,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2261 48),Z7611,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3326,Z5480⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5794,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1636 32),Z7002,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7743,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3675⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z6072,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1892 u33 33),Z7166,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u55 Z2841 55),Z3879⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6544,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2079,Z7481,Z2079,Z2079⟩,Z3106,Z5280⟩,⟨⟨(R Z1355 u89 89),(R (R Z6828 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2318,(R (R Z7653 u21 21) u85 85),Z2318,Z2318⟩,Z3388,Z5541⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5832,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1657 96),Z7029,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z7776,Z2648,Z2648⟩,Z3765⟩,⟨⟨(R u69 Z653 69),Z6162,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1941,(R (R Z7411 u21 21) u85 85),Z1941,Z1941⟩,Z2946,Z4900⟩,⟨⟨Z1027,Z6620,Z1027,Z1027⟩,⟨(R Z2162 u10 10),Z7524,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3158,Z5368⟩,⟨⟨(R u96 Z1440 96),Z6857,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2360 48),(R (R Z7672 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3462,Z5597⟩⟩,⟨⟨⟨Z378,Z5868,Z378,Z378⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7109 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7810,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3824⟩,⟨⟨Z721,Z6384,Z721,Z721⟩,⟨Z1988,(R (R Z7433 u21 21) u85 85),Z1988,Z1988⟩,Z2988,Z5072⟩,⟨⟨Z1147,Z6688,Z1147,Z1147⟩,⟨(R u75 Z2219 75),Z7546,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u55 Z3228 55),Z5423⟩,⟨⟨(R u32 Z1523 32),Z6945,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),(R Z7697 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3533,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5727,Z160,Z160⟩,⟨(R u32 Z1534 32),Z6952,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2429 112),(R Z7705 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3569⟩,⟨⟨Z398,Z5879,Z398,Z398⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7116 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2743,Z7818,Z2743,Z2743⟩,Z3831⟩,⟨⟨(R Z747 u11 11),(R (R Z6402 u21 21) u85 85),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u55 Z1993 55),Z7446,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3000,Z5143⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6713,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u75 Z2231 75),Z7564,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3262 u119 119),Z5453⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5766,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u96 Z1600 96),(R Z6987 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2477 112),(R Z7730 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3645⟩,⟨⟨(R u75 Z544 75),Z6020,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1857,Z7138,Z1857,Z1857⟩,(R u55 Z2789 55),Z3864⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6484 u21 21) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2045 48),Z7466,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3066,Z5225⟩,⟨⟨(R u9 Z1260 9),Z6787,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2279 112),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3337,Z5503⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5807,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1646 96),Z7010,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7754,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3716⟩,⟨⟨Z621,Z6096,Z621,Z621⟩,⟨(R u69 Z1901 69),(R (R Z7399 u21 21) u85 85),(R u69 Z1901 69),(R u69 Z1901 69)⟩,Z2892,Z4774⟩,⟨⟨Z993,Z6564,Z993,Z993⟩,⟨(R u9 Z2096 9),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3114,Z5298⟩,⟨⟨(R u75 Z1403 75),(R Z6833 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2333,(R (R Z7659 u21 21) u85 85),Z2333,Z2333⟩,Z3432,Z5555⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5837,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7072,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u114 Z2669 114),Z7790,(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3774⟩,⟨⟨Z671,Z6312,Z671,Z671⟩,⟨Z1953,Z7418,Z1953,Z1953⟩,Z2958,Z4932⟩,⟨⟨Z1095,Z6641,Z1095,Z1095⟩,⟨(R u74 Z2171 74),Z7533,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3181,Z5389⟩,⟨⟨(R u96 Z1456 96),Z6866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2375 112),(R (R Z7681 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3493,Z5628⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5733,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1557 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R Z7711 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3617⟩,⟨⟨Z405,Z5942,Z405,Z405⟩,⟨Z1821,(R Z7120 u89 89),Z1821,Z1821⟩,⟨Z2750,Z7830,Z2750,Z2750⟩,Z3848⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2004,Z7451,Z2004,Z2004⟩,(R Z3020 u51 51),Z5164⟩,⟨⟨(R u32 Z1203 32),Z6722,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2248 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5472⟩⟩,⟨⟨⟨Z247,Z5784,Z247,Z247⟩,⟨(R u96 Z1604 96),Z6992,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2481 112),Z7735,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3658⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6032,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1866,Z7151,Z1866,Z1866⟩,(R u55 Z2796 55),Z3870⟩,⟨⟨(R u114 Z924 114),(R Z6508 u89 89),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u112 Z2061 112),Z7471,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3078,Z5253⟩,⟨⟨(R Z1276 u17 17),Z6799,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2295,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2295,Z2295⟩,Z3352,Z5508⟩⟩,⟨⟨⟨Z293,Z5814,Z293,Z293⟩,⟨(R u96 Z1650 96),Z7016,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u114 (R u113 Z2557 113) 114),Z7768,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3758⟩,⟨⟨Z628,(R (R Z6124 u21 21) u85 85),Z628,Z628⟩,⟨Z1924,Z7403,Z1924,Z1924⟩,(R u49 Z2902 49),Z4816⟩,⟨⟨Z1015,Z6578,Z1015,Z1015⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7505 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3126,Z5306⟩,⟨⟨(R u32 Z1419 32),(R Z6838 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2340,(R (R Z7664 u21 21) u85 85),Z2340,Z2340⟩,Z3437,Z5569⟩⟩,⟨⟨⟨Z353,Z5852,Z353,Z353⟩,⟨(R u114 Z1750 114),Z7092,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2673,Z7797,Z2673,Z2673⟩,Z3800⟩,⟨⟨Z695,Z6328,Z695,Z695⟩,⟨Z1972,(R (R Z7425 u21 21) u85 85),Z1972,Z1972⟩,(R Z2967 u50 50),Z5028⟩,⟨⟨Z1121,Z6652,Z1121,Z1121⟩,⟨(R u74 Z2182 74),Z7538,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3205,Z5408⟩,⟨⟨Z1485,Z6891,Z1485,Z1485⟩,⟨(R u112 Z2386 112),(R Z7689 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500,Z5651⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5746,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1574 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),(R Z7716 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3632⟩,⟨⟨(R u74 Z497 74),Z5990,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1839,(R Z7125 u89 89),Z1839,Z1839⟩,⟨(R Z2757 u50 50),Z7852,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3855⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6458 u21 21) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2025,Z7455,Z2025,Z2025⟩,Z3031,Z5186⟩,⟨⟨(R u32 Z1216 32),Z6743,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2255 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5477⟩⟩,⟨⟨⟨Z267,Z5788,Z267,Z267⟩,⟨(R u96 Z1608 96),Z6998,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2485 112),Z7740,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3668⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6056 u21 21) u85 85),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1870,Z7161,Z1870,Z1870⟩,(R u55 (R Z2810 u51 51) 55),Z3876⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6528 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2071 112),Z7477,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3103,Z5267⟩,⟨⟨(R Z1330 u10 10),(R (R Z6822 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2313,(R (R Z7647 u21 21) u85 85),Z2313,Z2313⟩,Z3375,Z5534⟩⟩,⟨⟨⟨Z309,Z5828,Z309,Z309⟩,⟨(R u96 Z1654 96),Z7024,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z7773,Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u9 Z637 9),Z6148,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1932,Z7408,Z1932,Z1932⟩,(R u49 Z2910 49),Z4863⟩,⟨⟨Z1023,Z6604,Z1023,Z1023⟩,⟨Z2144,(R (R Z7511 u21 21) u85 85),Z2144,Z2144⟩,(R Z3155 u117 117),Z5323⟩,⟨⟨(R u32 Z1430 32),Z6849,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2345,(R (R Z7668 u21 21) u85 85),Z2345,Z2345⟩,Z3455,Z5584⟩⟩,⟨⟨⟨Z359,Z5863,Z359,Z359⟩,⟨Z1765,Z7106,Z1765,Z1765⟩,⟨(R u49 Z2686 49),Z7805,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3820⟩,⟨⟨(R u74 Z704 74),Z6364,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1976,(R (R Z7429 u21 21) u85 85),Z1976,Z1976⟩,Z2984,Z5058⟩,⟨⟨(R Z1144 u85 85),Z6672,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2203,Z7543,Z2203,Z2203⟩,Z3211,Z5415⟩,⟨⟨(R (R Z1517 u85 85) u89 89),Z6937,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7694 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3510,Z5679⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5759,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1578 32),(R Z6982 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2472 112),(R Z7722 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6004,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1847,Z7132,Z1847,Z1847⟩,Z2776,Z3860⟩,⟨⟨Z883,(R (R Z6468 u21 21) u85 85),Z883,Z883⟩,⟨(R u48 Z2038 48),Z7460,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3048 u121 121),Z5203⟩,⟨⟨(R u96 Z1232 96),Z6783,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3328,Z5484⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5798,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1642 32),Z7003,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z7745,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3677⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z6076,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7170,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u55 Z2843 55),Z3880⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6546,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2083,Z7486,Z2083,Z2083⟩,Z3107,Z5283⟩,⟨⟨Z1360,(R Z6829 u89 89),Z1360,Z1360⟩,⟨Z2326,(R (R Z7654 u21 21) u85 85),Z2326,Z2326⟩,Z3393,Z5543⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5833,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1658 96),Z7030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7777,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3767⟩,⟨⟨(R u69 Z658 69),Z6164,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1943,Z7413,Z1943,Z1943⟩,Z2947,Z4901⟩,⟨⟨Z1029,Z6624,Z1029,Z1029⟩,⟨(R u74 Z2166 74),Z7528,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3163,Z5374⟩,⟨⟨(R u96 Z1444 96),Z6858,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2361 48),(R (R Z7673 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467,Z5603⟩⟩,⟨⟨⟨Z379,Z5869,Z379,Z379⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7110 u21 21) u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2698 49),Z7811,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3827⟩,⟨⟨Z738,Z6392,Z738,Z738⟩,⟨(R u55 Z1989 55),(R Z7434 u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R u114 Z2990 114),Z5083⟩,⟨⟨Z1148,Z6704,Z1148,Z1148⟩,⟨(R u75 Z2224 75),Z7547,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u55 Z3229 55),Z5427⟩,⟨⟨(R u32 Z1530 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2409 48),(R Z7699 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3560,Z5706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22023 ok22023)
