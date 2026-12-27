import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s42376 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3195163) (lf 8707745986390446866446) (lf 2113540)) (node (lf 89464347826477860678582280) (lf 6862972505321892069400) (lf 115461874925636) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 7896134299634698403884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 1157540563022135318) (lf 6375989279) (lf 6375989279))) (node (node (lf 87420906365063) (lf 3162443) (lf 1044916485330108436) (lf 87420906365063)) (node (lf 131403519221903) (lf 8043492070646436053020) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132458688581) (lf 9371864823832450269238) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 1157555957258895398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 819742003801809030) (lf 3473791) (lf 111061009776666) (lf 819742003801809030)) (node (lf 11437260579666835849238) (lf 8043537107742221467678) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027432081) (lf 9372026965513663807564) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735727) (lf 141301337997394) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7010483411371519295630) (lf 7379517363785671557136) (lf 7748398214159633039398) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 8855220874082240544808) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 1157506477624295438) (lf 8120901705) (lf 8120901705)) (node (lf 16980484317) (lf 1044926379994693640) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 129751902421006) (lf 13221666949)) (node (lf 1342104577880981547) (lf 7379517368183718068248) (lf 127556637229126) (lf 1342104577880981547)) (node (lf 127007083520135) (lf 8043618181331607306286) (lf 127007083520135) (lf 127007083520135)) (node (lf 761937) (lf 909815645750247450) (lf 761937) (lf 761937))) (node (node (lf 26939175854089) (lf 3359063) (lf 7231871356900223533078) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 6862963500321660567580) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480325) (lf 9372080996614564446262) (lf 15906480325) (lf 15906480325)) (node (lf 9150634525732254580904) (lf 1157555957527330858) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 972878685320454292) (lf 900827138461597726) (lf 8707610890496253411364) (lf 972878685320454292)) (node (lf 8120639541) (lf 7379508364282998194206) (lf 8120639541) (lf 8120639541)) (node (lf 46734814781461) (lf 9372026969911710318676) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 141303217045614) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773132750418941878276) (lf 9298275985030361579536) (lf 111061815083046) (lf 10773132750418941878276)) (node (lf 17114325167) (lf 8855256902879259574312) (lf 17114325167) (lf 17114325167)) (node (lf 51133398212635) (lf 945844441963970574) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 1044942872669356040) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133852274697) (lf 3440941) (lf 6125057704176870785044) (lf 40133852274697)) (node (lf 11068316686594672508964) (lf 8043681219631762702360) (lf 8707908153360427843666) (lf 11068316686594672508964)) (node (lf 99135754527527676485877828) (lf 8043708253324154880046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 882795695575695396) (lf 2105561) (lf 2105561))) (node (node (lf 46732801155093) (lf 3211631) (lf 107762206408726) (lf 46732801155093)) (node (lf 16174686381) (lf 7527109337371195686940) (lf 16174686381) (lf 16174686381)) (node (lf 114912858267791) (lf 9372026955618059157562) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639371844329504812) (lf 17248583748) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 119859250954395) (lf 6715299469142098378768) (lf 8707745998485074772004) (lf 119859250954395)) (node (lf 1414164371881811994) (lf 7600959365160463040542) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14295802005) (lf 88520215609352) (lf 14295802005) (lf 14295802005)) (node (lf 16711852213) (lf 882786895388639240) (lf 16711852213) (lf 16711852213))) (node (node (lf 1026915284316102788) (lf 6862900447727854010392) (lf 882798993372381226) (lf 1026915284316102788)) (node (lf 2105535) (lf 9371846801737359360040) (lf 2105535) (lf 2105535)) (node (lf 990912328639266970) (lf 1157515274120101908) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3416479) (lf 14093533192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13758734493) (lf 3506497) (lf 7453250299084138692628) (lf 13758734493)) (node (lf 15906349229) (lf 8855401009271242670104) (lf 15972876398) (lf 15906349229)) (node (lf 50033081294923) (lf 9371765743541136310324) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941733) (lf 11007172644) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 3473785) (lf 130851950936086) (lf 1237015)) (node (lf 12416622741) (lf 8855419025868775440412) (lf 12416622741) (lf 12416622741)) (node (lf 8781650092566125265038) (lf 9371909869724328706120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 1157540566511796298) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8117414157133615939732) (lf 7600770206279531741200) (lf 111061680865316) (lf 8117414157133615939732)) (node (lf 4094009373) (lf 8855419026968287068190) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 111061479538696) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 10334978056) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875364007) (lf 7379454317788934766616) (lf 1062942978467528746) (lf 127005875364007)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 141297177247764) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 675618017350172686) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13020217476) (lf 3391773) (lf 891790799464349710) (lf 13020217476)) (node (lf 128104984289447) (lf 7822203197156533583896) (lf 127556503011396) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 9150548925446248644652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587355) (lf 1071945232067444758) (lf 17114587355) (lf 17114587355))) (node (node (lf 113810124972175) (lf 3293515) (lf 1071938083094380564) (lf 113810124972175)) (node (lf 105015105904783) (lf 9371657643955939688476) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 9371873831031705026614) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 17248337958) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 963870386419851398) (lf 878288798956634136) (lf 1044919783864991770) (lf 963870386419851398)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 8043744299713359953998) (lf 1728595) (lf 1728595)) (node (lf 131407411798191) (lf 17248698450) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 8191210140627843072142) (lf 8043618164838932889616) (lf 7453367402570055188518) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 7379508369780556333096) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 738678859104550926) (lf 14564384969) (lf 14564384969)) (node (lf 14093889002893308837950) (lf 11140382728) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 6051207677487115059220) (lf 13355835527)) (node (lf 102816082665643) (lf 7896026202248525037592) (lf 8781596046065551425610) (lf 102816082665643)) (node (lf 127008023044231) (lf 7600959373956556062766) (lf 127008023044231) (lf 127008023044231)) (node (lf 1056849) (lf 1062938033081122842) (lf 1056849) (lf 1056849))) (node (node (lf 10035389090458612408334) (lf 3408225) (lf 7231889371298733047830) (lf 10035389090458612408334)) (node (lf 7583703087) (lf 6862972507520915324956) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 8043681238323460374586) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 17248370730) (lf 15906726091) (lf 15906726091))) (node (node (lf 50031738724379) (lf 981891933633462330) (lf 7231889378995314442276) (lf 50031738724379)) (node (lf 12416639157) (lf 9150404802561591132190) (lf 12416639157) (lf 12416639157)) (node (lf 12544200349672429617172) (lf 9372062999808240975958) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 132507192107241) (lf 2105462) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1315079681447600132) (lf 6198808653873847435288) (lf 8781695105466144456742) (lf 1315079681447600132)) (node (lf 516153) (lf 7822257249148155150376) (lf 516153) (lf 516153)) (node (lf 12765570287955625000986) (lf 1157554856136638478) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 13153894408) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143287027277828) (lf 3391797) (lf 7453223277486374420500) (lf 9740205143287027277828)) (node (lf 130304007577771) (lf 9371846792941266337816) (lf 129756465823826) (lf 130304007577771)) (node (lf 119310502125765) (lf 9371873826633658515502) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 909817295487451172) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 99516339658901) (lf 3342703) (lf 108861718052886) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 9150422815860589019164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 113813078204559) (lf 8855355999663247949896) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 1157540566243360838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 51129237069845) (lf 8043465042451602014224) (lf 7453376408669798318116) (lf 51129237069845)) (node (lf 12819325099) (lf 9150485867354883948574) (lf 12819325099) (lf 12819325099)) (node (lf 48934106488855) (lf 88520752545800) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555109966004) (lf 9932275720) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 30239724216359) (lf 7822131139562495524888) (lf 8707755008982864412714) (lf 30239724216359)) (node (lf 2105533) (lf 7896134297435675148328) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 1157518572655034388) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 15570108424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112161730035856) (lf 3195205) (lf 7305793440084505690132) (lf 112161730035856)) (node (lf 25841409253391) (lf 9372062965723380514840) (lf 25841409253391) (lf 25841409253391)) (node (lf 181425459019851) (lf 8043681235024925491252) (lf 181425459019851) (lf 181425459019851)) (node (lf 1876133) (lf 882796797234806822) (lf 1876133) (lf 1876133))) (node (node (lf 47832447049751) (lf 3219847) (lf 738675009203240986) (lf 47832447049751)) (node (lf 1548469) (lf 9372026939125384740892) (lf 1548469) (lf 1548469)) (node (lf 5436465169) (lf 9298276015816687157320) (lf 5436465169) (lf 5436465169)) (node (lf 9298226494919463764140) (lf 1071967772794011722) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 34636696870927) (lf 9371657637358869921808) (lf 945846089620799524) (lf 34636696870927)) (node (lf 12685107373) (lf 9150666011339979096094) (lf 12685107373) (lf 12685107373)) (node (lf 999917878962176198) (lf 141302814277640) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13872528070710259286072) (lf 891802890870751240) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1035927981531660455) (lf 7895963151853741735960) (lf 11409473578) (lf 1035927981531660455)) (node (lf 1459208065542299652) (lf 9371729710346070769708) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16980353229) (lf 738678859641421846) (lf 16980353229) (lf 16980353229)) (node (lf 3162391) (lf 6125057700878335901710) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 8560235084195285319694) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 9150368770466037219352) (lf 1071964471373447236) (lf 8560118009301034123428)) (node (lf 179225630408775) (lf 9372080991117006307372) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038111) (lf 10805755926) (lf 14967038111) (lf 14967038111))) (node (node (lf 113811198697607) (lf 3457357) (lf 8707556839604143472662) (lf 113811198697607)) (node (lf 131404458746023) (lf 6715371533333206204444) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 9150548930943806783542) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1157533967294447658) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48929945346069) (lf 900827138058944536) (lf 1071941381629263898) (lf 48929945346069)) (node (lf 105015642742935) (lf 6862972508620426952734) (lf 105015642742935) (lf 105015642742935)) (node (lf 1522266157846528083) (lf 9371909873022863589454) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762366017742) (lf 141302814392424) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 270361) (lf 8043681215233716191248) (lf 882796794349125670) (lf 270361)) (node (lf 12819325111) (lf 8043591156435308150824) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 765700456868823054) (lf 16711885013) (lf 16711885013)) (node (lf 140754602934462) (lf 1044928579017981960) (lf 140754602934462) (lf 140754602934462)))) (node (node (node (lf 891803995751956615) (lf 3162411) (lf 6125012668180596998164) (lf 891803995751956615)) (node (lf 102266259734699) (lf 7379535382582227583000) (lf 8781695125257353756746) (lf 102266259734699)) (node (lf 8486466154191170060422) (lf 8855337970971087274030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827025) (lf 141297579900954) (lf 1827025) (lf 1827025))) (node (node (lf 14026940559) (lf 3514795) (lf 765694407944257558) (lf 14026940559)) (node (lf 7583703081) (lf 9371729701549977747484) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 8043708259921224646714) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 1157536168062566468) (lf 15772246187) (lf 15772246187))) (node (node (lf 1270064576834289691) (lf 963883583041880142) (lf 8560054952304818077732) (lf 1270064576834289691)) (node (lf 12416622761) (lf 7600896314765679738910) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 9372063014101892137072) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507057856721) (lf 882783596853706760) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99517145063557) (lf 7600761203478323494936) (lf 129753513033766) (lf 99517145063557)) (node (lf 1056829) (lf 7527172394363048755240) (lf 1056829) (lf 1056829)) (node (lf 122610245066955) (lf 141296774594574) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1062960569982205960) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11611021445) (lf 3359035) (lf 90169885884436) (lf 11611021445)) (node (lf 130304812884139) (lf 7896134288639582126104) (lf 8781713156148537688168) (lf 130304812884139)) (node (lf 128107132035269) (lf 8855419035764380090414) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 1157540563961659428) (lf 1925351) (lf 1925351))) (node (node (lf 117110136316053) (lf 3457393) (lf 8707809041183276679190) (lf 117110136316053)) (node (lf 1523892) (lf 8043681221830785957916) (lf 1523892) (lf 1523892)) (node (lf 131406606491847) (lf 7896134315027861192776) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057823917) (lf 1157554859894734918) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10478164998020239958042) (lf 6862891436130552741904) (lf 8781541981979301953572) (lf 10478164998020239958042)) (node (lf 1548349) (lf 7896134291938117009438) (lf 1548349) (lf 1548349)) (node (lf 47834326425623) (lf 141298250317832) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043460841767092) (lf 1044917583901540360) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 161631833538599) (lf 9150296712871999160344) (lf 909820591136653354) (lf 161631833538599)) (node (lf 1450145) (lf 8855401018067335692328) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 909815645347594260) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 130849803452424) (lf 3293449) (lf 3293449)))) (node (node (node (lf 25840603766799) (lf 3162439) (lf 107762072190996) (lf 25840603766799)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 129207314800843) (lf 9372080995515052818484) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 909818394999078950) (lf 15638257831) (lf 15638257831))) (node (node (lf 1252047979033116695) (lf 3441021) (lf 7748398207562563272730) (lf 1252047979033116695)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 9298086866831360507980) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 13557309514) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52228882882575) (lf 8043537100045640073232) (lf 127554355527716) (lf 52228882882575)) (node (lf 12685058205) (lf 6420241649148895789096) (lf 12685058205) (lf 12685058205)) (node (lf 999917878962077846) (lf 141303216979976) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16712016057) (lf 1062939679260966920) (lf 16712016057) (lf 16712016057))) (node (node (lf 1384489) (lf 9297915701458217795608) (lf 8781541999571487998020) (lf 1384489)) (node (lf 125907840344261) (lf 8043618180232095678508) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 1157518572789252118) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 8560027918612425900046) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1220741) (lf 3195173) (lf 8707908115977032499214) (lf 1220741)) (node (lf 1044936280432255140) (lf 7379508360984463310872) (lf 8707809067571555745862) (lf 1044936280432255140)) (node (lf 127007486189767) (lf 7896026214343152943150) (lf 127007486189767) (lf 127007486189767)) (node (lf 778333) (lf 747686059164614682) (lf 778333) (lf 778333))) (node (node (lf 927837190414786694) (lf 3277139) (lf 7453223278585886048278) (lf 927837190414786694)) (node (lf 8781505959783715651750) (lf 7895963154052764991516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480331) (lf 9150666024534118629430) (lf 15906480331) (lf 15906480331)) (node (lf 136904835670185) (lf 1157540564364312618) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 84628054252200188107194376) (lf 900827138327379996) (lf 7231871364596804927524) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 8043564129339985739806) (lf 3825655833) (lf 3825655833)) (node (lf 117661972979906) (lf 9372026966613175435342) (lf 117661972979906) (lf 117661972979906)) (node (lf 9372026984762097385646) (lf 141303082827884) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1319065) (lf 9371864802941729341456) (lf 108862791794726) (lf 1319065)) (node (lf 12819292335) (lf 7600878305864728363048) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 891801246435426318) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 11408850952) (lf 1056895) (lf 1056895)))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 7453178241490100633620) (lf 22541666164741)) (node (lf 1417261) (lf 7527172385566955733016) (lf 129755928952906) (lf 1417261)) (node (lf 57729259987013) (lf 8855355985369596788782) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 1157516374705487908) (lf 1810641) (lf 1810641))) (node (node (lf 15944596496389) (lf 3309929) (lf 8560172038198548529174) (lf 15944596496389)) (node (lf 11879702673) (lf 7896026204447548293148) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300615) (lf 8855419042361449857082) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 1157554859760517188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120409073901723) (lf 5756068777307456864272) (lf 7305793448880598712356) (lf 120409073901723)) (node (lf 16711622825) (lf 9150422816960100646942) (lf 16711622825) (lf 16711622825)) (node (lf 117112149942421) (lf 88520619204628) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818463007429755056) (lf 78073244532744) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 125906229502117) (lf 6346391613663047041048) (lf 7748515309948968140842) (lf 125906229502117)) (node (lf 1564861) (lf 8043681228427855724584) (lf 1564861) (lf 1564861)) (node (lf 999920078253867210) (lf 725164212334313492) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293443) (lf 1044950569250865160) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13758734481) (lf 3375425) (lf 8707610881700160389140) (lf 13758734481)) (node (lf 15906250925) (lf 9298086838244058185752) (lf 130857453863016) (lf 15906250925)) (node (lf 1044953874296258756) (lf 9372026949020989390894) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906709733) (lf 1071946882073083940) (lf 15906709733) (lf 15906709733))) (node (node (lf 954848893111279748) (lf 3375481) (lf 127553416003606) (lf 954848893111279748)) (node (lf 1387141674337476628) (lf 9371864809538799108124) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8781650092566125297862) (lf 9150539933640156676168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 141300532691014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14832345243) (lf 6198817656675055681552) (lf 8560199067492894195748) (lf 14832345243)) (node (lf 8389107771) (lf 9371873817837565493278) (lf 8389107771) (lf 8389107771)) (node (lf 103367511432038939215151174) (lf 107762944606216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511255) (lf 10066509832) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100616656707719) (lf 6420223625954293252120) (lf 115460130095146) (lf 100616656707719)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1157552657516003348) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 7231790287708884205582) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1215997190170869775) (lf 3293511) (lf 111060607123476) (lf 1215997190170869775)) (node (lf 97318524510351) (lf 7526983236581629083676) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053962173263995074) (lf 8043681236124437119030) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1071984270166769830) (lf 1044926383820439590) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 118209782161559) (lf 3359103) (lf 107762474844186) (lf 118209782161559)) (node (lf 65424767508503) (lf 7527028273677414498334) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948559) (lf 9298122895628379537484) (lf 16174948559) (lf 16174948559)) (node (lf 1648386740299874350) (lf 1157554860700041298) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87421577519247) (lf 7895990169053459496976) (lf 130852890460196) (lf 87421577519247)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 8120901719) (lf 1318920) (lf 8120901719) (lf 8120901719)) (node (lf 1711438235534458940) (lf 765703198936973320) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 31338833174537) (lf 7600833261072361553944) (lf 909834884787814468) (lf 31338833174537)) (node (lf 125907571875973) (lf 9371846803936382615596) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054863) (lf 1157533965952270358) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1106053) (lf 3244315) (lf 882783600209592334) (lf 1106053)) (node (lf 97318121824421) (lf 7379481339386699038744) (lf 8707908145663846449220) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 8855364991469339918380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523603999) (lf 1044923634303172630) (lf 8523603999) (lf 8523603999))) (node (node (lf 96216999387271) (lf 3195211) (lf 127553281785876) (lf 96216999387271)) (node (lf 105015105904807) (lf 8855148809891132719132) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551710789) (lf 7896134305132256542774) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 91270270599206) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 963857191877664902) (lf 3506559) (lf 945840592062660634) (lf 963857191877664902)) (node (lf 11437512784544570728470) (lf 9150341752166807830558) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16174948553) (lf 9298276018015710412876) (lf 16174948553) (lf 16174948553)) (node (lf 132507191861423) (lf 14093533217) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8191075032088930599054) (lf 7896026197850478526480) (lf 8560054953404329705510) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 9150368779262130241576) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 725162012908371982) (lf 5973286937) (lf 5973286937)) (node (lf 16980353213) (lf 1062940778772611080) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 1071934784559497230) (lf 13221798021)) (node (lf 163830319906859) (lf 7527091320773662916632) (lf 129755660517446) (lf 163830319906859)) (node (lf 127008023109831) (lf 8855274920576303972398) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056861) (lf 945844442769276954) (lf 1056861) (lf 1056861))) (node (node (lf 44531361898505) (lf 3359067) (lf 8560036930209727168534) (lf 44531361898505)) (node (lf 3288719405) (lf 7379472334386467536924) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 7527172404258653405242) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 93469293854762) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1269787) (lf 981891931754414110) (lf 8781397866791225835556) (lf 1269787)) (node (lf 3825541145) (lf 8043591150937750011934) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 9150666042126304673878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225898279995991998988336) (lf 15973228654) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1315079681447624741) (lf 9372062961325334003728) (lf 8560235097389424853030) (lf 1315079681447624741)) (node (lf 17114325151) (lf 9150404808059149271080) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 1044923633766301710) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105597) (lf 1062957271447273480) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 6272631656766815633428) (lf 40134926016521)) (node (lf 11068532865974057410596) (lf 8855337958876459368472) (lf 1044950570190569554) (lf 11068532865974057410596)) (node (lf 99135754527527676485877768) (lf 8855364992568851546158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777825) (lf 1157532867380150308) (lf 1777825) (lf 1777825))) (node (node (lf 46732801187861) (lf 3244399) (lf 7748524306153106620438) (lf 46732801187861)) (node (lf 11879653521) (lf 7822257242551085383708) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967695) (lf 9372062984415078187066) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314162220) (lf 909835987185123398) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 119859250970779) (lf 7379382255796850196496) (lf 8781532974780047196196) (lf 119859250970779)) (node (lf 12685107371) (lf 7822320294045380313118) (lf 12685107371) (lf 12685107371)) (node (lf 8117540287063797563540) (lf 141296773742600) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980287669) (lf 891794094777597960) (lf 16980287669) (lf 16980287669))) (node (node (lf 1026919682362613892) (lf 7379409281792660979736) (lf 107763548586026) (lf 1026919682362613892)) (node (lf 1548473) (lf 8855355982071061905448) (lf 1548473) (lf 1548473)) (node (lf 999919527894007962) (lf 747686058761961492) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 1062977062656868360) (lf 3449251) (lf 3449251)))) (node (node (node (lf 94568470151300) (lf 3522881) (lf 8707628896098669903892) (lf 94568470151300)) (node (lf 8707709976289488486564) (lf 9150548914451132366872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486237360290627659) (lf 8043618184630142189620) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906676933) (lf 17248321572) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 3506553) (lf 10067296278) (lf 30238650343447)) (node (lf 1515701) (lf 9150566931048665137180) (lf 1515701) (lf 1515701)) (node (lf 8781650092016033906830) (lf 9150666034429723279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 1044946175029739594) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 8560235096289913225252) (lf 1302559)) (node (lf 8389107757) (lf 9150566932148176764958) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 141300800765960) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 747687700647411720) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005338427527) (lf 7527028270378879615000) (lf 129753781469226) (lf 127005338427527)) (node (lf 46734412161093) (lf 7600842279266732589100) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 10805739540) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 82472901722126) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 108861181181966) (lf 1089541)) (node (lf 128105521160359) (lf 7895990173451506008088) (lf 8781713136357328388164) (lf 128105521160359)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 1157555956185153558) (lf 14967070879) (lf 14967070879))) (node (node (lf 113811198713999) (lf 3342667) (lf 130851816718356) (lf 113811198713999)) (node (lf 131404458746027) (lf 6346436651858344083484) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323595) (lf 9371900852629469298742) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835915977) (lf 882798996258062378) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253401) (lf 878294296514854936) (lf 127553684439066) (lf 1253401)) (node (lf 12819292327) (lf 8043555122140730982430) (lf 12819292327) (lf 12819292327)) (node (lf 50033618231379) (lf 8855401038958056620110) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773452495) (lf 1157554862176436328) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1318945) (lf 7600959357463881646096) (lf 7748515307749944885286) (lf 1318945)) (node (lf 4228243487) (lf 7600869298665473605672) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 1157515273717448718) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002892771967038) (lf 882798990016725000) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 7231799298206673846292) (lf 11208417415)) (node (lf 129204361732267) (lf 8043600154838469885976) (lf 945866980341727306) (lf 129204361732267)) (node (lf 8486466157489772093634) (lf 7822320302841473335342) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106390194915959185433296928) (lf 1071945232335880218) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82209907429036952849072136) (lf 3440993) (lf 7748398205363540017174) (lf 82209907429036952849072136)) (node (lf 3288702993) (lf 7379481341585722294300) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9150485882748046737466) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 891820489163980868) (lf 15906726059) (lf 15906726059))) (node (node (lf 50031738740763) (lf 927851487487967304) (lf 7305676355290286866468) (lf 50031738740763)) (node (lf 12416639145) (lf 9371765731446508404766) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 9372081014206750490710) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 666610811518697480) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99517413531813) (lf 6420169582758764707864) (lf 1044926380934758438) (lf 99517413531813)) (node (lf 516145) (lf 7896044225443127574568) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1071945231530573838) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 945864778902454280) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152083120300036) (lf 3424565) (lf 7748371182666264117268) (lf 9740205152083120300036)) (node (lf 11611234469) (lf 7600977376260437671960) (lf 1071972167954841682) (lf 11611234469)) (node (lf 128106595147973) (lf 8855401021365870575662) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 909817293339967524) (lf 1892581) (lf 1892581))) (node (node (lf 117108525703317) (lf 3375473) (lf 909809596020375574) (lf 117108525703317)) (node (lf 12550856885) (lf 9297996768450533867548) (lf 12550856885) (lf 12550856885)) (node (lf 131406606491851) (lf 9150503904843137646664) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127639725) (lf 1044943976006484038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10478020867438799962132) (lf 5829873768000938803216) (lf 7748524313849688014884) (lf 10478020867438799962132)) (node (lf 12819325083) (lf 9298059819944828796958) (lf 12819325083) (lf 12819325083)) (node (lf 65426915254295) (lf 141297310679048) (lf 65426915254295) (lf 65426915254295)) (node (lf 138555109834932) (lf 738672804676943880) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 1324087980348211239) (lf 7895918115857467949080) (lf 108863060230186) (lf 1324087980348211239)) (node (lf 1515697) (lf 8855364989270316662824) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 882794047583322132) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1071986461069115400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161730035844) (lf 3227973) (lf 7453367392674450538516) (lf 112161730035844)) (node (lf 61026049810471) (lf 9372080980121890029592) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410416455883) (lf 8855355988668131672116) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 1157532867514368038) (lf 15369543845) (lf 15369543845))) (node (node (lf 1252030385236410391) (lf 3375485) (lf 90170288537626) (lf 1252030385236410391)) (node (lf 12148056213) (lf 9372080982320913285148) (lf 12148056213) (lf 12148056213)) (node (lf 7583965261) (lf 9372062992111659581512) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 1157555959674814538) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 52228882915343) (lf 6346436645261274316816) (lf 115459727441956) (lf 52228882915343)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 8191327264458147414166) (lf 129753177489416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 909817289648668680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1035923583082487942) (lf 8043537104443686584344) (lf 7748524331441874059332) (lf 1035923583082487942)) (node (lf 1459212463588810756) (lf 7896026213243641315372) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832738461) (lf 747686058896179222) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 7231862345302922264590) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 2483200005) (lf 3359007) (lf 8781596013080202592270) (lf 2483200005)) (node (lf 1044931881915957412) (lf 9297942723055982067736) (lf 130855037943876) (lf 1044931881915957412)) (node (lf 179226167279687) (lf 7379508373079091216430) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587343) (lf 17248206870) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198828687) (lf 3490125) (lf 84672461881366) (lf 113811198828687)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 9298122883533751631926) (lf 13758980293) (lf 13758980293)) (node (lf 136905372803273) (lf 909820594022334506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 31337759301641) (lf 927848735823216664) (lf 130852219371546) (lf 31337759301641)) (node (lf 855785096552431766) (lf 7379481342685233922078) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410953392339) (lf 8855419053356566134862) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762366017710) (lf 15570575464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 270353) (lf 9150485859658302554128) (lf 107763280150566) (lf 270353)) (node (lf 12819325103) (lf 9150395800859894513704) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 1157518572252381198) (lf 14564368537) (lf 14564368537)) (node (lf 1153061708313116862) (lf 1062942977795899400) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 6272586620770541846548) (lf 13745036271621)) (node (lf 128654538801323) (lf 7600896311467144855576) (lf 1044946172144058442) (lf 128654538801323)) (node (lf 8486466157489704943750) (lf 9150485876150976970798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105567) (lf 10805788698) (lf 2105567) (lf 2105567))) (node (node (lf 114910844559503) (lf 3539297) (lf 93468555034646) (lf 114910844559503)) (node (lf 7583703057) (lf 6862999529118679597084) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330831) (lf 8855364999165921312826) (lf 61029271330831) (lf 61029271330831)) (node (lf 1071986469458493610) (lf 945863684692525124) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 102815008792731) (lf 981902379597906006) (lf 8707628904894762926116) (lf 102815008792731)) (node (lf 12416622745) (lf 7822257243650597011486) (lf 12416622745) (lf 12416622745)) (node (lf 14832804051) (lf 9372081028500401651824) (lf 14832804051) (lf 14832804051)) (node (lf 9445818464107210014928) (lf 909805195020582920) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125906229469349) (lf 7895909108658213191704) (lf 130853024677926) (lf 125906229469349)) (node (lf 466993) (lf 7600959370658021179432) (lf 466993) (lf 466993)) (node (lf 122610245066907) (lf 10805690382) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 1071967769371164680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13758505093) (lf 3473723) (lf 6272640663966070390804) (lf 13758505093)) (node (lf 15906218155) (lf 8043708241229526974488) (lf 1062977063327989864) (lf 15906218155)) (node (lf 8560262142083443769540) (lf 9371927869829187059758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892547) (lf 1044925284308811812) (lf 1892547) (lf 1892547))) (node (node (lf 117110136348821) (lf 3482023) (lf 115458787917846) (lf 117110136348821)) (node (lf 1523894) (lf 9150485866255372320796) (lf 1523894) (lf 1523894)) (node (lf 122609439662223) (lf 8855365006862502707272) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091597) (lf 1071965573770756166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10478164998020239958036) (lf 7379400270195359711248) (lf 891802894092255268) (lf 10478164998020239958036)) (node (lf 4094124085) (lf 8043708244528061857822) (lf 4094124085) (lf 4094124085)) (node (lf 65426781003799) (lf 91270269943816) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523817079) (lf 1062931982679457800) (lf 8523817079) (lf 8523817079))) (node (node (lf 100617059377319) (lf 9297870665461944008728) (lf 111062083518506) (lf 100617059377319)) (node (lf 2105521) (lf 9150548923247225389096) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 1157536164841340948) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 15972810760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 43432789811215) (lf 3211591) (lf 891794097999233044) (lf 43432789811215)) (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 8634058124478226456770) (lf 9371783759039157452854) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911047) (lf 1157536166049300518) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301511) (lf 3473789) (lf 765696606967513114) (lf 87421443301511)) (node (lf 12148056213) (lf 6715371534432717832222) (lf 12148056213) (lf 12148056213)) (node (lf 7583965201) (lf 9371873843126332932172) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 17248632906) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86441664369572614550798358) (lf 9150341744470226436112) (lf 1062939679932645412) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 7379472340983537303592) (lf 16980091061) (lf 16980091061)) (node (lf 999917328870719638) (lf 10805493768) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136904835801273) (lf 1071946878649925640) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31338833174565) (lf 9371702677753190219800) (lf 891820486278299716) (lf 31338833174565)) (node (lf 112713432342661) (lf 7527172396562072010796) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 882794047717539862) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 738668412133474318) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1351813) (lf 3227941) (lf 1044913186795225102) (lf 1351813)) (node (lf 1400875) (lf 7600869289869380583448) (lf 945864781318471750) (lf 1400875)) (node (lf 113812943986823) (lf 8855256906177794457646) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 882794047985975322) (lf 778321) (lf 778321))) (node (node (lf 927837191354318991) (lf 3391829) (lf 7748371183765775745046) (lf 927837191354318991)) (node (lf 8781442908838841073806) (lf 8043537106642709839900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 9372026953419035902006) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 1157552658992398378) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 828750302635278484) (lf 981891931620196380) (lf 7453232293481722200100) (lf 828750302635278484)) (node (lf 8120639543) (lf 8855220868584682405918) (lf 8120639543) (lf 8120639543)) (node (lf 119860996235458) (lf 9298276019115222040654) (lf 119860996235458) (lf 119860996235458)) (node (lf 9372022478413690945710) (lf 15839010924) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1319057) (lf 7896134284241535614992) (lf 7748542329347709157414) (lf 1319057)) (node (lf 12819292319) (lf 7822239234749645635624) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 1157533965415399438) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 891820483057057800) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 7748326146669990330388) (lf 40133852209157)) (node (lf 26941055131685) (lf 7600959361861928157208) (lf 1071967769908330570) (lf 26941055131685)) (node (lf 40136939708425) (lf 9298077843139431333934) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 765702107411333156) (lf 2105565) (lf 2105565))) (node (node (lf 29139004497941) (lf 3342697) (lf 8707745990788493377558) (lf 29139004497941)) (node (lf 16174686383) (lf 8043600157037493141532) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967755) (lf 9150566947541339553850) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 107762945015876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 102265185861787) (lf 5829855753602429288464) (lf 7453367401470543560740) (lf 102265185861787)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 14295916693) (lf 141302814277665) (lf 14295916693) (lf 14295916693)) (node (lf 974931) (lf 9529573384) (lf 974931) (lf 974931))) (node (node (lf 125905692565637) (lf 6420178589958019465240) (lf 8560172049193664806954) (lf 125905692565637)) (node (lf 1564857) (lf 8855337967672552390696) (lf 1564857) (lf 1564857)) (node (lf 8191345281055680184474) (lf 693635715132768276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 1062964968028782600) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11611119749) (lf 3408193) (lf 747678909923115028) (lf 11611119749)) (node (lf 12684992677) (lf 9371873814539030609944) (lf 15570223208) (lf 12684992677)) (node (lf 1044953874766045382) (lf 9298276001523035996206) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908965) (lf 1157555957124677668) (lf 1908965) (lf 1908965))) (node (node (lf 954862087519273109) (lf 3408249) (lf 1062931983351250966) (lf 954862087519273109)) (node (lf 1387141674136010772) (lf 8043708243428550230044) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 8191291231262545068174) (lf 8855401035659521736776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127590573) (lf 13288874054) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121508719730843) (lf 6420178585559972954128) (lf 8707773020082839044132) (lf 121508719730843)) (node (lf 4094074925) (lf 8043735266125826129950) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748167) (lf 141300398063624) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511223) (lf 882790193923571720) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875314855) (lf 6641584554839210524696) (lf 8707908131370195288106) (lf 127005875314855)) (node (lf 1630403) (lf 9372026945722454507560) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 1157554856539291668) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 666610818095415310) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1216014782356914191) (lf 3342663) (lf 945837293527777300) (lf 1216014782356914191)) (node (lf 131403519221931) (lf 7600770212876601507868) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053962173398212802) (lf 8855337975369133785142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 1157552658723962918) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 3383707) (lf 7748524308352129875994) (lf 100615985488007)) (node (lf 34638307581975) (lf 7600815249972386922526) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448465) (lf 9371927886321861476428) (lf 14027448465) (lf 14027448465)) (node (lf 132507192058063) (lf 1071972170840522834) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 122606218076303) (lf 8855220860888101011472) (lf 11006820388) (lf 122606218076303)) (node (lf 1564735) (lf 7600842277067709333544) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 1056776) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534327868) (lf 882796790993436680) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 57727112241161) (lf 7895981166252251250712) (lf 111063828348996) (lf 57727112241161)) (node (lf 125908377247941) (lf 7600977387255553949740) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604055) (lf 909815645481811990) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 765690009897746446) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 107761669537806) (lf 1597573)) (node (lf 101716168335525) (lf 7527055291976643887128) (lf 8781695121958818873412) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 9298086849239174463532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070935) (lf 1157552657650221078) (lf 14967070935) (lf 14967070935))) (node (node (lf 113809185431687) (lf 3244363) (lf 1062930883839623188) (lf 113809185431687)) (node (lf 96218744414351) (lf 9150296715071022415900) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458500) (lf 8855364996966898057270) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621361844068098088) (lf 141298385207334) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 963870386419859607) (lf 3539327) (lf 115459056353306) (lf 963870386419859607)) (node (lf 12416639143) (lf 6862963501421172195358) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 9372062994310682837068) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485263) (lf 14094180434) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8191210140627843104918) (lf 9150404794865009737744) (lf 8707628905994274553894) (lf 8191210140627843104918)) (node (lf 4228309039) (lf 9371729708147047514152) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 1157507577135939598) (lf 8120901657) (lf 8120901657)) (node (lf 1153060608667254972) (lf 1071947978161569800) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 130851414065166) (lf 10134610055)) (node (lf 163831125213227) (lf 7600878297068635340824) (lf 130855172161606) (lf 163831125213227)) (node (lf 118211393151111) (lf 9371783754641110941742) (lf 118211393151111) (lf 118211393151111)) (node (lf 1056857) (lf 1044923634571608090) (lf 1056857) (lf 1056857))) (node (node (lf 44533509398537) (lf 3318163) (lf 747680009434742806) (lf 44533509398537)) (node (lf 3288719401) (lf 8043555121041219354652) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 7822320309438543102010) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 141298653642794) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 32437673631771) (lf 900827139535339566) (lf 747687706016137252) (lf 32437673631771)) (node (lf 8120639529) (lf 7379517371482252951582) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429731860) (lf 9298239994716249522262) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 111225898279995991730552880) (lf 17248927854) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1315075283132653572) (lf 9372080975723843518480) (lf 115459861659686) (lf 1315075283132653572)) (node (lf 9371806279240076607646) (lf 9371765736944066543656) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12765570287955625001034) (lf 1157552657113350158) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105593) (lf 1071964470836232200) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 7231862348601457147924) (lf 40134926082057)) (node (lf 97318390292645) (lf 9150485864056349065240) (lf 127557442535506) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 9150512897748741242926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105553) (lf 891802896977936420) (lf 2105553) (lf 2105553))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 8560181045397803286550) (lf 10182836931263069331460)) (node (lf 16174686377) (lf 8043618171436002656284) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 9372080998813587701818) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 1157536168196784198) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1286173) (lf 7600743184681767469072) (lf 882795694837497892) (lf 1286173)) (node (lf 12685107355) (lf 7896107270340352737310) (lf 12685107355) (lf 12685107355)) (node (lf 1761367) (lf 88520618311688) (lf 1761367) (lf 1761367)) (node (lf 15369674933) (lf 945837291111350280) (lf 15369674933) (lf 15369674933))) (node (node (lf 1026919682631049348) (lf 7526983234382605828120) (lf 7453376411968333201450) (lf 1026919682631049348)) (node (lf 1548465) (lf 9298077839840896450600) (lf 1548465) (lf 1548465)) (node (lf 1810525) (lf 1157516373631746068) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1071984262045827080) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112160656195716) (lf 3547567) (lf 765693308432629780) (lf 112160656195716)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 181424653697099) (lf 7822320306140008218676) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906676901) (lf 765703206922960934) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 3539321) (lf 6272631660065350516762) (lf 47830836387863)) (node (lf 12685058213) (lf 9298140883638609985564) (lf 12685058213) (lf 12685058213)) (node (lf 1712209) (lf 9298239987019668127816) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1157552661139882058) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 8707809048879858073636) (lf 17044242358287)) (node (lf 8389107741) (lf 9298140884738121613342) (lf 8389107741) (lf 8389107741)) (node (lf 118211661586583) (lf 115459526115336) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 765702099425329160) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875298439) (lf 7600815246673852039192) (lf 1071950177722286122) (lf 127005875298439)) (node (lf 1459212463857270853) (lf 8855220876281263800364) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 17248190484) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 693632415859687438) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1409359877) (lf 3473693) (lf 909805197973864462) (lf 1409359877)) (node (lf 128104984289445) (lf 8043564126041450856472) (lf 1062957272118689860) (lf 128104984289445)) (node (lf 1468220762757857351) (lf 9150666019036560490540) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 88520753332246) (lf 14967038159) (lf 14967038159))) (node (node (lf 96217938911367) (lf 3375437) (lf 9933078548) (lf 96217938911367)) (node (lf 131403384971407) (lf 6420223628153316507676) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 8043744286519220420662) (lf 14027432139) (lf 14027432139)) (node (lf 128108608430249) (lf 1157532867782803498) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13745439023113) (lf 878297595049787416) (lf 1062934182374506522) (lf 13745439023113)) (node (lf 12819292311) (lf 8855211861385427648542) (lf 12819292311) (lf 12819292311)) (node (lf 5839167571) (lf 9150548944137946316878) (lf 5839167571) (lf 5839167571)) (node (lf 131407143362735) (lf 1157555961688080488) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 270367) (lf 7822320286348798918672) (lf 8560172046994641551398) (lf 270367)) (node (lf 8523341871) (lf 7822230227550390878248) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 747686058359308302) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 909820588183601160) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 82473304375316) (lf 13355901063)) (node (lf 129205167038635) (lf 9150404799263056248856) (lf 115462277578826) (lf 129205167038635)) (node (lf 7896134315035445444742) (lf 7896107279136445759534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827037) (lf 1157555956453589018) (lf 1827037) (lf 1827037))) (node (node (lf 10035389090458612408328) (lf 3473761) (lf 8560054944608236683286) (lf 10035389090458612408328)) (node (lf 7583703085) (lf 8043564128240474112028) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 8043699252721969889338) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 1157533969039278148) (lf 16040943819) (lf 16040943819))) (node (node (lf 1270046982769180699) (lf 1080973874818842696) (lf 7453250307880231714852) (lf 1270046982769180699)) (node (lf 12416639129) (lf 7379535385880762466334) (lf 12416639129) (lf 12416639129)) (node (lf 14564368595) (lf 9372026973210245202010) (lf 14564368595) (lf 14564368595)) (node (lf 132507192074449) (lf 675618010907656200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95119098552453) (lf 6862891440528599253016) (lf 127554489745446) (lf 95119098552453)) (node (lf 499769) (lf 8043618178033072422952) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 1157555955648282638) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 13288128520) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170948) (lf 3359031) (lf 8781388850795878055956) (lf 9740205152083657170948)) (node (lf 130303739125925) (lf 9371864807339775852568) (lf 130855977467986) (lf 130303739125925)) (node (lf 128107132035271) (lf 9150548926545760272430) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 1157536165915082788) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190661) (lf 3408241) (lf 111060741341206) (lf 99516071190661)) (node (lf 12483739828) (lf 9371783744745506291740) (lf 12483739828) (lf 12483739828)) (node (lf 122609439694991) (lf 9298077857433082495048) (lf 122609439694991) (lf 122609439694991)) (node (lf 130307900154029) (lf 1157552660871446598) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10478164982626875818004) (lf 6198808649475800924176) (lf 8560181053094384680996) (lf 10478164982626875818004)) (node (lf 12550758555) (lf 8043699237328807100446) (lf 12550758555) (lf 12550758555)) (node (lf 52232641470487) (lf 88521021014024) (lf 52232641470487) (lf 52232641470487)) (node (lf 136354744402100) (lf 882787994900283400) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 161631296618535) (lf 8043492068447412797464) (lf 8560199070791429079082) (lf 161631296618535)) (node (lf 1515681) (lf 9150512894450206359592) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 1157532866306408468) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 129750291808264) (lf 3178761) (lf 3178761)))) (node (node (node (lf 918828892453732484) (lf 3293509) (lf 7748515297854340235284) (lf 918828892453732484)) (node (lf 34637770743823) (lf 6198817663272125448220) (lf 34637770743823) (lf 34637770743823)) (node (lf 129206509478091) (lf 8043744285419708792884) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040927463) (lf 891803996489564198) (lf 16040927463) (lf 16040927463))) (node (node (lf 1252047977422454807) (lf 3391869) (lf 747682208457998362) (lf 1252047977422454807)) (node (lf 1482917) (lf 6346436652957855711262) (lf 1482917) (lf 1482917)) (node (lf 5436448785) (lf 9372081006510169096264) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 111061479899210) (lf 1957999) (lf 1957999))) (node (node (lf 52231030431771) (lf 7379454313390888255504) (lf 8707908128071660404772) (lf 52231030431771)) (node (lf 16980091067) (lf 9372062969021915398174) (lf 16980091067) (lf 16980091067)) (node (lf 999917878962176150) (lf 141303082745864) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 13872528070709319761976) (lf 945846087204503560) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1035927981128999046) (lf 8855193843688383250456) (lf 8560181070686570725444) (lf 1035927981128999046)) (node (lf 1459212463857246212) (lf 9150404810258172526636) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980353181) (lf 1157516373765963798) (lf 16980353181) (lf 16980353181)) (node (lf 3227927) (lf 7453223274187839537166) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 4630683653) (lf 3473695) (lf 945833994992893966) (lf 4630683653)) (node (lf 1044936279962468516) (lf 9371729699350954491928) (lf 13154304068) (lf 1044936279962468516)) (node (lf 179226167328839) (lf 7379517380278345973806) (lf 179226167328839) (lf 179226167328839)) (node (lf 14966972575) (lf 738678859909857306) (lf 14966972575) (lf 14966972575))) (node (node (lf 783713206245908614) (lf 3359055) (lf 6272631657866327261206) (lf 783713206245908614)) (node (lf 131404458745999) (lf 7379454319987958022172) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 9371909859828724056118) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803241) (lf 1157536166317735978) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84628054252200188107210772) (lf 878294296783290396) (lf 10335731738) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 7600842271570151194654) (lf 1515577) (lf 1515577)) (node (lf 981902380739748034) (lf 9150666037728258162766) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8855513644349823500462) (lf 17248878696) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1319071) (lf 9298059812248247402512) (lf 7453376409769309945894) (lf 1319071)) (node (lf 12819325087) (lf 9371756729744811786280) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 882794047180668942) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708313116862) (lf 1071950177184858120) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 7231817312605183361044) (lf 22541129293829)) (node (lf 128655344107691) (lf 7896044216647034552344) (lf 127556905664586) (lf 128655344107691)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 17248239642) (lf 1826977) (lf 1826977))) (node (node (lf 936845490254913678) (lf 3178857) (lf 7305793441184017317910) (lf 936845490254913678)) (node (lf 11879702701) (lf 8043591149838238384156) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 9298086856935755857978) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1044942876494856260) (lf 1941613) (lf 1941613))) (node (node (lf 120407194837147) (lf 1144046259834699888) (lf 765702104525652004) (lf 120407194837147)) (node (lf 16711622837) (lf 8043618172535514284062) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785941) (lf 9372081032898448162936) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445818464107209818288) (lf 945833992576417800) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 125905424130181) (lf 8043483061248158040088) (lf 11141038118) (lf 125905424130181)) (node (lf 1056825) (lf 7822320299542938452008) (lf 1056825) (lf 1056825)) (node (lf 122610245001371) (lf 17248141326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 111058593857544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11611119761) (lf 3506491) (lf 7231871355800711905300) (lf 11611119761)) (node (lf 11879686309) (lf 8855364980474223640600) (lf 129757942218856) (lf 11879686309)) (node (lf 972891882211819716) (lf 9150666020136072118318) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925315) (lf 1157552658589745188) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283269) (lf 3506545) (lf 8707908120375079010326) (lf 117110136283269)) (node (lf 1482805) (lf 9371846795140289593372) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 9150512912042392404040) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 1157555959406379078) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537361557) (lf 7600761199080276983824) (lf 108862657576996) (lf 10537361557)) (node (lf 4094124077) (lf 8855364983772758523934) (lf 4094124077) (lf 4094124077)) (node (lf 65427317907479) (lf 141298384551944) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147479) (lf 1071939182068416520) (lf 8121147479) (lf 8121147479))) (node (node (lf 96218610196615) (lf 9371657641756916432920) (lf 8560235099588448108586) (lf 96218610196615)) (node (lf 2105505) (lf 9371909852132142661672) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 945844442366623764) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 966664) (lf 3211535) (lf 3211535)))) (node (node (node (lf 43433863553039) (lf 3227975) (lf 108861583835156) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 6862900449926877265948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 981897982156300482) (lf 7822320307239519846454) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040911015) (lf 945847192018108454) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 3506557) (lf 93468823470106) (lf 100615582834823)) (node (lf 1499191) (lf 6862945487022662680606) (lf 1499191) (lf 1499191)) (node (lf 14027448525) (lf 8855392030659290234956) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 1044950573076250706) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 129753378816036) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 7527046293573482151976) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 17247944712) (lf 1777753) (lf 1777753)) (node (lf 1153058409375531192) (lf 90167872618504) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 22542605918217) (lf 6420241640352802766872) (lf 108864805060676) (lf 22542605918217)) (node (lf 125908377215173) (lf 8855337969871575646252) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 1157532866440626198) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 90169483231246) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1613957) (lf 3309861) (lf 127552879132686) (lf 1613957)) (node (lf 32438747504683) (lf 7896017195049270280216) (lf 115462009143366) (lf 32438747504683)) (node (lf 127008023060679) (lf 9150404811357684154414) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056863) (lf 1157532866709061658) (lf 1056863) (lf 1056863))) (node (node (lf 927837191354310790) (lf 3424597) (lf 738672810179985430) (lf 927837191354310790)) (node (lf 8781505959783715651726) (lf 9150341751067296202780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906513101) (lf 9298276005921082507318) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052579048063144) (lf 1157554858015686698) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 972865490711134356) (lf 878294296917508126) (lf 7748380198661611896868) (lf 972865490711134356)) (node (lf 3825639465) (lf 9371729702649489375262) (lf 3825639465) (lf 3825639465)) (node (lf 119861130453186) (lf 9372062995410194464846) (lf 119861130453186) (lf 119861130453186)) (node (lf 1974385) (lf 17248911468) (lf 1974385) (lf 1974385))) (node (node (lf 1351717) (lf 9371873810140984098832) (lf 8707773021182350671910) (lf 1351717)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 51133398278219) (lf 909815644944941070) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 909834881834975240) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134925950981) (lf 3375405) (lf 693635714394570772) (lf 40134925950981)) (node (lf 33538124898341) (lf 7822320290746845429784) (lf 130855440597066) (lf 33538124898341)) (node (lf 57729259986953) (lf 9371864819434403758126) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 1157518573728776228) (lf 1810593) (lf 1810593))) (node (node (lf 46731190542357) (lf 3178861) (lf 8781532967083465801750) (lf 46731190542357)) (node (lf 11879686313) (lf 9371765730346996776988) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 141300398473284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119857371906203) (lf 6198790635077291409424) (lf 7748515306650433257508) (lf 119857371906203)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 14564368581) (lf 141303082745889) (lf 14564368581) (lf 14564368581)) (node (lf 16980582613) (lf 738671705165299720) (lf 16980582613) (lf 16980582613))) (node (node (lf 810742502202318980) (lf 6641539518842936737816) (lf 8707746001783609655338) (lf 810742502202318980)) (node (lf 1564849) (lf 9150485872852442087464) (lf 1564849) (lf 1564849)) (node (lf 999920078253867162) (lf 1157509776561881108) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 1071972167417741320) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13758603397) (lf 3440961) (lf 91269397528596) (lf 13758603397)) (node (lf 130304812884133) (lf 7896161310237346398232) (lf 130857722298476) (lf 130304812884133)) (node (lf 1044953874766045380) (lf 9372062977818008420398) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241477) (lf 90170758971428) (lf 15638241477) (lf 15638241477))) (node (node (lf 954862087250813060) (lf 3424633) (lf 129752439291926) (lf 954862087250813060)) (node (lf 11363464596172608667668) (lf 8043735265026314502172) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8781587041621250719886) (lf 9150548940839411433544) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130307497500845) (lf 17248600134) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12684861589) (lf 6862900443329807499280) (lf 8781559996377811468324) (lf 12684861589)) (node (lf 4094074909) (lf 8043744273325080887326) (lf 4094074909) (lf 4094074909)) (node (lf 119311441748119) (lf 108862456250376) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 1062934181702746120) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127004935774343) (lf 6715371531134182948888) (lf 1044928579958013994) (lf 127004935774343)) (node (lf 1663171) (lf 9298275998224501112872) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 1071945231933227028) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 81373390077966) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1216014783430656015) (lf 3457353) (lf 115458653700116) (lf 1216014783430656015)) (node (lf 97318524477583) (lf 7822131141761518780444) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9150485880549023481910) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1157554857747251238) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782210711) (lf 3408255) (lf 891797396534116378) (lf 118209782210711)) (node (lf 65425170161687) (lf 7822176178857304195102) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432137) (lf 9150666036628746534988) (lf 14027432137) (lf 14027432137)) (node (lf 132507192058031) (lf 1157555960211685458) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122608365592731) (lf 9371729694952907980816) (lf 7231889380094826070054) (lf 122608365592731)) (node (lf 4228341815) (lf 7822203205952626606120) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 2105352) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498287898684) (lf 909818389160312840) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 26940786647049) (lf 6641611576436974796824) (lf 8707809066472044118084) (lf 26940786647049)) (node (lf 117111747289221) (lf 8855355984270085161004) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 1157536164975558678) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 93468018163726) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1597575) (lf 3375389) (lf 7748524301755060109326) (lf 1597575)) (node (lf 128104447402149) (lf 7600842268271616311320) (lf 1044942873609175108) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 9371873825534146887724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070927) (lf 1157554856673509398) (lf 14967070927) (lf 14967070927))) (node (node (lf 96217938927759) (lf 3260747) (lf 129752305074196) (lf 96217938927759)) (node (lf 131403384971431) (lf 9297870667660967264284) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285802504260) (lf 9150512902146787754038) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1621357445551554600) (lf 11141390374) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 963870386017198214) (lf 900827137522073616) (lf 8707908122574102265882) (lf 963870386017198214)) (node (lf 12416639127) (lf 7379472335485979164702) (lf 12416639127) (lf 12416639127)) (node (lf 16174948497) (lf 9372081008709192351820) (lf 16174948497) (lf 16174948497)) (node (lf 140203773485231) (lf 14093918290) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8191210140627843104910) (lf 9371765723749927010320) (lf 93469628776486) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 725164211931660302) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227999) (lf 91267384262664) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 9530425358) (lf 11208351879)) (node (lf 163831125229611) (lf 7822239225953552613400) (lf 13288521798) (lf 163831125229611)) (node (lf 127007486173319) (lf 7527172397661583638574) (lf 127007486173319) (lf 127007486173319)) (node (lf 729121) (lf 1157552657918656538) (lf 729121) (lf 729121))) (node (node (lf 10035244966473436872712) (lf 3375457) (lf 91269531746326) (lf 10035244966473436872712)) (node (lf 3288719377) (lf 9297933718055750565916) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 7896107285733515526202) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960235) (lf 11409825834) (lf 16040960235) (lf 16040960235))) (node (node (lf 50029859676187) (lf 1144021519950659638) (lf 91270471270436) (lf 50029859676187)) (node (lf 8120639513) (lf 7896026205547059920926) (lf 8120639513) (lf 8120639513)) (node (lf 12544200348022960848916) (lf 9372026971011221946454) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 111225898279994892218925104) (lf 1319030) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1315079681179164676) (lf 5829873772398985314328) (lf 8707908129171172032550) (lf 1315079681179164676)) (node (lf 516157) (lf 7379535391378320605224) (lf 516157) (lf 516157)) (node (lf 104575551798932480008470554) (lf 1062938032275816462) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105585) (lf 107760058925064) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740061028098951421956) (lf 3359023) (lf 7305649324896429572116) (lf 9740061028098951421956)) (node (lf 11879686315) (lf 9298059816646293913624) (lf 1062964968700084306) (lf 11879686315)) (node (lf 114912455614661) (lf 9298086850338686091310) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 1157533966891794468) (lf 1712289) (lf 1712289))) (node (node (lf 10182981059645284720644) (lf 3309935) (lf 891795197510860822) (lf 10182981059645284720644)) (node (lf 16174686353) (lf 8855274910680699322396) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717255) (lf 8043699260418551283784) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057873101) (lf 945864784204152902) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 33537051025429) (lf 7895891089861657165840) (lf 107763145932836) (lf 33537051025429)) (node (lf 103916399583387) (lf 8043681222930297585694) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106587159) (lf 141297176444936) (lf 48934106587159) (lf 48934106587159)) (node (lf 138555109966036) (lf 81371779465224) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 1368103) (lf 7600770210677578252312) (lf 7748524317148222898218) (lf 1368103)) (node (lf 1548449) (lf 9371864816135868874792) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 765700457271476244) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 127551268519944) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112161729937540) (lf 3178821) (lf 93468420816916) (lf 112161729937540)) (node (lf 26941189316623) (lf 9372026936926361485336) (lf 26941189316623) (lf 26941189316623)) (node (lf 181425459003467) (lf 7896107282434980642868) (lf 181425459003467) (lf 181425459003467)) (node (lf 1876165) (lf 1157518573862993958) (lf 1876165) (lf 1876165))) (node (node (lf 47832447000599) (lf 3187075) (lf 7231862351899992031258) (lf 47832447000599)) (node (lf 12685058197) (lf 9371927859933582409756) (lf 12685058197) (lf 12685058197)) (node (lf 7583965263) (lf 9372026963314640552008) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1157554860163170378) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 52228882915351) (lf 8855148803294062952464) (lf 8781596025174830497828) (lf 52228882915351)) (node (lf 12685107381) (lf 9371927861033094037534) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 127554154201096) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872528070710259417144) (lf 882795691481792520) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 819750800968704134) (lf 7822176175558769311768) (lf 130853293113386) (lf 819750800968704134)) (node (lf 11953868503918762827780) (lf 9297942734051098345516) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14832803997) (lf 1157509776696098838) (lf 14832803997) (lf 14832803997)) (node (lf 3277077) (lf 84671925010446) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 111060204470286) (lf 2483101701)) (node (lf 828759099802173604) (lf 8855220865286147522584) (lf 129755526299716) (lf 828759099802173604)) (node (lf 1468220762757857351) (lf 9372026947921477763116) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 141297311465494) (lf 17114587351) (lf 17114587351))) (node (node (lf 113810124955783) (lf 3391821) (lf 6272586621870053474326) (lf 113810124955783)) (node (lf 105015105872015) (lf 6641584557038233780252) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 8855401025763917086774) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789388489) (lf 891806195512819754) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 31337759301653) (lf 878300893584719896) (lf 129752707727386) (lf 31337759301653)) (node (lf 12282290327) (lf 9371720695450234617886) (lf 12282290327) (lf 12282290327)) (node (lf 6107619411) (lf 9298122896727891165262) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 127554154315880) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 270365) (lf 7896107262643771342864) (lf 8707745999584586399782) (lf 270365)) (node (lf 8523341855) (lf 7896017203845363302440) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 1157516373229092878) (lf 14564368585) (lf 14564368585)) (node (lf 140754603065566) (lf 945849385739436040) (lf 140754603065566) (lf 140754603065566)))) (node (node (node (lf 13356032135) (lf 3506473) (lf 6051225691885624573972) (lf 13356032135)) (node (lf 129205167055019) (lf 9371765728147973521432) (lf 8707908148962381332554) (lf 129205167055019)) (node (lf 8486430125394151096454) (lf 8043681231726390607918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827033) (lf 88521021767706) (lf 1827033) (lf 1827033))) (node (node (lf 11879456911) (lf 3490145) (lf 8781415873493153955862) (lf 11879456911)) (node (lf 3288670225) (lf 8855220867485170778140) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330887) (lf 9371864826031473524794) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040943787) (lf 909834887673495620) (lf 16040943787) (lf 16040943787))) (node (node (lf 1270064574955225115) (lf 1144026468625399884) (lf 7748398213060121411620) (lf 1270064574955225115)) (node (lf 16711622839) (lf 7527109338470707314718) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530389) (lf 9372081016405773746266) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074417) (lf 738668406630367240) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 125905692598437) (lf 7379400274593406222360) (lf 1062940779444273190) (lf 125905692598437)) (node (lf 499761) (lf 9371783751342576058408) (lf 499761) (lf 499761)) (node (lf 121510733373595) (lf 88520216461326) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 945866977925742600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10537279621) (lf 3522871) (lf 738671710668357652) (lf 10537279621)) (node (lf 12684992683) (lf 7822347312344609701912) (lf 14093828178) (lf 12684992683)) (node (lf 128107668906183) (lf 9371909855430677545006) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 945846092506480676) (lf 1876163) (lf 1876163))) (node (node (lf 117108257235077) (lf 3441009) (lf 8560235088593331830806) (lf 117108257235077)) (node (lf 1491124) (lf 7896107269240841109532) (lf 1491124) (lf 1491124)) (node (lf 131405532717199) (lf 9371864833728054919240) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 1062958374515998790) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85837127663781805736280084) (lf 6420169578360718196752) (lf 8707755005684329529380) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 9371864810638310735902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65426781003847) (lf 90170758299656) (lf 65426781003847) (lf 65426781003847)) (node (lf 138553767657652) (lf 945838390622994440) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 161631833489447) (lf 8855148807692109463576) (lf 8707773023381373927466) (lf 161631833489447)) (node (lf 2105529) (lf 9371873823335123632168) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 891801246838079508) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 15838576648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171471) (lf 3342661) (lf 882786898744475668) (lf 1171471)) (node (lf 61026049810447) (lf 6346391615862070296604) (lf 61026049810447) (lf 61026049810447)) (node (lf 129207314784459) (lf 9372026952319524274228) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638257863) (lf 1157533967026012198) (lf 15638257863) (lf 15638257863))) (node (node (lf 1252047979033067543) (lf 3416479) (lf 91269800181786) (lf 1252047979033067543)) (node (lf 1482901) (lf 6420223629252828135454) (lf 1482901) (lf 1482901)) (node (lf 7583965257) (lf 8855365009061525962828) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 141300801126474) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 34636696838159) (lf 7895963147455695224848) (lf 1044925281423130660) (lf 34636696838159)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 972895731106496662) (lf 130852689133576) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712016089) (lf 1044925280483049480) (lf 16712016089) (lf 16712016089))) (node (node (lf 1035927981531652230) (lf 9150341748868272947224) (lf 8707755023276515573828) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 765700457405693974) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7748371179367729233934) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 4630814725) (lf 3178789) (lf 115458251046926) (lf 4630814725)) (node (lf 1044936280432255142) (lf 6715425574329711493144) (lf 111063962566726) (lf 1044936280432255142)) (node (lf 118211393167559) (lf 7600878309163263246382) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587295) (lf 1157515274522755098) (lf 17114587295) (lf 17114587295))) (node (node (lf 927828394321764486) (lf 3162451) (lf 7231862349700968775702) (lf 927828394321764486)) (node (lf 7010555477762724118670) (lf 7600815248872875294748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738507) (lf 9371927874227233570870) (lf 14832738507) (lf 14832738507)) (node (lf 132506789159081) (lf 945849391041364010) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 84628054252200188107210760) (lf 878304192388087836) (lf 6272640672762163413028) (lf 84628054252200188107210760)) (node (lf 3825655861) (lf 7895990176750040891422) (lf 3825655861) (lf 3825655861)) (node (lf 981902380739748034) (lf 9298239990318203011150) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372026984762365821102) (lf 1071986464491683948) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1319069) (lf 9298077826646756917264) (lf 891803993603883046) (lf 1319069)) (node (lf 17114325179) (lf 7379517376979811090472) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 1157532865903755278) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 93466407550984) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338245) (lf 3260715) (lf 7305604288900155785236) (lf 40133315338245)) (node (lf 128655344124075) (lf 8043618169236979400728) (lf 1062960570653573194) (lf 128655344124075)) (node (lf 44535120453701) (lf 7600977388355065577518) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 747687708901818404) (lf 1810649) (lf 1810649))) (node (node (lf 1220629) (lf 3211625) (lf 7748515298953851863062) (lf 1220629)) (node (lf 11879702697) (lf 7379517370382741323804) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929432590) (lf 8043735281518988918842) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 1157552660737228868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 120409073885339) (lf 1144052856904466556) (lf 93469494558756) (lf 120409073885339)) (node (lf 12416524441) (lf 8855274911780210950174) (lf 12416524441) (lf 12416524441)) (node (lf 14295916741) (lf 17247248392) (lf 14295916741) (lf 14295916741)) (node (lf 9445818464106941382832) (lf 1071934784021839880) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 99517413499013) (lf 6198817661073102192664) (lf 7453367404769078444074) (lf 99517413499013)) (node (lf 96718788214909369626001440) (lf 7896107275837910876200) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 725162013311025172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 13556596744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13758603409) (lf 3350935) (lf 7453232284685629177876) (lf 13758603409)) (node (lf 130304007577765) (lf 9150512885654113337368) (lf 1071984262582747240) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 9298239972726016966702) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128658297356482) (lf 1157554857613033508) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 810733705035423876) (lf 3252619) (lf 1044917584841736214) (lf 810733705035423876)) (node (lf 11363464596172608667668) (lf 8043699236229295472668) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131406606491791) (lf 9371873840927309676616) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057627309) (lf 108862456643654) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 103914386186389) (lf 8043483056850111528976) (lf 7748542328248197529636) (lf 103914386186389)) (node (lf 4094124061) (lf 9150512888952648220702) (lf 4094124061) (lf 4094124061)) (node (lf 65426780905495) (lf 93469293232136) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 82471291109384) (lf 8121147447) (lf 8121147447))) (node (node (lf 127005338443943) (lf 6346436649659320827928) (lf 8707809052178392956970) (lf 127005338443943)) (node (lf 9445588753034933305504) (lf 9150666016837537234984) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 1044923634168954900) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 6051198666989325418510) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43433863667727) (lf 3260743) (lf 909808496508747796) (lf 43433863667727)) (node (lf 97318524510375) (lf 7379409283991684235292) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053955576194228418) (lf 7896107283534492270646) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 15503777959) (lf 1157540564095877158) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879239) (lf 3539325) (lf 882790197279359002) (lf 118207768879239)) (node (lf 31339772698647) (lf 7379454321087469649950) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448521) (lf 8855401037858544992332) (lf 14027448521) (lf 14027448521)) (node (lf 1648379043718479918) (lf 1157552661676752978) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 86441664369572614550765582) (lf 7600842263873569800208) (lf 1071946879187402788) (lf 86441664369572614550765582)) (node (lf 16980091053) (lf 6641611585233067819048) (lf 16980091053) (lf 16980091053)) (node (lf 5973401685) (lf 270344) (lf 5973401685) (lf 5973401685)) (node (lf 1711438235534458972) (lf 11006148616) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 57727112241189) (lf 7379472332187444281368) (lf 8707773037675025088580) (lf 57727112241189)) (node (lf 117111478853765) (lf 9150485875051465343020) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 891801246972297238) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 747675611388231694) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 11074183301) (lf 3326245) (lf 1062927585304739854) (lf 11074183301)) (node (lf 1342104577880981547) (lf 6863008534118911098904) (lf 8707908146763358076998) (lf 1342104577880981547)) (node (lf 118210990497927) (lf 9371765740242601426990) (lf 118210990497927) (lf 118210990497927)) (node (lf 761945) (lf 891801247240732698) (lf 761945) (lf 761945))) (node (node (lf 1187857) (lf 3539285) (lf 90170020102166) (lf 1187857)) (node (lf 8781505959783715618958) (lf 9371702679952213475356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 9372062982216054931510) (lf 14832738501) (lf 14832738501)) (node (lf 8855486620552901755048) (lf 1071950180607967274) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 972878685320454294) (lf 878304192522305566) (lf 8560036937906308562980) (lf 972878685320454294)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 130852689199214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29140078370853) (lf 9372026932528314974224) (lf 909818392113397798) (lf 29140078370853)) (node (lf 12819226783) (lf 8043600163634562908200) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278171) (lf 1157536164438687758) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056881) (lf 945863679390810120) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 84672327663636) (lf 22541666230281)) (node (lf 59926403964965) (lf 7896107267041817853976) (lf 13556957258) (lf 59926403964965)) (node (lf 57729259970569) (lf 7896134300734210031662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 882795697723179044) (lf 1777873) (lf 1777873))) (node (node (lf 29138736029701) (lf 3244397) (lf 882787998256103446) (lf 29138736029701)) (node (lf 11879686289) (lf 7379535384781250838556) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967751) (lf 9371927876426256826426) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600868428) (lf 13154656324) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 981886983952629915) (lf 6420151563962208682000) (lf 8560172045895129923620) (lf 981886983952629915)) (node (lf 33539064422427) (lf 7527172388865490616350) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832804037) (lf 1319041) (lf 14832804037) (lf 14832804037)) (node (lf 16980582581) (lf 765693303332175880) (lf 16980582581) (lf 16980582581))) (node (node (lf 1026919682631073957) (lf 6715326495137909162008) (lf 8781532978078582079530) (lf 1026919682631073957)) (node (lf 1564833) (lf 9298059825442386935848) (lf 1564833) (lf 1564833)) (node (lf 999920078253801626) (lf 738678859507204116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 115456640434184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758734469) (lf 3473729) (lf 7231889370199221420052) (lf 13758734469)) (node (lf 15906218149) (lf 8043744270026546003992) (lf 15838658668) (lf 15906218149)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 141298250989604) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248516) (lf 3449251) (lf 1071939182606008342) (lf 954862087519248516)) (node (lf 12416622757) (lf 8043744272225569259548) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125297806) (lf 9298122893429356281928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 945866983227408458) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14832345237) (lf 7379409277394614468624) (lf 909817292601770020) (lf 14832345237)) (node (lf 8389107765) (lf 8855401012569777553438) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 141300532297736) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 84670314397704) (lf 8523800663) (lf 8523800663))) (node (node (lf 100617059360903) (lf 6862945483724127797272) (lf 127554758180906) (lf 100617059360903)) (node (lf 1728707) (lf 9372062974519473537064) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 88520619114516) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7748308128972945932302) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1216014783430770703) (lf 3490121) (lf 8707908119275567382548) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 7895918118056491204636) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 9371846809433940754486) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 1071947981584711718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782145159) (lf 3441023) (lf 108861986488346) (lf 118209782145159)) (node (lf 65424633159703) (lf 7895963155152276619294) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 9298239989218691383372) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735759) (lf 115459526410322) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 105014031999119) (lf 7379508356586416799760) (lf 7453250308979743342630) (lf 105014031999119)) (node (lf 4228341807) (lf 7895990182247599030312) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 725160913396727822) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498287898684) (lf 945847186716147720) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 57727112224777) (lf 6715398552731947221016) (lf 945863681806843972) (lf 57727112224777)) (node (lf 125908377182341) (lf 9371864818334892130348) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523604047) (lf 945844442500841494) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 7748515294555805351950) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p42376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3a99ac19923d7165c08f518185be4cd40d5851b0a3a26dc2c387d58332047a30ec393069d15262e6812905ee05140b280e1006600d40518193013e0034008800f0016018c03282390c3a087c41987af0faa1fac03f80ed01d60bd42a483d907b60f741ef91810b4612ac8f551819c9644ea2a4c5450be6166c00491810a92168c255851d059e4cd488e802f22954cd6175907ca303124c167907105d6451a2a4c5491c9746041674549a236392c01785492291460617590788c3b11f42cd812300de0034008800f00164ce41ec849300124cd430e85a3230207940f181dd05a62bbc830c195072a060230ed17f225a41840f2861ca66b166c0068011001e002c99a933b0b46460401793490956472a9a4c07f08ca4cfe3ea88e9110546061ec9053267e460299dc64d22fe44b483082eb059e07640e1533587b2166c99a85a307b2195c33588a0a6733a2c8be912920be0bac16792c501ae0c148955335a25a188c8db532987b20f7c8dc532780fe4c7e3618874a63749ac44151d78ce6195a8e7c6af0cad46f61b29348a257164c08f46c391ae1f5a35fc3290625188e33586568c3b0bac16745a587ba1ac423d42f7806a00cc0b2861d0d7e051404f82f700ea188c361854d8b4a11a419e88830f5e1fac07582f505a5151e2a685470c551b0e2cd85a30d85418e29d851a914344bc99f90428d8700d4019861d013e003c005806311421b0a45ec7af11061192450c24b22f51b0e00891c1001a1b0a413c03100111b0e1ec91d9267e419a311c1450022003c005806300ca188c12591450926457a311d1d10926470230ec2ff104d15661ef933e85ef00d40b2934f2676166c01a803302ca4c6c17f86bf028a027c0068011001e002c17b91bd0956168c03180650ab2092c12991728ab318741ed855923811876895825f2391156625091d7267e418a17bc03526520bdc1b286bf02ca003c0068193014200d4019931b239e051404f800b26710bde99d85cd001e00340c980a10d7e00d401981652636473c17d82f7028a4d2431181530f96202440688a10f821f1442d8891266a00d40b2934f0f3e189430e80350066059498d82ff0146027c008800f00164d4499387ab117a1b0c8de8559263e03b22acc4ab0b4615629a8c46109094d3e03f87d70f6620940e651bd80c601948de824b04a64504249915a88570f6c215533b806a059499d803500664c6c990c2f526414d363cc85ff0f194cee99d8130a6971e643c64623900e216431153498f3617641db815310b64d1e4778808a68b1e7c3929343876e2344469885ea39f0d84120883f10861f043e2885b101a188e3119334a37b46f412f8499225946f68e7849323794d0612f81c4a67f14e428d45a5826220143db888708d115262a885490b4a18ac45188fb114d4ce699c8064a67b0f64225842aa6774acc400533988fa1b1299bc24b00c5209e07587ef0f6e209c0e7533585ee0bec1db53338cd2195a998c8fb11294cbe47388bc8d7f1afc01a932d84d24cae95993239066088a35fc03500660594134931b05f60bdc0a280a10326027c006800f001608e41b0932302a6202440687c10f8a216c42183b704861e6c3cf806d08fa1afc994c8bd0f564c9e41081cca64b0bcc0e2532382ca00cc01a826926360bd42e681cd10461ebc400813126430cf4169531f8fde1edc41381cca63b212442587c10f86216c40583b70c47188c0a9531b839603ac4139319918a1fba98bc7a70f461e8468f86f11a2d4bbe9778410a62b229443c5313a57211a2988d303044d1ec63d88000a61f09a4113530d8f4e1e8441988390f5e1eec4118889039a11a413284a50e2d4c2e0e69309834e4c1e95f882090074adc40152e78f4e1e9497347bf8f7e20ea982c7bf10dd4c0e41c930180024bfe3dd87b8a5fb4a6c20852fb8f7e20aa97cc82b082a4bde3df887aa5eb23a43ea52f38aca00b408452f18f4e1e9434d869d086a07c420881cd25df21e44528828a5db007c00452eb887a35d2974c7a70f4a1a043418c98a5cf1a043418d22910b235c44252e5802e06a2971c835034a1ecc40d52e18f7e207a96fc6670cad4b761ee801d0926102296dc1a925b34afc4184897a52e225a96bc2392503000494081a8a5ab035400452d38dea1bc464252d183e21a12967c1f7034d4b3613981d0a5973c842548ed8a59310e420852c7803a0022962c01f01bd4b0e32587a70f4a1914320866f08aa1a92960c5370e8d4afe4738816a57b1e943d1853b0e8d4aee23392b98002221495bc8d70f614ad60b0806aa56749ac0e652b18eca3172957c75d1a394ab600b81a4a51b1e943d182ed0e912f9e3d387a3251a2f9a955c8392553229444452a780520022952c26b24dd2f5e3d387a50f422f7c5eb86f117054a8e3d78823251f4a3c16952a189524a7e234929d882a4a6e93b8882a533119c1f68881252f239c43352958a6e1022949c23904454a462898746a51f0bd40e8528d8f4e1e8c35d86bd18ad2f9e5f386b717c94a2e17f81cea5130094004528783ea4a160d3928380024a0640b88e70f5149fe24183eca4fb07449368226a4f71e943d18748a4f30b2c3a4527791d221ca93ac8d7106949ce32a92718aca1472937d26303a249b6419926b91d2208a934c4a90829499e705826b1be149963d387a1050e1c4a931c26b044d) (ReplayFast.packedGroup 6 0x4e6c0b085e70bd617b49c989c513a626e41b18892a7370bbc9c153998b9e1aec4225395883600c29c9c371057a06ac030936d04324e463488408a707003c008800d0326028c0508035006600dc091816504aa2c1c0c089c3136e269c00589bd27064e449ca8351078a0dd41bc89b913a6224c4e2939726c6411410c83f127254e5e1f7936320894e560cb816107ae17ac2f682bd138a274c4dc835f11254e460b28033001e004400681930146028401a8037024609545838181134e05749c853938d321d42449c5d50d7a21161218487108a22c4449539183260284019816504aa003c008800d014600d401b8123160e06044de9383134e065c4e189b701c2002c1eb82bd058a0adc4dc89cf05ee01d44e39387a722065c0af9386a7231e7c1ad800f0bde184c30689d513960e34378938f01d61fac3d78801025a0874120878b271220f29c7c3170eca4e361db934b271721649c4c8fb11f14e1e27b8649270b163c06e5383801a003c3cb87a10f461e944ea89d313a20d7c19082dd10921f0442d83b707060e2409680eb10024aae47487ea9ccb1e5c3d087a30f4a27544e989d1071a145e1af832126e506060078011001a064c05180a1006a00cc01b812302ca095458380e100de06540c0818307360e7c1d18e6525560dec1dc862d0c5e18c430586110c2a2cfc0b0937926f61e649be8b4b26fe145c4ec807513c94dfe50180751475145e06983bd001e0bcc10782190d1a1a440f78007005e145c22a92dd26fd4e063ad876514c54dfe8b585a322c14df61a9831726e54dee50a807514b54de64ff807514494dde1ec8009104e4dd610b802f08b5209e10383d90896209a5a5c9fd00ea286a59fc9ab00ea26c2583c0e100de066408d87d50aea18bc32085930b2e16642c6818315ee2d145a18b4914ee1e740648b21064209b442085cf0ba22cfc5a5837907ae0dec0308b0706b64dce16e83b7109223bc42d48418f3a14a444d87c11152236c31585550ed109b615e82b7160e0bdc1ad82dd1092212c3e087c310b621041db826d04814dc62ca8774a6df002c06b536d9c8638fc1eb536b8cba101a9b4c283046d4d9e33b8656a6cb0c2c16953638cd207129b0c36905a14c761ae931ca6bf098c2509044a6bb398473183d6a6b706643ea864107ad4d6634c8746a6af0b74405935591be212a98ec37d05af4c7416b535386da1d3a9a7c6590cad4ce61b782bd07ad4ca633281c4a647199433584a2a5570efc0378183073e18bc30586150faa283403a8a52a3d706540c050538b1e13f41f7845c9ccb0efc0378183072a0e7c31786150faa392e51980751401371657a833713812bbe40783b70f8e2182443cdc31b8a0f5a41bc9f1266a2efa3f7c195033226da3dbce651cce0f5a2a6c7ef0f6e21dc20942f796264cd44dd425585ee05140b28033013e002c12a806300ca091c127824b08fa0034008800f0a9a0bd407587eb0f5e220c443883708ce166c2d18aef2096411457dc3df0a6e146a577d1470ab245aa443c493228d20de88d8e4d1c924d4a2a6c2d3059e0d248288e611cc62bba2a4c7af264509562a482f7028a0594019806f15f609542a6812301c200cc01a809f001e002c41b82f501d61fac3d788011066220c098833d05a247ac194823906de088c88b8e3b1c7a0c2c0c08e4b07ad20de04f800b05a60cf409888050f6e20dc44391eb067a003c11c821f226d2bbe17083d684ab2bec2a482f7028a0594019806f04aa153603a854c84ab0384019809f001a002c57782f501d61fac3d788011066220c098833d05a20ca417282eb23d608e412a822320a60c2c45e4aef824600d404f800d00160b4c167833d20c20bac16f8131100a1edc41b888715de47ae036918188fa119a577c367067a08e412a81ab043e2bbc1c988bca0af0bbc1684e4b856a0af45774afb9c96152417b814502ca048c0708033006a027c0378011001e002c031806504724604894913b1c7e44641ee800920ae088c03a934f061607640c08b0108d62bea8c0c00f09264582895c3f10cad415e41988370f5e1edc3f5880501d64c840984e4b8a920bdc0a2816500de048c0708037006600d404f800d0022002c031806504b60954725905705ea03ac3f587af100204c419e82d106520bac6e690551b9647aa450c5930fa9152689585a30a9201d4094859b05ee05140b2812300de22826e4c2eb01ad22f66e38dc907ad2286070809f001a0044007800b00c6019411c847d117a247499c93291141247623292ab044922f604f800b00ca11f403180e1006600d4006891d05ea03ac45e87ea923b0b4c1679061035624748c05353860a47aa895c54902520bdc0a281650066027c008800f0016018c032823922564d3c17a80eb0fd61ebc4199353044a44a29a9c493044a44b29a7c26505a60da49a791292276446413784992286098c33a82bd03d14d3e13284930942446c896826304de0af48ae92c58cea07a2895c145013e002c031823900ca04a417b81650246038401b8033006a01bc0068011001e096c12a8e4b05ea03ac3f587af1066415c1129338a0af0f64249800922560ca417590571ba637448f5c30b07ad44ae335849303864d3c0ec832b01ae4b14738912a9c970b4c1678e4b20c20bac0d582df09262bdc4db8dcb23d54d4633a8656a69f124c83c533b85da)) (q (ReplayFast.packedGroup 6 0x185c08e878d0a1604cc0658847123215dc5cf8b9d0fd62e6a48ccbab175a1fac5d4484797222e343f58b8e8a1700d43c68181006e02840c9800d0282142c5c48a9506ba211c0a5478d8f321e745ef450b830200d405080a3032601bc006800f0016142c3c6884702962a645478a91153a24562bc8274908f0034007880910161f043e1885b10960edc16e8b9507122e1a3c6c3a7108e245454f8a99151e2a4454e80090eb615e41ad8a8b04520a5c14e802f0dda116c3c6867b11fe1dac44ec7c311b9211e1ae8b9117262e3c2e68579108b0534400c62b101223bc454450b8326142c400835d26ae052a400ca9700ea2a32285cb7700ea2e2a12ac19501c2046c3ea85750c5e164c2cb85990b1a060c0c4837b072a0e6c1cf83a30a1604d40648801108a09543cc879d19d5095642385c704aa319c9be8c76908f31a49be8c78908b33646328c750f3a4df2400ccab0f3a32946538ca90fd7171c12a450b86f6142c5d38bbd172e2a541ab879d0636148e577814a8a17037c1de837b0a162aac48c8ab715aa2b3c5698abf0eba1e6418d852303562a8c1aa821d076e090442d88ef107d148e10c936b2289142e1de837b0a16052c40487c110b60bcc10782190ce207bc003802f26d644e48a28e410aae0edc66e831b18ed142e1d68357194a329c65585d310810bf62e285e10bce27344e482558be2142a0c0c1930146028401a8033006e059412a818100de038409183bb23d60bf44db833913a2003c0068331137a0cac4df879d0aee04b440087af0fd603b42bc83150a4609d241ec3ef00cd15de1be937c8a47064c05180a1006a00cc01b816504aa060403780e102460eec8f582fd136e0ce44e88331137a270c4d38315001a0044005835b06a626e46e2812d00c220044e287af0fd603b42bc85231392173c420452392120f2c1dd806f0b1e00241d289bb00ea271c27b841b272a082c22d43a58452075414b42fd879a0c54070800d0022003c1998337065a0cec5368af715e62bc45818597023a032c57e857d04ea0d6c1a98aed025a01844008af90f5e173c3f5884101d909d63ce82dd10921f0442d88db076e0bf43b4418184aa05940918037006600d405080a303260034008800f00162c1c0c089a7121226dc4e1819727060ee41de83c10a4609d40b085e70bd617b44e489c513a615dc0d589b906c60e922bbd04504320ec632d8408874b173c9cc89cf0a061a5c39c86b5108909d604f82750016003c0088033006e00340c980a3014200d4091816504aa2c1c0c089a7136e4e0c1de85230aee019a13ac1650066003c008800d0326028c0508035006e048c12a8b070302002c4d389b727060ef429185771372034c4e4837b13862424070806f09fa00241d8889d138e106c9ca81c703ba07640ea82f726520cf410e83a50482184c41e84e10f961bb44238274a653003400889c1025a0e5c40089d50f5e1e643f580ed0bf64ca49c3c4fd09b61384249846d08ae1a5c389489d877a0dec4e1819300ea0bdc1cc83a103aa26fc4ea82170cf61a5c34c89cf13a21bbc18d93448763003c008800d0326028c0508035006600dc091816504aa2c1c0c08909134e148c0059383001226dc1de85771372034c4e489c301c201bc1d88355138204b41c88397072620044df89d505ee1ebc03a87eb138e03b420d87650bf62274994c607139a171c285489d89fa136c24982f3228915de069816513862424070806f0356083c10c868d0d2201842048009005e075417b8075138e13dc22a862f09b61384293c6ad0cad148e9c183b902ca00cc0078011001a064c05180a1006a00dc0918255160e06044d38197137a148c0b085c50bc2179c2f585ed139a149c4e44523801e004400681930146028401a8033006e048c0b28255160e06044e180e1270626f49ce82f700ea271c27b83c1077a269c4db800b0a4626e42bb9387139d15de34b821926521ce2293c9c513a64e843cd877b11e223cc3e187c5113a224429385a30909148e0b280330302003c008800d0326028c0508035006e048c12a8b07272627244e180e127064e7417b8075138e13dc1e089a7032e057c03089c50b9e4e849d1833d274a27541d2879905ea03ac3f587af100204bc2fa850b1396162430686488a1715dc285862b0a464ea645493a791de226a9d2c4f707820dec1ce8613137e19249be85950f3a27429d1c37b138204b41c88397100226fc4ea87af062e1e643f583b701da21842bb85fb115f1f1c457862aa73b0e4c9ce89c0a743173c9c1837b0302003c008800d0326028c0508035006600dc091816504aa2c1c1d88353138204b41c88397100226fc4ea87af0fd603b42bb85fb0eca4e7e31588a70f9623e43c45393a7060f040b28033001e004400681930146028401a8037024609545838181134e065c4e189b712120384037800b0bce163c0049393067a4e7417b8075138e13dc9ca864903b2184c1d2539d86f60e641d089bf13aa4e6e3cc937ca727003c008800d0326028c0508035006600dc091816504aa2c1c0c089c30b1e4e0c4db80e100de27040968391072e0e4c40089bf13aa0bdc3d780750fd6271c07684f708364e543b2845b08aa081c29c91530aa245a29c1c1650066003c008800d0326028c0508035006e048c12a8b070302269c0cb89c3136e2424005938306e2) (q (ReplayFast.packedGroup 6 0x28e627b8181001a004481a800f205e0ef4070806f0016163c9bb483b8e3e1bda17cc83b25ee1042106c00b03020034007854701ae40bc03683bd002240d41ec866b01c200cc03782f908124b7427e820d26ed0be600680a10066151c03681810016035c6dd858f04820e4c1cc82cc84b703a4512424187820dec0c98b3f16960d740a588090f82216c1db8321108e2b3a036c54702fa060401b80330142064c037800d0022003c005806d138626bc038816f02e201cc5018a3b056e096c12089f70356385c5a04241856e0d840a58807101220343e587c10f8a23e442d88430482086c14b829d03a61bb43878a2114921e649a582f9076d096e06b8db9205e36f481a866b07ae096c0e2406d8a8e060404f800d0022003c0058a3900da36e46de8a8e93ff13dc569864885e326fc03889fe841b40e41ec85890892146481b8a8b207501b604f80d9041a385c70e81ab07de01b2106c09f168201b42c784fd07de439c22e8e1b05e208341eb4b418356385499c4a3981ae36e48178dbd00c60af412d83d68a8f05f40c080e10022003c005819902361f542c985971472151c589c34b02752a461c9813a8a8f0ef42a382eb01bd28e6070800b0faa164c32081990236027c54780de90a3214403a8073162521465a080711851151e87383d904324dac873450b841e086433881ee84ab0f64203417d8302038401b8033006a0284051819300de0034008800f0016065412a817d062a0eec8f581890bde182c30886150c2e142c099854713c227cc4f589e913be1e641c18851065e0ca44f789db0eb227e61a98789111b4e2c1db485193e61e644f487eb13ce0e0c4ee87650aee1e244ed88f9066a034c3e589ef20de229c2bc83ef0c5617244f145478c620f3c1e583bb032601bc198832b06721e3448c8547111a2144004488d8c6218bc1ec83db08a921460ea8031053e0a5c21086af046a1c4434b8739049a084a2a3c19316964de42bb8e4a8a17038403781950776062430b86110c1617bc0c9850b135227cc4f589e90f3217342a3814c8a17038403781950776062430b86150c1618c431791eb07960c540c9809f06620cac285885112221e3403183a5001121461e583bb0282018c1d28229052e082c548450b83264dec59f8b4b26f20d741c482d682fb09540708037006600d4037800b0a160e6c1cf817d13c2242c4ec807513ca185427b8aa300121384962803082fb214428583a3073e0e6c1ca83c1077a0dec12a819501c200dc01980a10146064c037800d0022003c005817d0c2a060c09a89f91492280c510878d14821e642fa8159111a19242ba8a39148a1d6c18d878911f21f2c46c8768947316442c58a3d0fd628fa446c5f50f3213e427a8a4314721bc42e4878b11f21f2c44688cb090e1c9435d867b13ee2bf60d5821893f313dc55184db09c20f74356800908f24e540ee87130d2e1ce4248845682fb142c1d1839f07360f041de82550302038401b803300de0044007800b26f24dfc9bd89f90c5e18c4308817d108e4e04578d0f726ee43a24fcc03304aa142c1cf800f001a064c05083951c960e6c9bc83a326f61e642bb8b4b006e4dfc42883c1032a058c070809f00de0044005818315e216242ca858f27022bbc23e815500c2413c83789f9046206cc22492dd20ca41cc83b821d09564d22578d37b26f2027c4238a99159e13f43ad8aef82aa413c0d580669533056432448518a160e541bd8255030200cc01a8193001a2a644d4885113bd2a6628583a3073e0e541bd8255030200dc01980a1032601bc0068a9915f22bc430a8aee95e30e8c1cf839b072a0ef41bd8af095f326bc518885186ae052c40387cb10a20d02577c09f00162a8c5774af183264de49bf937b1c962cfc3cc8357029620243e0885b076e0c6c567869905da0862567ca5700ea284254cc50b07460e7c1cd839504aa00dc01980a1032601bc006800f15321e3430a8ace8f1b1e345244acf81c20654567818295df13dc26d8065270e124c346845695a7112426d4acf801613dc04f8141156e2a8c26d4ab788d60192551c3db0836002254fc4db09c21ab43894a9d89ee116c20c81ef042d2a660c993791c962cfc5a58a97862e4c72285c255032a038401b8033006a028c0c9809f00de0034008800b23d6062431786310c66182c30886150c2e142c09982d106e20f5c54b89e113e627ac4f489e50f321fac03a89e713b2034c15a806707de41c254bc37107ae038415b937f05a60c4c0ec8209152300241ed845a8a17038403781950312185c308860b0bde09540c08033006a028c0c9800d0022142c54889a913e627ac4f487990b9a1fac0a689e710121f04454862b0af21d044f74a9180160384285809f00de06540c48633151f4ce40314a8b8aa212ac52849f993ea01d44fc450b84aa0604019803501460034005850a92331e643ce8a688b531f24459450b81c201bc0ca81890c2e184430585ef0326142c4ed89a913e627ac4f4835d02961e642e68547900e20243e587c1114622a42a385a88a1701bc0ca81890c1618cc8f5809f0a1605023c6c7990f19211e34c87748f1b288450c85771461142e0ca8063057a0da41eb4255832a06040708037006a0284051819300de0034008800f0016095418a83bb07960ccc19b832d067647ac0c485ef0c5e18c430586110c2a) (ReplayFast.packedGroup 6 0x28343f58a0886b715e4190879d0c2628543ac87b3140226ec15e82c513ea283c1ad83b710b2216c42e87cb0f821f0c47c883f11ba4d2c121876b8e3e1daa3d9c3210f3a27e22e2c7a5108d0bde005800f0022003405180a1006a00cc01b817d00da08140c0819300de24244de82f704ca0adc9ce8925137e171417e89d08b8b01b40cb817d006602840c9800d001e1e7419085770b8a270403f836b0fae0f5c3d987a30fda274c076835f1229249615b81d3052e0a7c10b866d0d5e2d2a2e2c3210f3a065c2bb89c106d60f5c3d087a30f4e27544e989cf07121d6c1af86ef111a4d3217ec1970f4a1a641eb82190cd20dd40e242f7937a03840c9806f05b60bdc2e282fd0aea16242ca858f139627444e4879d06421fac42089cd0b9e2a2c4e242fd937a399427b8909032e24944e589b1108e27443ce82fc9363242449289cb137e26c44e8875d104f13dc551845b08aa209c82749b189ee1a6422d841b08322a740f78845857a4d8c10a45c5a70a065c4de8e65108a27443ce84f7121224944e585c505fb26c417e864893630c843ce85ef0c2627543ac838d136226ec4fc89c09377065c1b5839107ad26c61c683210f3a0af416289b9139e0d6c378938c924b13dc0cb860d082e192422d84550bce17ac9c845c5937a065c732884513a21e7419084f701c2272c2bc8925139221043f585c5171e2732492c9d1137e272c3ae83850f3a13dc4de81970bce19242f7861313aa249415e82c51372273c1ad86f1271d24960aa8af0908b13dc2ca869908ba150406e4205832e03840c9811b0faa4cd406480cb0aea18bc31b85990b1a08140388845056e0b441b5839326b521160c98851185630b44928c1318660c843ce88410fd6173c6178c2708d60554136c5190b75081607087d50b1a16640cb811b0196032499a8145168a2d0c5838b211692055c190879d04da1fac9ad8b4706f604dc596835326e501b60be8181006e00cc01a80a1032600340368315040a26c44f08af7152a0ccc19d816f171221145de49b1862a0cc419b83391432270c4d789df14890816036831502fa06040708033006a02840c9800d040a0b5c4db89a900e205bc03989d913ca26ac291835d13b60ca458949ab89ee0f3c1e587990f3a1e7c4f989ef13da1c3c1d2c6930e6d0b5e199832d059d0816036831502fa060401980a1001a0044007800b06620cac19b8339074a0b5c4d5833706560cc41e783cd0326027c037806300ca081499b8229208a04fc57c83f100e62e444d8420587960f0c1dd8297040a4d7a4d5c19305e226ac0388385134e26f442289d0935726ec4d589fd1422277e0b7884586ba1e7429142fb80ea01cc4dd42d7866e0cac19883cb07760c540c9809f00de40bc1029337206240cc14b826905e226ac4fe82fb06ba0b5a1d2c06d066e0cc49b7406d82fa06040708037006600d40518193001a01b41d289e115ee2a543ea81710aea164c2cc8bb5177a174c3ce8844874b01b40be818101c200cc01a80a10326027c037800b266a26dc038807313b227941d289de95230e4c1eb49df8016003c008800d01c24cd44db89e5172613dc485806513be276c54883bf07820e4c1cc813f13ba181c2ee80e90c9216244f44a918016018c1b782b5001a003c547933703720a743868b8a93bf26a4006800f15220e4c1cc89df152e2772548c00b00c60ad40328a9102752e4e0708db9205e36f481a866b0386070415a836f07ae0e64589c9dd01d227a42c485478c1a105c2b843a581c24cd406c858f09ee2a8c032824187de1152036c17d006e00cc04f806f0a8e01b412089c300e2280c488800b056e018c004813b07260e92120c06d02fa2c4c1204b8f8c0e192216dc2db093d2d0615e8b8e84832d04120809f001a003c0058b93057a018a5c9cb8f00c52e461ec84f70c0e2b3c4ff864908d6163c2044b8f83560dbc5474b418482151c008800f00162d025c6c6050c912e2e38486568e731e9c281873894730f6415b8a3900122e1e0ea820e9683027c5a080d896ef1a345a5c6910cad2d060318065057a06ac1b783ef26d92cfe30384f707820efc2ee846b0c92137c26d844f0522085a4d8c9b1143628cc54b8a2495f3269c4df89c1152e26f2569c7a70e712a4623e8239001a0044007800b067a0da45479337117a247454883d71ba6124c6e64a919b96124c6e842db80ea01cc17b42418016151c036817d030200cc050800d05b62a4404f806f027a04ec1cb824109ee2a8c3038ab709b50906120879926f50b6e005854700da05f40c080e10066027c037800d0022003c16d82b701ae04ec0318369151e28e46e68dcb07ad2b3e2ed85dd08110b6e16d813c951f37046df83d685b701bc04f806505b62a2e27e8aa30c0e212e23584da85b7064c59f8b4b06ba052c40587c310960b6a3c6c3a107260e643c6449f938e01c4503424186f6064c59f8b4b04820d740a5859510122b3c3e08321041b216c1db406d8a8e05f40c080370066064c006806d06f608344e1807114060e4c57c420d8302003424f820d001e0bb48174a4987260e64169449f8a8e002c10681810022003c24f4a3987b2209c00481d5042d127e06c854105e6439a106c06d077a0f041df854703020384037800d0022003c00580d7205e40d433583d9041a13dc51c840925ba127c4ff862f26ed)))) (q (q (ReplayFast.packedGroup 6 0xdc01980350146064c037800d0022002c0be806d01420c541e782d7023626dc4f0807100e627644f289ab02e2279c13685750b1216544f489ef0fd627ac42085cf1516278a0b8c4f712160f3c0cb80e10bce163c324860d05b5046e1958331059d0286036817d0302038401b8033006a02840518193013e01bc0068011001e002c102811b136e2784038816f02e201cc4ec89e5037a096c3cb87a30f4a20dc4f7827506b6279a13ac7a713da034c6e08dcd0cd60fbc0e089e304be1adc6ed425b9216038412d827504da162416dc9e901d2277400481df272909d61b884f7032e179c2c780d30c9218344f480e913ba0e641eb82b500ce0fbc22e90450cbe07020dec0e113b606f43cb87a30f4a20dc28b89ee837b276c4f084f71216065c12d81bd13ce09b42ba862f0c6e16242ca89e913de1fac19089eb108217442e789f113c611ac26d84df13fe128c20c87090db2195a136c9e709ee242c17e826d13d61fac4f441bd93c2163c0de425b8f3a096c4f7426d89ee065c30684170c92116c22a85eb0761096e27b87990f3e27cc4f6870f05760e920dec9e109ee065c07085e70c9218344f480e913ba0e6412d83d7056a06f41368155272e019a136d02f0a82439a12dc9e106a20dd41bc81bd13ae20dc44989e307de4e5c0ab90e68237065c070819300de046c3ea93350192032c2ba862f0c7e19042cc858d15ee2e245da8bbd176e01c4039879d064203a43f58b79176621045cb8bb90ba2173c1cc8bbf17620de423583d709be09fc189420580da065c0be80e1006e00cc01a80a10146064c04f806f001a0044007800b040a096c48889c300e205bc0b88073140628ec15b826d06e209d41eb8399144203a451f8009084a075401842758f2e1e8c3d28a47148a09d4069835b147909d63d38a430f46291c1e08dcd168227dc03386b90942376a136c2b7032e28643c6826d07ae1e5c3d187a5148e145c522426d86d60b4212dc00b001e004400680a3014200d4019803702fa01b41028197030203840c9809f00de09d41b8826d02de05c403982f70aea19042c485950b1e0b6c15b825b07ae0e841cc876b062e28a45329381104e297c59f82f0862f0e841cc8919056e038407485c5145e28b459f875905e32bbc1bd42db80e2038403782db121a0bc217bc07302e205bc0708193013e01bc18b82f70f2e1e8c3d285770f66151c52b8a59149e0d6e2be835a8f670f0415b80e1137a1e943d087b3145229949c089b08f671e943d0864501c203a45178a2d0eb22bc40aa8de08ed7289c0748a5c8aef0f040698dcd168220f217bc2b706e2065c07083d707420e6442389190aee151c52d8a2514ae1d6c18d82f7149e15f44138a530bc2181432484fd0a06292c52a85cf0c56229c45488ab0f961f043e188f9111e23749a5876b090d15de1b88197056e0f5c1d083930732211c48c825b09ee0bf42bb85c51452298c5328a5d14be15f49c088268b8b03a451387eb145515de1b881970bce034c0a18160862f01c4070806f05b624342a382f1941603a418b82f086b7174431593a90a5109b60c9809f00de242413687ed137e0d6c2c48595139627443ae857706f728e487b435b92121fb44df835b138e151c4e585c513a21d744d889bf139627443ae879d09ee0bf44e687eb05ee27221adc9090fda26fc15b835b0f2e1e843d187a50f4e27544e989d1139e17fc1c4831b0eb61bbc9a588f90f96216446583b70e4a0d8c33d8afd13710d6e48487ed137e0adc1b8819707ae0dec1d089d50bfe1ecc42389d10eb60bdc4e4857d06b6209c4e685e11719209e3cc85c7273d1ece1b88197056e0f5c1d089d506f624243f689bf13961d9442389d10af20bdc4e4835b15e215de51c815520dd0d6e2ff879909fa140c4e289cf0b9e1bbc315934b2712229a17bc371032e179c069816120de0fbc577426d9212064c04f806f05b60bdc31786370b1216542c789cb13a227243ce87eb139a0c5c4e889cb121226fc3ae826d15162bba136c26d08d6019c0d590e885ef242417b8317954600240ec803085ef151c4e589bf0b8a27443ae89b1137e151c4e585c513a21d743ce84f705fa27343f582f713910bf60cb892485ef034c41342758016003c008800d0146028401a8033006e05f403682050302064c03782f702de05c4039835b056e0bf42ba86410b1216542c787b304b609d44dd82d084eb0adc0cb883f1452298c18b879d0aee09d451a8351152120fe15b819701d228b4513879d064220fc3f583d7108228ac2e78b3f1445096e4898a510fda096a3d9c90f10b50bf615b80e1122a0bf42e285470f660e644dec1d306251ece0cb87b31452298c3ce8577146a0dac1c983d70f4229943ad89b08f6703a4516883f0f661e845178759136337840aa8e308f67065c1eb83a1072628bc50f87590f6524962f08b8e907f0c843ce835126e50bf615b819712261fb45128317124a0bf452b879d0aee28cc1b583d70f4620fc52c492587420e4c52d939b14652456070890f1436151c42dca1d01d2285c3f6c39912490d6e03880e1032601bc16d89fd06b615d42c485950b1e282c5088a090f3a0c843f58841141a173c5458a0486b713dc038817102de03840c985c514221e741908547141603a417887ed06b61e8c509883f86be4dca1adc19706b619223f6c5e10bce) (q (ReplayFast.packedGroup 6 0x327c3cb83d50afa20fe3b688db11ba1f043e188090fbe22ac0a880a90c56048c0b5806f01422caa3ddc7a10f4e326c3d18ca10d722fbc4e487a5193e1e5c32083d5079e0f841f78c8b0afa17443dd867b0eda236c3e0889b0a5202dc0908a2f017a244a3ddc7a30f4232841f787a507e21e9c64d86b917de0f4c1e7883f04311d460a787a10f4a327c3d38c9b0f463284322864107a60f3c3dd867b0cfe2e946b6845d04321ae435b866b17de32040d583ef0ea120fe0d587508f771e843d28c9f0f4e326c3d18ca1137e1ae435b8bef190227244e3891100b201844c38abd03260acc2ec83650f761f743e0880902a2054c41f8585135628ba4e4c7a10f4e326c3d18ca10d722fbc3d28c9f124e19041ea83cf064a0c9c1908ba5145e318413681210faa03340158008938f1e943d18d69138b196c3a347bb80b2261c0c987ba937f053c6b649bb882626e61f589b1a52e21c24d5c7a1124e191432083d5079e04843ea8455019e249601680089223053c3d087a719361e8c65083ef19021adc6b6483f82461e843d28c9f0f4e326c3d18ca10f2e18ec1ea83c9016e058455e876d121e237435c86b70f862fbc64087df00b2261c15987bb89e602b20a7c661029e1e843d28c9f0f4e1e8c320863b0dc21eec41f857d0b0216146458c7f145e0fbc2a180d10e9120fe48880b70d6a1e843d18ca10f2e20fc55e818f0bb20d9448ac77f11ea1f1c4078152907f24443d387a3029e1b84371883f0d6a1e843d28c9f19361e5c48a876d11ba1f0c4678059130e246615984f30e4d24561938321145e032463049118f4e1e8c0a786e10dc61e84488891380c22af2488c83f0d6a1e843d28c9f0f4632843cb864107aa0f3c487890b864e242a487c3650bb21db43bf890991b623e647788ec8f771e9c3d1814f0dc21b8c41f86b50f421e9464f8c9b0f2e1eec5d283250562242447c876c9213242405b87a10f4a327c32083d5079e1614485c121145d24263d087a5193e1eec5d28325107e1e5c484890b0ed92436068812092171e5c3d187a119421e9464f883f0a121eec5d283250a4a322c3d3814f0dc2249c32286410af2160464a8c7f07de195c20e845492131e843d38c9b05621e8c0a786e10dc620fc35a879711f323743e188cf0e4e13cc02c89868a4b15f42e8876d0a4a4e9c46d4893802e224c1f6489985aa1d22449c86f25c206a23ddc7a70f46053c370847d0dc608e441f87a1124e1e941e983cf07920f040f887470e92195c95e851f0a6e0b540d5881f0ce221643dd88870346216e98381ce90b30f4c1e783c907824d723ddc0130342205c40e87ab0f76208443683ed039e39aa40fce551d6e3764009881f0341211e40e8845914a21b240fc81f260a0fb2420c68d0cad20fe0a787a10f4a327c3d38c9b124e1e8c32286410cf619fc33e8ba518fe198437186e10e8e0b5c1f78452906f1c8c03786ed05391ffe3e487fe85af1e943d183d3079e195c3a48677035608420a7c7a10f4a327c3d38c9b07a60f3c36c814f0cf619fc10c8ba4829f053c32687a50f461aac3a386510f421aa435a87a70c8218ec78a869b106e150c25086eb05ae320241bc3c9078214dc169834f02461e843d28c9f0f4632843cb86450c820f541e7812108aa28bc0c883270b0a1db446d88dd0f821f0c40488ed119e20dc09b8abd107b17641b28150906f1e843d38c9b0f4632844938797192e14742e584170efe32241d784e70e4d053e0a788278c9a1e943d1880185e61d220a7c7a50f46053c3268748829f19343d287a30e8e006435486ab0f4218ec31983c9078203440698a2f157a053c1a785bf18e6325c3e6c1291c69053e3d087a5193e161419380b703221e8c6508abd0bb20d94091814f10121f043fb811911521e9c64d89270f2e19141ea83d300121f343668c8100ca13ac05a862b010a02043f5cc890c022caa3e6c64d0f4e1e8c3d086450c820f4c1e786eb0fd6128422e821918fe01145d242d78f421e9c64d84eb0f4632842ea87a5193e1e5c31d83d507920b5c4008abd00aa05844c3819305660b4c09b81330f1a325c5958a2f0bee161431588ad0f8a1f8446880a90e4601bc3e648018baa1e5c1e483c1031e0d943bf88f50f8e203c0a881230fdb0d3c16942d78f4a1e8c3a487470f42327c65087970c8218ec31980b7257a034406985b9145e2af464b81910b0a0d940be82d70be6325464484170ad11fae33d80b70f421e9464f87a319421e5c5f783630e8e1d2406880d3145e2af40c883270b0a17643b68153268e236a38cc3ef0e8d1c5e38c86510e2d1f363d087a71936191431983d307821bb414e84df183e1bcc64447b3869a0b4a3c6c64107aa0f3c090476b9dba12a479246d98cd24a322f8c7a70f461a9c37045c58b8a3be22e7c001113223143da45c58e763c622bbc673037915d60bc813c8a8f1914320801d08b9145e000804d06f61ea21d2c82106f7239c3e6435b809e04f21a8c82b25ee104a18bc3d3078200bc0148296862b0f7c94a42f787a60f040158025052d0bc62b281bc85b700b40de42d78b9a17c40be4275857a06ac285426d857a06ac107425b84b60d641aa8aa684b72a841b18aca84831e742bc85f10c55081644e885c837b0f6c219418189fa09020bec80102a505c64228216814718cc3d08a9e81430f04319818680db) (ReplayFast.packedGroup 6 0x244e32d87489223211c0d347c98f921f9611587a1125e00223e4c7c90056009c3f247c98efe35b436c8e570f420f4c1e787c88fcb020433d87a70f42340432283d307aa02d44cc82b30f2e13cc39388cf0f8623743d28d05079e0f241e0935b149a1614193876c8f93083c73e81f5178d08ae11580810cf61dfc3d287a11a0a1e8c68387a71a021e5c32083d5079e00646b68d3702421ae45268bff0b0a0c9c028876d1332239415984f3015a0df63e487e48457020433d87a50f4234143d18d070f4e34043cb864107aa0f3c00c8121149a1614193822b133201440278bff15b21ae4487422b8f4a1e8468283d5079e190400c8121149a0c9c2c2819101020f4c36c837d178e083c338867b0f46341c3d38d01056613cc0208ccf0d2224445ff805b15b20d941e4877f07a61b6413180810cf61e8449787a51a0a1e5c3b6865711ba08ac11687c3187a32bc42e837f076d24463cb86b90e4e233c291c7c311ba1db21bec7a503e202043d3801d135502063d287a11a0a1e9c680891112262f1c33f80810a8e01446678d6900862662040c0810f4a1e8468287a71a02244c5e3867f1bb21b6472a892f00121e34526837d1c0a04346b4437d80560df2040c6d90f4a1e8468287a71a02244c5e3867f1caa24bc00c80090102048c4c3837d9cf607d46b440818db21dfc48887a1125e0f241e98019001202dc3d28d050f4e34044898bc70cfe34ec158832504c61e8c68387970c660f541e08e2702aa0d3456c8065195e04ec1b2852306fa020404380fb0311261e3d287a11a0a1e9c6808913178e19fc713863307aa0f0401580271c0a06146d28165169d249e01f8d6892271b641e983cf0431244636c877f0f421e9468287a31a0e1e9c68083d3079e2ffc35c8f0b0cfe08645e3490b8cd2070a476c02501692386357926491a3191432083d3079e4dd2466c02f042d226e32f87a70f4a19c4103869c90fb0fa442381a4907f1e943d186610e9120de40488ef0fed1dfe3d187a70dce097c3d287a11a0a34041e983cf0efe08645e3881f8cfe3c523bfc7a30f4e1b9c12986b50f4234043cb86450c660f4c1e0867b0cb21b842f886a90efe2b6402a899903260acc279872711aa1f1c3f180a900de0a7426f87eb987a01d4679477f8f421e8c68387970c7618cc1e483c1031e17641b2877f11ea1f1c407815102460d3c2df8caf025233ea3a8c7c511a11bae01380b48dcf1bac32686e68d4b1a9432586a2888b357c6ad84391ad10ab63b6844511c2234c43e414f87a60f3c10b40878ea21e843d38c9b0f4a327c0438c7f0cfa160427787a319421e5c32083d5079e053c32d87490fd62fbc15686b906c61c9c46688cf0f821f0c47688dd0efe1db42ec8327157a28bc06981208fd7053c32d87a50f461e9c043869b0e9219c43528321879e09b20a7c7510a3e1e843d38c9b0f4a327c0438c7f0cfa16040a787a319423c2c35c86b717de32043f5805900c2261c55e883f064a0c9c1908ba5145e31840d580d1103d1fae3d087a719361e8c650814f0f4a327c0438c7f0cfa3c2c35b8c810d722fbc3a885810c820f541e7854100b201844c38abd121620fa3a8c7a1010e249c3a8801d0f57199c20347518f42322c3dd814f0f421e8c65087a71936021c63f875119021e9464f867d07a60f3c78586b917de01640308987157a24441928321174a2bf463047518d6e0f8c75c40878f4a1e8c3228641010e13ac4e2845c89d71e943d186670e8d021e3228641010e116c33d875107c21e843d38c9b0f56320427587a319421adc2ea8797090e223c44887c10f8a23344798727075e1dfa043c75107ee0f840a787a10f4e326c3d18ca10f56320435b8d3d09d617543d28c9f0f2e0f4c1e783c10896226c785867f174a086410b867703de121c489888f0f821f7445488cd0c56021c4c38067056602a41258836810f1e8432283d507a602d404580870fd51d464e387510c82191422a889b0f421e9c64d87a319421eac64086b7029e18ec1ea83cf1bb604842a18a2f021a381c4e4c565020d271e320864508aa271c44dc7a10f4e326c3d18ca10f56320435b814f0c660f541e983cf07920f04014802d083e06249ad8e07192a2cac0728a2e8f571e9c3d286450c821eac44d83ef08ba26ae96189258cb61a7244dc7a10f4e326c3d28c9f0f562e9433f83250ea21e8c65089270f2e191432083d5079e322c2be85d10eda236c3e0889b13561ae45f78059130e00fc51781210faa02dc29483e108aa017c49249ab8f421e9464f87a719361eac5d2867f029e3c2c3ddc65b0f5d1eae3d089270c8a19041e983cf0f5619ec22e845b042e0fcc01780088f571eec0a78f0b0d221eac3d7c7a50f461d1a3d5c14f0f763c2c348868d03e211f43a884350f42249c32286410c760f541e7851f07de060475c84a300220f9c43388690f561ebc41087cf1356271c6ed81210a8628bc08686571c0e11b417849c78f42249c4dfc019001126ae3a88435029e1e84014802f0836012c6d48e7d191201d40e547bb8f421e9c64d87a31942191432086b913922fbc02c89870f76117422a805f00c219ec55e883f12271e843d28c9f124e15e464a841f001120fe3d187a119420d942ec87a7193613cc15981930f4a327c3cb83d5107d24463d187a119420d942ec87a7193613cc15981930f4a))) (q (ReplayFast.packedGroup 6 0x1e843d287a71a62029453383270b0a1e5c0be81710052009c2fe867b0eda02dc3d087a50f4e34c40528a67064e16140c887a31a661e5c320863307aa0f0446d88e30f821f1c40487fd0fd604545748155030a2dac0728d270ad6142429288ef1a42034c63745fd8c8a19041e983cf042e116c1c245798f4e1e843208633079e0f042b883131a4e039c04344858cce128a0b8c7a10f4e18cc0be83c107aa06245b580b70f4a34c40528a67064e16140c887a31a661e5c0b884851a4e03946c281150fee1fe43e087c3140a2174574815500c2015c6f38c0f133e05a415583b6890b1e843d3863307820f540c48b6b014a299c320857106371e9c3d0864507aa0f4c212841f1a3202d4673899f008201cc6a1417d816e1e843d287a71a62029453383270b0a06443d18d330f2e1914320863307aa0f4c1e780e1005600940168115016a1fdc3fc899f0f821f0c404888f10ba22ac3f58ae902aa02845b580c90c5617dc30085fd1a5a346469384db09c211ac07f845f0102021c242838707c20edc22a82a719ce0e1462c8445041e1c3432f869a81931e843d3864507a60f5405a899f0c8218cc27484f109da3464673808109b6124c22a40a58f461e843d38d330f4a34c43cb864507aa0f4c5048a110f1a03cc07a80f7004a032405b8b6b010e349c05a8ae9031a0c6c1c385790bfa1d744cf85d906ca46f40be80a51ae928465058a0f8f4e1e8449a8008941b09bc7404a0b8c820f541e7801902410326064878c94130f4c1e783c907824d6a502c8090fd5280e45887fc940339bc748826b1da9278e34089e293ff1e9c3d0867505261c4a4fececd1dca12a478649f9804e00224f3c0f90fa91fae1b28152888b1fac2228ead087a3ada4eac7a513cd032e3d387a1019619f44ea40cb8f4e1e840658ce6924f19fc49349f78c5602a44f788ac93eb18ac3fc88df115527be3e287e081e719041e780f30fa9279e3d186610e8d274640981749197232c47d8812939f008420443b180420ec23f2c7a70f461e845b786b716d51dfe3bf87e49003196c4f647e581021e9c3d287a10c8a19041e983cf13a2115440089e70fd6339c67587e5107e0bcc10c881f17811f96320864508aa27bc40087a50f460f4c1e789cf0fc91fae222843f0fd527c67688ef90a9e3c624f3c9d110021904322845501021e9c3d287a107a60f3c6ad8ead1d6e10f46738ceb13de19fc75c8bc113ce20fa400c6410c8a11543d387a50f46196c35288010f9127be3d387a30f4233b435b8ce693db1e943d182ef0e91279644c81a6908f005c0d0884707d527460b889d093bf033400447e58c8a190422e87a70f4a1e843f28f0b1a62339c4eac68317b5273e4e7821884572f8433e822a93a30f6c4df47e58c8a190422e87a50f423c2c75c8d6d087e032c675417181021e84322864107a60f3c3bf817113aa277c22e80c913a21f940178217070a1adc7858eb91ada39f40fd843f17811f960b889d10192277c3bf89d501020f4c1e789e50fca279e179821893a319844e849e5800e1dfc4ef81710192275404083d3079e20fc3f28219042e07744139332925f3af42418eee8fcb1914320845d0f420e143f286b7125e3c2c065c67f178103263d287a3019603243a549e3808635a24efc7bb02e127563d187a10c8a19041ea83d3079e2754014802d016a1f544d28a6b0f76276e3d187a10f4a34d43d38d330c8a190422e8ced0cfa01046b449d58f461e843d28d350f4e34cc322864108aa1eec4978cec93a71e943d187a11a6a1d7469549d18f4a1e8c3a480d30e8d268e315876d113a22aa0b8c1710efe1e943d189a3139f0bcc4e3c6690e91268e00180650dd71e8c3d087a51a6a1e9c69986450c820f541e986eb016a2f840148083010a19fc22a8c5f0e2e347c35286f31e1905c63bf800301020bbc0b880d693330c4c1674171930e000c3d287a30c8a0f541e983cf07920f049ad802d004a03dc07a80b5010e244c320864508aa1e943d083cf02e226646758bdf1346010c22249998c82191422a87a70f420c6c4cc8445125e2f6c021899e93331e9c3d0879719ce2f0456a8ce10d6e19fc2bc890e930f0f4c1e783c9078200ac9ad492f8cfa111475b87eb88763b323f2c7a70f4a190432284550d4a1e846758a6917be011422243858f4e1e9435287a11a62299c5ed8ce70d0608ae0228d6881031e9c3d287a1125e1b64040822b0cb60e143bf80090fca4b0c34e47e58dd601943ddc65b0f4a1e8c3dd80d30e911f263d387a50c8a19041e983cf041e1154338869a8eff15042754385930e020433d86d90f4a1e8468287a71a021e5c322863307a60f3c3f2878d149a06442c2876d11ba1f0c3ef88cf070a1bac4cc82b309e602a4392806f0dda083c01781d509c21faa1c2c7e50102196c36c877f0f421e9c68087a31a0e1f2435c8bff07920f4c13187a5079e0f0434e86510ce219b43a4838506260b2c01289ab853e08da1c2c3c90db21e9404087a30f4e1e846808bc70562341433d89870f2e1e3452685850eda23743e1885d03221dfc1e98d070f921ae45ff82630c760f5404382d304520d3461e8161070a2b641b283b6930f1e84115892f130e0022375c64507aa0f4c1e786eb041d23be1af82d910931db442488ef11b5261e3d287a11a0a19041e783270636293404380f50fa9) (q (ReplayFast.packedGroup 6 0x13cc15981930f461e841e983c1029601cc3008125015233143ed88fb112a12d437686f318be08a414c4801864e161417987450f76098c01f80410d62276c5f0884119d91f863d087a30efe01644d28019122a20020bac7a70f4a191431984df09b619b420d869a8297064c039860101521f6c3f088fb11a6204c4068175074e052a400c801122524563d287a30c8a18ec12f82f3094615043a549138f461e8449b8009023e015c3d187a10c8a19041e983cf0432116c5f089e319d9047e3d187a10f4a34d402b83d50c820f4c1e7802f005a084408f8be1124e29aa477c23f1ca923663349324911f176448a484d8aca040a180c66706011ff63d187a113a61ff469548498a3e1d1a407c8b1101d10ce1ed86450c8210cc216883d8cde1172404c7a70f4a19bc34e47fd81ce383a3fcc6b10cad1f0e3e18ae7159a04ac54447c38f862cf40938cbe8fd70f6c93847cb8f4e1e8c33086ab0dc51f1e9a187268f8b015c3d287a1198619fc5d747c3825204945b345798f4215e455847c18ce61c422bcc7a118a61f346124525839239ea06ac7a50f461914320863b07ee11742a180d51225148e2648570870b144c2b6431b8a26150a052c75d010d015e0528057141d0c063d287a325810a8e46f87f8840b19141ea83d3011602d2052c7a10f4a1e9c69880a514ce006c19385850f2e0f4c1e78205043219ec3b688dd0f86217446c87cb109a196c93d838516d60c6c0e382a3010e038c1c38300870b015c3d387a1126a002400c80570f421e9c49a8009070a1b6402b87a10f4a1e9c69880a514ce0c9c2c287a30f2e190431d863307aa0f4c1e783c1003a081410c867b0cb61db43a387c911b623742a187c10f86202442e82a305a6148c4e481848a471e843d380a514ce06443d18d33024604cc41e8ae885470c6c3d087a50f4e34c40528a67064e06443d18d330f2e0b2c0e98cc118b20d641bf83b7054e0a8c4cf8051181d081600e80a50f4e1e94322864104090e1636c8057014a1e9c3d089350f4a1e8c1e983cf0e92196c004854704320e12257c85d076d0c6e02b87a70f4224d400487a7014a1e94322864107a60f3c00d801d041e08161c2854708aa19bc492417d8cba1a6a0bbc65f0cad05c63b68205076d015e3d087a7126a015c0648029004a009c041808518b2346438b81711bf237b47059267095237f4358823300b211da0b8c7a10f4e015c0528a67019200a401380250af1032632283d507a602d2053c7a70f421914051871680af05f43d087a7133e0294533864507a60f3c18d805719ce010427880a7019205c410b844503aa077405184ae82e31e9c3d287a107a60f3c336869b0c9a197c5c387128193350c6af87a70f42191431984e11ae212c468c40a7804a009c2bc8d4a80af05f40b887a10f4e267c02b87a51a62029453383270b0a06443cb863b07aa0f3c1e488d10cf603240378027014e3464274852318b202345b5860102ee0eac1558c0f04da31bc05d876d15d223640b087cb024627420bbc7a10f4e0294533819102ed148e3d087a7014a299c0c882a702ef148c05440a7819201bc0be88d10cf61e843d380a514ce267c0b887a51a620c9c2c281910f2e023c0488b6b18b20e2c15385230152029c30d810d02ee204c3e588d90ed9148e3d087a50f4e34c419385850f2e148c3ef40c98f421e9c0528a67133e05f418d86410c8a1154468868d000618cc1e983cf0782032425784db0146124c0ea829700ce092c10744af82fa1e843d3899f0f4a34c40528a670b0a06443d18d330f2e34641d88c590e2e01d41538dad1b3602a425784a90fc2367c3e28493115a02042ea862a87631e9c3d083d30782075414b829f0d5e1c4218dc0030f4e1e843d2863307aa0f4c1e783c1005a00a40178189042e083c5b5866f0cbe0c6c34d8d271546039468c80731b0905f63d087a7133e000c0528a6703222f6c01f82af070a05f43e187df015a029c274806f1a322a8c064417d855e00fc3d087a50f4e34c419385850322191432087f9105a045c070817d08b619ec10081c70af105f600187a70f4218cc1ea83c1154600a468c8d43031201cc5b541718f421e9c4cf8057014a299c0b8817d09da13a427880811a32339c1d88bdb007e351a1d8c00315461e8c3d2864111a20604348874682e3015c3d087a7014a299c1558c0f02e2351a0bec7a10f4e267c02b87a51a62029453383270b0a0f4c1e787bb007e2f6c0be82dd8db2083a0b8c3cf07a61e843d3803f17b605f4107819d0082339c468867b0f4a34c419385850f2e05c41368c6f10920b720bec7a70f4218cc1ea83c1004e00ac0ea8d81031231640388b6a82e31e8c3d087a71a6618ec1ea83cf07920d941af835915d231bc660816104da04cc01381d516d636040388c5880af1e843d287a71a62029453383270b0a1e8c6998935079e02dc02b83af06ca0d7c1b18ae918de303c069806100aa02044cf84ed0f76010401f8ce717b6234413681ab07621a4401787c880af02dc3d087a50f4e34c40528a67064e16143d18d330f2e0f540b886210bb21754574808102aa018402b8c0f133e0aac0be80a116d614943b6867b0f76010401f8ce711a22f6a3ddc191023202b42fec7f911be1f7a292c19111ba238c3e187c70fbe21743fe80a9076e05bc08a417d8052009c3dd85fc82e3) (ReplayFast.packedGroup 6 0x152433786771e2a0a64794871f18a2015c62a812b0eb21d6c58d8c4b183603f40c245499e4a1e943d086450c8218cc1e983c109b21dac2a4871f1e2a19c414c8f29188a312462087590eb604ac61f8c17162a03f42b845498f4e1e8c37b87e31a2e230435e854888c33bcc31d86330b7e204c33a866d0ca2192c3d387a307a60f3c1e483c11d123c5423086e30472088c3e2c8ab1065118633a8e891e5219b478a83c907820d3c2308227106623a441181cd03a207c43b087c488c33c743398edd0cea3a2471a866d07920f041a78653079e23b444a85a3025604a478482d30a3a0bd4189854501fa074441488a510f2105432987a70f42129438b846105ee025c004804f00a629e244ad181112923b678a83d3079e0f241e08883115723a441181cd03ee1b649ae48959dba3c54322864111da114c76084830872331a0f2cea907920f041a786530ca2192c3d387a3112a22ac37086e31e4a09ac744805f0012079416948fb8ca6192c00e84049157244c44a826507920f041a78db51e4a22ac13580031d1219c433b88cf0132014c47d491387920f4c36c8262915722543298db51e4a09ac4fc8e88912b194432587a70f4619d440988950dc21b8c02f83c907820d3c32983cf00120b4c0128312912b19cc33683c907820d3c322863b112a23ec25188ab0c7619141e483c1069e19b433982650f4e1e8438b84a5112a23ec251847d08ca220c474887310bb3ca476e84150a9e217247dc8ed11f6190432284531de63c5476e8f1d1d82120c21c8ca291f70874320864508a63bcc78a8edd1e3a3b04241843917e523b6329864b0c8a190446ec01d08b6101244ac3c907a6225413148d98dde25ec0398b1a91a32f943778be2919f191431986750cee1362455ceef0e760c0477048a38e3e015c3a98c0c913310e41f4457988be18ec31985bf08ce119479285790f9b1bd437980568af31e9c2bc86ef18461f3455748958c964a3242ec3011e11212e04087a70f4633bc3778bfb0d7233c2420c6510c961e9c3d184a10dc1204e32886450c66200433984da902330a466b86f119a5203633b8298900f21444c5480382ca1f5e03f8001256e1f5a400c7a70f420f4c1e087170e2219d414b47fd831e02f419181188fc71bdc23292a9118d1e5630487948fc330749588c4c88b30c3416983950201115e22b863f08b11f7e1bc87848fb713d4425477f89fa177432447258f3e1c92375c66308091a3633184088b4f162430684f70c9115ae012809489df064c2eb815289d7063c1b08152896b0004401812c86a30f7c83142ad9e1a09ac73d42a986a2073a120c285046d05f63d387a50cde112c0be422b8cda1a7208fc49300c903ce46a80d591621f8a05bc7a30f421e9469a80570f2e02dc08f867b01aa1e345358191064e16143b688dd11be1f7c467822b0192269415984f30e4a02b43768041007e33b45f0868d0482347c1d880f284831914319841b09c108ae3d187a10f4a34d405b80d50f1a29ac193811f0cf61e5c2c2876d11ba237c46787df0322015c03780f7134a020c0428c5f1a3e0aa427386f30e4903de15984f3015103ce3798c5e81ab047c07980b70f461e941ea86450c8218ec1e983cf0242090406a822b08aa202407b801b041e0c3c3a381070aca150a06ac2410c8a190407b80d508aa0fdc27540d581ee09043d187a10f4a34d41ea83cf016e19040908a6b064e047c33d87970b0a1db446e88df10ba22ac0c880f300ae0f4c404801b24f6083c3a380d5055a1ff465082cb03a6331462f82a906fe0edc1ab835515d6016c60842ad80ae1e8c3d08797082e144c68f8d2f09ce17cc31585cd0b922bac02e8d0684831e941e7811f01e61e9c1e986a50d3619c40a5d28d041d047e05b87a30f421e9469a893700ae0f5432083cf023e052c0908a6b048233b433e8d6900822694027800884831e8c3d0814b126e05362a3800882971e843d180b70f1a29ac3d28d3500ae0f54322864107a6052c67688d108b62f840148927016a269208fc7a10f4602dc08f878d14d6000c1ea86450c820f4c120814b19da116c0a68029016a01920a5c7a10f4602dc3c68a6b04820f843d28d35064e015c3cb83d50c8a0f4c33e814b1bb2010408689a511da3812120c7a30f420f54322864107a611744ed8ced134a111401480b4823f1e843d1811f18e202dc3d28d35126e015c1ea86450c820f4c1e7822b024211745358ced0cfa35a40228be1043206c4004422b8f421e8c49b92c6829b03cc3d287a30e31052e277867d0b020ab208fc0f30f4a1e8c44c40f38cd2196c08f80f301ed047e3d187a10f4a34d402b83d3079e151c5058ced14d6086411540f38cb619a433387a30f4203cc08f86eb134903ce3d187a10cb6199c322864101e503de3d187a1126e002205bc7a30f4224dc4df80b70f461e841ea864507a60f3c00188d901ee00bc014820f016a269408f865b101103de3d187a10c8a19044f686670cb603ce229844519d902de3d187a1126e0064004877f0fc2126424980570f421e8c02c89a509e60acc0308aeb003202dc3d28d35126e0f4c1e480f314d6036440080d681e7117c02b84f303261e8c3d087a51a6a1904319898701e62dbc0a58d1f08d634bc2e685f7024e0534403881111f6219445188b30b4e09042848d2b084a03dc2b5414b80ae))))) (q (q (q (ReplayFast.packedGroup 6 0x36d252dc4831d6d295e20a86f7118621d252ac7a70f422042529d2ef03a128ae51588749187235c461414b8b463422048c9a50ca618ec3198a530a32147452d8a5d14ae0d342df864b0ca21e9c33c86530f4a19041e983cf14aa024423b818102961a9252bc65314a6147452d8679079e0f041698a570625298e935886894bb194c529851d14b619e452a865314a61474328823314b619e41e783c1004a0c4c167826d06024b0a52dc6510f4e1e8431d8633051a1c5c11b84cf069a16fa52cc6b70101295e0128a5494a718cc3208571004a294c33c8a558ca600241e983cf258e006c10792c294a7194c31986410ae2009400485450f4e1e841468717094a3b74527c00b139129363418d1494971d645de4a1d8f4e1e9450e4a4783a2291600092ff1051285e0128a169457235c46186f894533c842ab8e0a9427284c5158ed8942728a45094a439a3a311451cc6f11a29244e3d387a1122630fa51acc830eb63432519c7a70f4a348c3ad8c8e945f4b9c5e94a2d945228ae76485531bf128a62a785571c011f8e3d387e2944b194c5124a278e763bda50dc30f0211274e2a889c8930f1cec73b454981961d24165876112f5079625282650e2d0336754898703ca15243388677019a0c3c0ed885d13a5284e78085511c1d274e31986410ae21e9c7928edd1e2a3ca4709855714261f8e5e892e719b503362a486770ce2274c4c381e50ca636d4013885d0012289c0eb80cd143628a2065c7a50f42015c06587e30d0233aa514c6770ce21e9c3d28f251dba3c54794897b1e12153c50a8a130eb6348a066c6410c6615c40bc80cc944f194c0138a2580120b3c1e983cf03ce06c428548dd8a861d1a2a4c9d3130e07941e983c1053215246da86530ca2132401488dd08f528463d387a51421288e33f86811865287662a8b810d0630c22a4c3d30782261c14c89d303ca194c3208633079e15241898db502f200942b58009143a15a450fca0b020528762db835a8a930f4c1e08987053215244e94a1b8ca623b62db851c8a9319043198db50a923ca43f0857102f200944764a1782f2042250ac7a50f42015c694867f17a9284e328864b0f4e1e8c38f8f1d141f126437049db8e763bf24e9c9d313b60f241e0834f130e36d479280270cee3b7479487a70f4a19043198a0f05a6078418781db0ae2384c2ab8a11989a2dfc33f8c4a941f19dc76e8f290ca61f341698009061e002c7098a098aae27224e9c3d30782261c14c89db0cf6079433c8db50ca61944264802913a611da4edc9db0ce23c524edc3d30782261c14c8db507920d3c4ed81e4940b15144e449db9e4a3a247948f150a9219bc76e89db094a0b4c17a882b83a220a441588a510ae21e446484150ebe1be24edc6530ca20f3c1e0847705a60c4c01289d381322746029800893931054439c00110e623a43d6498783ca194c3288db5099e11ec4c385b7134925ee3d387a512f64ba463d867f18f92696794899f8e763c224c3c653099e19d43d387a10e2e09941e783c907820d3c16982f5062600940048e8903a220a43dcc8a50f72002c000497b8f4e1e945d08ba30cfa2e5a49bc6730cda217249ac6750cda053a0f2c1e51d51249e02f800891db194c00480cd87aa19041e782cf0202033409048cf991e23065ce867f192107960f28ef2901b2f2c5e6867d17651f8e3d287a101962f7a2a4cf2504d63a220f2c1e50a9236d43f186710cee233c476892703c20b4c19e8227106623a44608f251e2a1dac40686f70e3e3c72493c8cf0cee19c442e8f150ed624923f0c7a50f421f82492c7a70f4a3114621867d185123b633b826511da245631986410ae21e9c3d08f251e523b743b58e130aae244e68886f11a151f8e0f285491b6a0f4c1e082990fc51f863f089130eb61d6460c49138f421e943f080870eba313a476c02502f20272455c33d2621222644186f911d223023f1c7a50f4219143198f251d123ca413587e30cde136476e876b188a31243ad8759106b4be40e847e39e4a3a2413586530c961e943d183d3079e0f241e086791e2a00a444487e300120cf40058227106a235c40d87490db20b54967935c91133c54744826b0ca2192c3d387a30b36237425284691106222447488a5118220e437b82230e3e22aa46ec09d0272013a2a4c5491de51f1633e8bd28a93152438682650f8a204a44acf0106023af23e2c6750cda0f4c1e783c907823c5474488950fc60cf43e28226915708e43718f1c912b19d4744866d1e2a194432583d3079e0f241e0859b009e0cf4113930d03ee4a349ae404f8ca60f3c1e082d3062600940bc8009009e025a2a4c5491de5013e027813a8a931e9c3d08717094a19cc336854890bb1914320845a901b194432587a70f461b84371847d047224723f1c3cf07820b4c0a18179062515e600d81c08a93194c328864b0f4e1e8c322864108c2119423e86e11e3a120c46e8ec088c33b7478a888311d221cc208885d08723b020f2c1e51d523bcc23083c907820d3c328864b0f4e1e8c1e985491e3a1b84371847d00c208e41118839114a22242328579101a1daa2a4c4611e4a0f241e0834f0f4e0f4c2a482271072229444487e30cde19dc78a82990e3e308a3f1c7a70f46191431984d90ed632d465986b708c915262308f251c6a18ec31985bf0f4e1e941ea83d30782) (q (ReplayFast.packedGroup 6 0x19dc1e9866f079e085c42084a50ca2013c03780910cee0f041e98673053e19bc3298a1d083a27c43e684ad05623b9423d80910cee297250ec841009e01bc048867707820f4c339829f0f4e1e844f887cd18961bbc62749f1812219cc79248418ca2013c03780910cee0f041e98673053e08cc33786530c960b5c027806f012219dc1e083d30ce60a7c33780cd108210744f88f1514aa1e9c3d28a2f019527c633b86730cde3a0478689ab101921063d387a51792342c68689130cfe3c32066c66f0832108c2148f148123013c03786410c660f4c1e080cd0ce219d42b48091053a289450e87c513b609bc42084b11db21f840ed885d0561210602780cd0cea28944ed80910f8a09bc3388a1d07a60f04037829d0c66191427087a70c82310c492871f08a621044f84a25809e033433a863300de19042b483d30782024414e8a4b03ba076c5124a4b8c661914027806f0cea138452686711496190422d8428949b19d433887a70f4a1e846858d111a1a244c7908f0d0eb619fc64181db179125f64be8073163928be4068a2f1249292e76684b11e19204e02786510466204c02c8a4b16a201c44cd481f8f4e1e946858d0d103e2f2251aca351a21276e4ed8f20949701d403b89628123033432880910c8218cc06685690c8a013c037867509c2194432587a70f4618ec1a685bd0b4a101c52582290dc6288c50f8f1c949719043198569144628ce4898f2485631e941584a2f8de22932406c7a70f4a20323e2c7c51d49233e3d387a5119d288e76e8a2f1e5124364868e84943f1e9c3d18d0b1a1e1ae46004a1d9d9a3c442a78ef6942b39bc2588e80935707ec6b8481380de0f5432283d3187e2c5c03980b512f1101e20389ab1da91e363d387a51886311440f8b7a819b033479442b1943a288c5c1867d16f1033632086330ad2013c037864b07a60f040668297056214943f082f50f1a276c48692cd104623a4419928d102528363d387a318861ae462348138f8a088c32586510f4e1e8c11c86e313e208fc42c478d8f4a1e84627875318991496292826904e63a82292ca0d1ccd0ac6066804f00de190431985690ca2192c33688131002129415889370a4a0bd40a7878d0f8a243413481d11052208c45288e90fb220cc03f8163142a287c16882eb149628cc0e04a4b87aa19041e780030242040a519c04f04d24a4a516c1fb16f1287e325833d0596087c11c81be942b1f14328864b0f4e1e8c27386e313e2088c11f8e510a9e391a486ce6f0a9e39da3e2ce990a9e3a423c6c429009e3b3473d878d106910a63d287c50851149649b866d07a60f04027806f052e1f8449a878d12f62434292478d9d3609a473d42b1819a19043198569079e0f0418982d3145a192c19e928d07a60f04027806f052e1f843288801094a204c336864b0f4e1e943d183cf0422139c37182b117d6323c6498c91173a1ae433f8f0a8563013c158878d141f1054460d27710651e363c68e671c7239f411f82248f1b09a417f8df089cf194432587a70f460f4c1e48a0f04c50336325928d0199101e25684b11d890ac673782ff1bf109d64c18071164d0336319804f00de194432587a50f4618ec1e983c1019a099414f870d056208d41a685bd0b4a49e41ea804f00de028431983d3079e19b410886410ad2194c32584e7020a042449b82cf0f1a000c0688407088a09d439d8a4a84eb1e943d08c7704ea3382273ca2d009e139c73d8e051dca0bfc76684ab1069139e3d28a1514661f8c46042b187a6013c03783c1019a0a7c336870d0dda190431985690ca6194431d8229126e287c2dc847700b20ac453283d3079e084453342b187a60f3c10887a50562292c2a78e6f1d9a139c7234a4b87a60f3c10887a51dee39dc72884e7819607dc52542b18f4e1e943d187a119a2338466d8cdf19ba2edc653898f09ce19fc19282b107060d640c99344943f169450f4a6980b6002250fc3d3079e084450f8a6514cf1f1478a4a1f809e287c532cedd145f153c7844a1f99a23b742558ef28fc73a2417f8e12819b194411b80cd05961f8a4edced50a9e3bf23f1c7a30c961e943a447c58f4a1f8c97387c4819b18cc3208569009e1f8406682731d1103363288237069a08cc066866d13b526ae2558eea819b190431985690fc2013c037863b0b7a194c32887a70f42191433c871709b611e402f86530ca218cc31d85bd08f20334030805907a60f3c108811f135625ec51349ab888a1492486c7a501961d6c3b28a2e8a4b1e943d08275019614945e040cd8c8a190422983ef019909d63ad876519b9033632592dc809f36d402780cd0ca2192c3d287a3050a009c119823724f209d2214c7e319ba19fc5db4275879e0b3c13a81e6812308dc0f082d2809f024433780cd0ca6194431d8633079e0f042148a5d009e16fc6da80290992002423b89ab0ca600a400483d50c660f04167890d030a014c04b49ab862615942a3842c809f19cc32883d307820d3402789aa921b194c1ea8641079e1594083890d0a31013e3298029001219441e783c1069a08dc169804f0626108c0498a1e94bb19cc328863b0c660f4c1e085bd0b720d3411b829f0992013a214c0910cde194c1e783c1134a147420e84290aca002418982cf14ca3a2478a8f2914ba384a532c3d3079e06c41084a5d85fe25ea048c0cd0122) (ReplayFast.packedGroup 6 0x2f8c5068f1c89cf0f242a483c108320d3c16880a1100206ac27347b996b201c44ce454988321944027806f07820f4c14f82370c961e943d19279009e01bc328841907820f4c14f823301420f3c13682ce883324d405040a58f4a1e8405292af010d02963ac8765190d0286052854907a602841e0804f00de19d414e86710f72029433a86710142013c20c8e9b04de3c3220cc0a50a9219dc3198645009e01bc33a84e106061f3479240a5814a10643378f1488330284048804f00de194c32886450c6610642708817102710cc400c04f00de0f4c1e082970a4a101c79486330c8a013c03784e11026200240bc04f0142106429286330c8a01bc27083d307820a5c1e4834f05a60bd440688011e5120360278edd09623c92400ca2f1d121a0641a8edc883302943368f14814b19ec1e983c10142013c03782970ca6194405288010a4a27c433c40a587a60f04050804f00de0a5c05286730832149415840a58cf60f4c1e080a1009e01bc14b885d05623aa41348e888143029433b86330c8a013c037867509c219c42a480a11e223b6479084b10605028605286711e2a029404885490cee18cc322804f00de19d427086530ca20f5432083cf01960c0c203843301421a040f081e3059e25ec3b284290ae204044ef81208d030f54027806f0ca2194c04880a50cee18cc322867509c20c0c2038433014211dc3d382330562016403a807712ce257c34089588a9319dc338885c814b3a240528f2885af2ca40398984814b013c03783c107a6029414f866d1e2a1944027806f07820f4c052829f0ce6099449b82d7101a15142a4823505a60b4417a80ff03a220a441188a511d221e440c8653001206dc0058239012219cc3368301088a104c72381f703491526027806f07820f4c052829f126e192c3d287a30a912036027806f07820f4c052829f126e1e5e065875f08511d9e5a4807313250c0e3d3880d06061a0c33f8cd286071e9c3d28d150d02335216bc0cb0c8218cc1e783c10ae20c4c066ca4d08510296048804f00de194c32887a70f4a1e841ea8233014a0334339866f1d0a3c4479082730562106442084ad1dde11dc21980590142236451240cd814a3a14328804f019a029411b806f0f4e1e943d0879707aa1914319834d01420b5c27086790cf61a9440b8ed91c6210d42588c49188a2dec58a8a5307120c940b28303109e2194472876685af19b416b8f10819b029474280a5009e09cc06688178cda3c82066c651046e192c3d287a324f20332213c1fb039d03360528679059e0b54328823304721e9c3d087171e223b6425280cd0a8a105442e887112f6239c0e488170db2068c72f40cd9db2129404885090ca6146428f92eb082221c44738867112a14ec36c83eb1bc2004c72f40a5814a033450e83cf07820c4c0488565005a194411b86531356109a50ec66f0fc210743dc49ab8c961e943d18423143910ce2db847a819b194405282370c961e943d184330cda49e43198645009e01bc27080910ca2194c32587a50f461f844b980cd080d25ce60b88138f4a1e84624875b188910ce05286791e2a0b5e49b82b0814b3a2402780a50cda09cc79240cda52211ea052ce8907aa013c0378651046e0d34050809105ae19cc1198653079e0f041398f0d019a0294189802d0aca109e004842d0a320fdc21940a58ca208cc04883d5009e01bc11b834d014219cc1398f0d019a194c3d2863b0c66204c28e84270b7e11dc02c8a4b0eb20292409c673012210742b2897b05fe382a213c3d5009e01bc3288237069a028404886530c7618cc28e881308ee16fa066c04f04e619cc32987a50832109c06680cb00121d6402889ab12e50b5e74482d71e29297600b83ec85af0f54027806f0ca208dc1a680a105ad033e00480cf020529363b2897a949725cc0e48b2900e226124b9cb0300e225ca16bc6790c961e943d1893724f2032c027806f0f4a0f5432283d312f607243ad8b0300e202d44b9409185ae024433b866f029d1e363d287a11cf63a144208a4b14490b5e02780910cee19cc16b852500de0f041e9829f0cde194c3c68f1113e30ac4210814c90831e9c3d28b7b188a19fc621478d93e21e3402780910cee19cc16b8525108201bc1e083d3053e1e943d08a2f14961d5462e4a4b8f4e1e943ac86ef18a928be3d287a118921d646224a2580ae317433f8b8493e3013c04886770ce60b5c292806f07820f4c14f866f08321ee61588f148f1b013c04886770ce60b5c29288410a8a01bc1e083d3053e19bc3298f211d023c343f082b105ea10840e888290f72002216bc04f00de024433b83c107a619cc14f866f0ca61944325823305ae27c45128651009e01bc048867707820f4c339829f046e19bc31d8633069a16f42d28e8904e61e342568ef293e302444f88421012219cc4208f211dfa154c7058651009e01bc33b83c107a60a7c11b85450c961e943d183d5069a028493c8108944b1944027806f012219dc1e083d30ce60a7c119866f0ca6192c20c82d713e31944027806f012219dc1e083d30ce60a7c11b88410a8a19bc32587a50f4627c4744827305623c4450ed2790fc12106048867707a619bc1e78217009e024433b86731082149403783c107a60a7c3378a1d083a0ac45138f10943b013c037867707820f4c339829f0cde284478a48418122))) (q (ReplayFast.packedGroup 6 0x3ec3d3864d0d3a07c434d843507be14742a2805b05ea0aa4744405b83ba0f540bb814b07be016c320851b07a6013c3d280fb0f4e193434e869b0c760f3c1e482d3059e08b4107818105d606c495a44198296013c3d280fb0f4e193434e83df0c7618cc1e983cf078210642df834d05a20b4c1898025001206c41074419809e1e9407d87a70c9a1a6c0a583df0c8a1904319851d0a3615c4012800907ee11520eec14b07be10620ddd2771031052e76e81dd03761ac43cb814a83bb06ec02787a501f61e9c326869d0caa052c44d8027258e1f220a5c6330c7606ec35885b902ee195402d814a837706ec319864502ee077427083d50c760f043cb83dd08ee11ec2de834d046a018402f813b001200ac0c447978c6619140bb84e10c8215a41ea863b078216e479287b51e52052c052834d061e06240a141bb83ba05dc1e083d3053e18cc32284e10c761e5c1ee847b037608da3cbc1dd02ee0f041e9829f0c66191427086410ad23c9451187b5122507760ee83dd083303ec02786a283bb18ec31985b90c8a05dc26c86410ad2288c779814b0ed60d345198931102608d207dc0fb1db906d6010800881f7106435883dd01f605dc02786450c8218cc7948f251e2a3a2432b879709c236d423b84b103ba207c2b8830f0056013c1e983cf03da06d4004481f814a1e9c3d2830310ce074c48989250eb228e20a5c6450c661364779876b0295106607d8e890c8a05dc31984d90c823ca477988790ed61064169830f0ae2384c48a8557103e30fa43ccf2910f203ec744864502ee18cc26c86410ad222543da8a231466029440fc1d3103d052e319863b0b7619042b48ef31e12288c0a58e34912b190431985690c8a05dc26c82851de6288c3b58a3290f305dc79240a5814a1e943d08a34836b06d410c486d8056286a433c7a50f42015c68e867d19ad1e5e0278285004e1e5c0f5485d8d56094c11a47b5880e12a46cf479787a60f3c1428233035e086220cc3df009e0f54320863b0c660f3c1e0834d0b7e146c28e857100560c3c1fa82cf030e4b54090810087f71ed400043f5850a009c0f741bb869a16f207dcedd01f6193c32681c70c8218cc1e983cf07920f047948f15029e0fec2a2857107ea032c1fc841310f22294414876112f60aa40e880ff03ee0994004935d037608ca1fcc43d1af90fd6322864108a60fd41fc43fb838e03ec4d28f29029e3c54327851908321e5a1fcc64f0c8a190422981dd07f20fea427c9b90821208e00b83ea8ff326c41f444e785ea0b3a230c3dd0ff103ee32281770c66118435884d90d563b744d280fb07be071c3d387a50f46016c7798f251e523c5478e876b09ce1c7c68a87592522342a273c0570f4a1e841e983cf0e3e3b9c2548d1d0cfe139c5e74461934a0f7c40b40fb934a0f7c0bb804f0f4e1914320863b0c66195c35586b109b216fc28e857101f60b4c07e8e351de63c9478a8f1d0ed61c7c6598d1302562d5207dc04f134a0f7c32b86b10c8a05dc31984d90d561e9c3d1822d1de63c9478a8f1d0ed61c7c2308c031a2e1af4232405b87a60f3c1e0834d05a6050c0a0831301f605e4004829f00b608c240bc04f0cad204e0a18141011a29a2400c3d3079e083a0bbc04f11c23a2402787a10f4e1abc389828d0c8a1c4431984db07ba1a8c32287a1009e1e9c35787110c661c4c14684db02ee0d3411a8265094a08e41ee804f0cae0b4c16882f505aa06e44008ecd1c8e07dc0e893070345200616982f507ba20d42a288ed14451f661ee86a38cb6195a340c8a50fb105de02786450f421e9c35787110c661c4c14684db07ba195c32d817687cb013c3d387a50c8a19041e983cf041e11543514177809e238474486450f42013c3d386af0e2218cc389828d09b60f7432b81770e8a3b7402787a10f4e1abc3898265059e0bd40e88829114a21e438883e5094a111420843e5809e19143d087a70d5e1c443198713051a136c1ee92de82ef013c3d087a70d5e1c4c14686450e2218cc26d83dd11c209940bb865710020f9425285190a8a1a0476e826507aa18ec1e4883505ea0b4c11482ef02c203240344681809e1e843d386af0e261c4413284a5059e0bd434043fb8c8a190422d840287cb191431984db07ba129423e87db0a3a146c2a2851f07f6204c7378e7b1cd6105421c8871252e0f92409c51f0a8a1d1416782f501fe074441a800910523ab4005880d914a21b41f64801809e19143d087a70d5e1c443198713051a136c1ee81770cae238432083cf078215c418985190e8a0b3a2a4c557082906ce1e983cf0366084220cc6450c820fd422941778c8a1e8402787a70d5e1c443198713051a136c1ee88e107a60f3c20c854902ee083a2a4c04f0f4e1e9432286410d461a7432e84548833013c47087a10f4e1abc38884a50e263ca432086330ad215244c382f504ca074441488a510f2288c20c45498c8a19041e983cf042e116c51380cd819a032a273c6d90421106620a873b1d910776322864107e2114a0edcb2700e6260a050c1ab0e91013e050865307a60f3c027867103ba076c00482cf03620862048ce911d3610e4746404f81420f4c1e7804f0cde085a027c419101a013c20c85490c66191403784e10122194c3288813009e10642a485250c66191403784e10f460f041e9829f0ca2192c3d384e70dc6) (q (ReplayFast.packedGroup 6 0x1e9c3d088d09857016c74a87a50f4e013c32c869d03e21a6c3d186450c82226c739845504d6073441292752526128437349d587de2752480c7511201309e61386630c8a190400e84a108b61012614c7cd0f4e1e943d08c550dde3172613c6410c8a114c6008633102e13646118c25888a2952611cc011e492fa612f86e693cb1e943d189e491a3301c4688be8980f1f343d387a118061bc46034c1f8d52126423b4c1d85621f341814a558f4e1e8452a87cd18621bbc61a48178cc20f743548816829f009c0a74c1b9362104260cc6650cad3046027808503d6303c6a88e3903f63952607cc0f1ad207dc6aa4c0f83ea07fc73d4c0d9cb635c40fa8e809803013c3d387a10d4e1c4a5ffc6a70e212fee354847697df23d43be4be5865e1dd25f1c5db0b7d2f86011840497bf00bc0f74bdb83ba0a7401782b703d92f561cf818697a7163c2c3842a97a336546cb8648979f21cc2084bcd85a20b3c19e82f524dd2f2e2548464978f381470183d6977f16340904bbd8ef62ede47c820c969f230c4429275095a09bc5a78222975f120c1f68bab88ce147c2cd851a97534c0c1124ba585d60b425d1c51f0a312e8632f8b9f8cda195a28ac51f0a292e6e17682d0825f0fec402812e972b0dbc15a83d6972719cc2174b8fa606088a5c6c4ff15a52e2e1608734970f22743b64b7f887a10425b7c54f08252dae27c842e911b22343c54b67887e261a5aac54508612a5e54b888a969f119435d86f6969700447b14b498f7e23225a1c66f085d2d0600887b0967f1ec4567888511b12cf659e8011001a411259ecf67002a3cf2595c26510052ca625f8a90963b10d42094b17897e11342174b1585aa068a469c4ab11a61042589c65d08961012583c51f160728bc1f64af98a6a146a18ac6670629236621a88d895e3166c2a2851c95df004c82a4aeb803a1012574c66708092b9e8c582691ffd2b6629b851895ab02bc03143098ce20c22567ca2f07d10c26105830903d92b3600683fa957b13fc39a4ab189f21cd2557c71f0d0d2a9e338827f154708240f54a99827a065c54c46818d0220e254fc02f14992a7617f81d0952f1efc1114a91888e10ba545c66f089610ba544c1f5126929ae1378222949b19bc526440d89521032534c00f2601299e2528163013929962cd846894a709a40e84a4d889610c2525d2d9044528e611f8930946b0f6432e86569467005c0078f7a945f4a5c0004a2784d2088a512c43d0825288e255929d08c92876086800d143703bc98c83fa940300343de49f18a0202d24efc33d0449273e46d89b991f21dea4d5c39b031126760069300930f120c00883e8930b08fc49b498385aa1d324b3cf4b0022425a46cc8d9085d24de0ff8935801e0692498c7b1000249d495f8925844a06a448cc33d116d245614981ea922707bc0f6826503e24b8c111490f861e0b4a476c22303e209940f548e9915e240a473c66b00461022470c02d11bf0f6c45f48d9894a119246bc0230389234e232843508fa1012462c7ad24ee104a44bc89707d922fe00d8008916f0b5416848b589561052459c7511129223e37a88d8831f063c44747b58f36243a3d5c6ed0f69127e1ec87aa85f70bec24f40a3809e028a458c04f25e1024602d80908f8b016c3e247fd8afe1ff2452c05b14010ec602783b090ff0cc499c476d8f3a1db20a8c18f02a1054e0c781528f131e643c4478b8f321e2a3b4c79d0ed11de63cd8778815b064c05640a9832602a2393c79f0e4d04660c88118822b064408a41178322045a3bdc79b0ef51dde3cd87768efb1e6c3be47238f3e1c8a42bc8b110fd1ef642b87bc8fe7215c3f947d390ae1f4a3f8c8a50fe11f4645287d09123234c448484391a6210a402c8c510091f9e46287e6915b235c45f48a991d222da3e7c8e90f9d229e47388b48c5722cc3154895915a18aa430c8a90c55217e453862a876f21841db47a990be0eda000c7a900011ef63de80008f5b1eb400048798f4e013c3d0871090cf0f649634173831a05ca055c19301551f6e30387da8f2b1e843ca48658f4a4dc23efc7a30fbd047e00e811e8dd70f64375468d87b21a3207bc19301ed218e3cf8918905b0f644e742f1805a0bc2053c04f014d207e1ec8ace8303163c0c0426d866209b2409c01b266d1f261ec936a8f2f1f3498b40b5833602d20b0c19702c110161ec840488ef0f7423b4189832a06220c2c19503091cde3d387368e6b1e9c39a47338f4e1cca201c3d9080510261ec84088a330f7c28c451587be1452200c3d9080110c61ed8430885b0f6c216442f87b610ba28dc3df0a3514761ef851c88e70f74239447b87ba11ea090c199024104760cc811c88eb0f7423a447987ba11e23bac7a50ee9060e0ca8182830f06540c347938f421e4a3c8c7a10f211e3e3d0878e8f0b1e8c3c2465580b63a422d4c67511c1138e46f882c89bb0edc31585a910c510661db886510c50f560bc8096864319cc26a82a1805206f214dc4e30c6213720eec29b077a0a820a5c89b009e1e9c3d287c90d3903ee319864509c23c846d684070149016e07d805b1136052c02787a70f4a0774326869d06021f2202dcedd00b61ac40ee4177814a1f343f0405b809e1e9407d87a703ba193434e81770c7618cc1e983c108320a7c02d85bf069a0b44190823080b707740a5804f0f4a) (ReplayFast.packedGroup 6 0x1f1469286bd19ed205e0a587e300b60fe440b8847860231c474c48178122191431d84a31d1a120c423414b87f219ec04887a70f461914320863b0296205c18084a308a6211c35d86bd19c9211e3d387a319921ae46664817829608fc36c8e5f0e7639420a5c67b0c8a190422d83f900b61e943d1874902963ca404887a70f4a1e8c32286410c7618cc3af875319ba338c67485690d6e0c042518cca829702443d083d30792032c0a58bf88fc7016c1fc867b01221e9c3d287a30c8a19041e983c91dce3a54777873b1dc20c0436c87490e8e3ac422982631c9a0b5428f823f108e2fd433f8bf687f308441fc8edc8423269479480911e3a216421a804f079e0f044668b1505e2205c18987e304212c561ed804f134a195c21a8aeb01223c7442c87a70f4a191431d8b150d5e3c9438f830118b9233621a8aeb01223c7442c804f005e10bc2528c5f110622a458a85a9119a3c940f5871f25a12c5621a8aeb094a317c44092bf07b6013c4d286571e5202443d287a307a60f3c1e483c10d661c245c086d903e24d744ea8b150e91205e02787a70f4210bc40b83170e2e3c9262fc4651de531762518cfc95d7024478e847d15d61f2a5f6c02f086115e61258578842319ec3d387a50f460f4c1e78c9d193225ec35c821104962fb25c0c04f079e0f0406587610ebe25ec21484250aca07ac18943038cf61b841814a0b8a4a36b22e2c0910b8927fe0488f1c93cb1d4c3c449d581220f4c1e783c907823c749ae823f1d5126e64dc8860919b191431985a9050a137a42cc67d00ae20fe3a98f28902f19ec02786e1085e0c5c60e46e1809e0f4c1e786e08f973bcc2418ec08dc3233421741e58f4e1e8411181e508d1052e0d582628123205c779809102961a9c5c0414b907e10d44be87cb029517c60fb81cc829702440a58c4f07b60024048814b189e1b8463085f10c8a205c31984df0126282c371c30f02011b860a58091009e20fc21a8c4f086215141ed885907a60f3c00486d90032086462f82f50dc220fc6be843f1bea28746e646e19ad2381450e8dd88be320fc21a814b009e31bc627842e8123216441f80910cc61112048c5f10dc631bc3b5814b04ca1e9c3d180910dc2216441f843513aa1b3462e844493ab1e9c3d186e710b220fc25084448123216441f8435012225f62508c5c8dc7205c322863309b2136c35389fe8be3016c42c883f029609943d387a307a60f0414c86a718de17c437184a508fa08e454b84a10121216641f8435009e1e9c3d286590d3520fe42c897d0cc61e9c02787a50d361a740a589d5107e09b40ea88668dc31b8c370823908fa2a5a42cc85912fb279478a4859809e1e9c3d286450c82196434d845518f211f43e58ec10f4a1e9c02786590d3a318444d81f110b2005c4be83e898f74a5c418487d802e21f263cc7cb029619643d187a70dce08e43d2804f0d3a31840e9889b062e0f6c0f8883f0e8e0b5428f82d300120cf400587cb029609940278c791d1a244c7214c79908e0fac71e886b24ea08823e5c2530f9531de252883498eb137c2174c73a5f622ea4f2c9e518e31cec79449e58f4a1e8c784866106024af476087471bca147c00a83eb10de4b8436c8e6313ca07fc6be4c6f809e1e9c3d08bfe98d30bd4633c2d5059d31963538656952f2a5c23249d58f4e1e8c4ea86e698c3052c02787a70f420f4c1e08299052e1a9c26a871098bf013c1e983c1053a0a6401381ec98bb00743754c598d56195a480c9010e45315e02787a70f420f4c1e08299052e133c3884c5582ca01fa626cc4d1b61314e2648c1e98a3013c3d387a1098e1c42627c3d3078200a4017829e989b38c44018e0e989307dc0e7480984e607320a5c14b07b6013c4048c238d5621025ebc6ab04a608ca5c0c3db009e210633086569013267c36c814b1d82398c4208659101207c46be8f29002e1cec78492bd13ca37944ce881c90831b647318ea91846052c3d387a107a60f3c78a8c491d12084413581f705622e045eb8b850dde210420b8a110eb23ca2624c6d90296013c1e983cf005e08640f5497d90de4b844f241b7836e0b423dcc7b91b1e36c417f8d848f731e843dc897d18911ee63d087cd0f71312e47c88609853014c3734a4398521e9c3d287a11485267e7948301133d31163778c56988305f43d287a118ba015c1e983cf0cfe085c5c24c3d869a08da615c3e1002e2cf2613c02f041d2fa652281ce8297309c32c814b0f4a1e9c027869d17d21a6a600c05b080e30f20a5cc011856309c32c814b102e1e943d3804f0d3a30cc43386410c660764015857101f530fe25684a91b3530f629288b0985b09bc1358d8e98571e943d3804f184e196434e869b18562fa63d387a30c8a19041e983cf08aa083c2508be8985730ac3d287a7009e309c32c869d1802205c0a58edd0c8a18cc26c86410952219c0ec802b0ae202947944c2b8f4a1e9c0278c270cb21a740f8869b086a19146008633102e136402d8ec51d2a30ac7268c2d0f9a09bc1358d9f1ce6009c04c8d63013e003c0258c35882230be3e9887a985b016c40b8c27185630b411c8e951d8a1e943d3804f0cb21a6c21a8c2f1ce6052c61987ab082223041114c33804e219a617c7a50f4e013c34e83d3079e071c1074c2d984e1e943d3804f0cb21a6c32287a30c821b9c250845491a3)))) (q (q (ReplayFast.packedGroup 6 0x1d4c72f46c18c8a028c31d809109461e9c3d28cfd00ae190431983d3079207dc1b1857d17a239ac14282631d1a08fc5fe457d802e0fa21b1c32510d622b4360875306c6067c635874519ea17442be877b12121da242cc645014618ec04884a30f4e1e9467e80570ea63c42425c04f085e313c60e48478dde29623cbc0a31de51dae0518ef30ed619a41e483d30122016c13180a30c8a18cc26c89ff1e4a18ec4238c070f2e1af4242884a908f19a41e483d30122016c13180a30c8a18cc26c89ff0f4e1e8c4ea8ea9180a300c35b8a96902f0f4c1e78c268fdb11f403447e5812223bc78547199e3208fc72f4691a4ee10422a3c0b70f4e1e8c6228c46886700640aa80de87cb015c35b80b68147028c4d2421d805607aa051c0911e3a0f9405186410c6610cc10e452383ea0aa210ec21d07ca028c29184c91b6a384c0b28e348a47028c7098edd0a8e18cc32283e50dda1384252864f0e323ca40048557149d087610e83e5014619043198e35086716dc34885230a39087621980a301221e8431983d307920f040918185069e087402b80b70d722164587421d878210cc1e48123069e028c31981850a8e0f9425280910f4e0f4c3f287ed166e3aa41688edd1c26205c10e8b0d0372098a40bca570aae3ca23f6c6f10e3e3aa478a865d0cbe3b044ea8e630446005c98147e5878210cc09180a30c6606142a386ed07ca1e9c1e984c91d520a746da826f0fca2c6a219c54707ca028c3d387a50c660f0402d84c9031236d43488e131e5238d40b284330fca1d4c5b447e581223c7438f87b98cb63c52219c05b07ca13246da80a31c261a4471a816501223c7431983c103121e8402b80b70fca1ae40408b0f08d610ca348c64d0f721f8a2a3c3e50c9a151c3f683e50c9a1a443f1809107a60f243348263111e205c423488f899e3c922a3c64d0d221f8c04883d307920f040378547069e205c423885984c606e416848478c8a0f4c05a8066902f024431d83d30792006400d80c902c2098c03445478c9a151c02d47ed80b631442648dac8fc716dc23c47b987ca11ac28e80a30c9e190431983c1031204f402e8009084a15c2348c691014618cc1f2846b0c8215c428e46918c9a151e6288f248867193c28e805f084a00221f2c0a30c9a193c31983d3079e0f241e08879086606141f2834f00b611dc2a3822904961a4402c805f1c1638b4790809b001236b401781650626083c6068e8105fe2bca348ca430c660f040c287a7079e124c02c805f0136002401783130d221ee43ad92d31b6a223c4b947b98c660f040c287a71d7a397c6d88e85002e223c1398c4c8d230f3c1e083130f72021a2a3c05b0c9a21e4327804f0466313c004842f0cb6151a1f2c6670c9a21e41f28ea900b608dc62787e287cb028c31983c10c9a193c2198185009e0f3c10d82d307ca0c4c017842f0c9a21e4327804f0c8a19041e983c108ba1a440f587ed05390f96326864f0866086c43c8f2501460f4c1e08817108e0f942228a5503be0a621f2c7a70f4a197c1f281d90d49211e322864108a9205e3228641102e196c22948178c660f040c2864d10f2193c1e983c108ee002402980970cb60a7461247ed812e274423b47e38c9e193411a892708ed028e32683c10c9e028c21983c9009e0bc402d834f08ee1f8c1698025061e002462b83ff80a602620d9c49308ed028e1ff80a303650ffe3278519014600241ff804f01461914320865b0fda117421847ed8a321d1428e85b707920f0402d834f05a1028e32687a70c8a00b438c802b00b6315c05141b38cce1fb42b2805b0c9a013c3d387a10c8a0f241e0865b0e8a19a428d85b7069e0b4c18780fd18ae06cc38980a30ad61e9c32280a30c82114c3d08c11088a3c945dd8bc10de22de23f6c56500b6193432783c907820b44167834f01fa16dc09e800900ba11e23f1c04f05e2199c32d83d30782193443c829d0c8a1904229844514aa3c9238cc05b0c8218cc1e783c90782009c01283130ae214742db87ec8a4b191431d8091094611f42328881265e149438f86c10cce1c62292c6450c76024425183d307820a7431984df0792149432e866b1d363954131823f11a11496322863b0122128c23e83d307820a7431984df009e1e9c3d28525141a09bc74d817d0d36195421a87c48a4b191431d8091094611f41e983c1053a18cc26f83cf079223441318525152e3a6c0be889b0caa30043db45258a4a09bc44d8e9a8f5f191431d8091094611f402787a70f4a3a846d68a9708ca149444092bf0f5e3c3432e889b0d3a396c6b881f112691ebe322863b0122128c31984df0f5e199c0a547af86060fbc1f887ae8e33191431984df02960c0c04887a50f4618ec3f1871909451f8e1e983c1053a191431984df141a08e43f18ea110961af43cb47e384de08fc36c8e5a8f8b12ac2e2d2fd08c9052e0a587c5060217123e2c09102960fe43d287a31d721f1495e87471bb6147c00a83eb10de4b8436c87a50f461d2416a80911cae069c0ff8d6c8f8b1e943d186410c761d1c4f6854282971f8c02d83f90cf602443d387a50f461914320863b07a60f240a587c5102e128c7468453090633246658bf30cfe098c0508bb0902f016c42347c5829619ec3d287a30c8a1904319881708a60c043a383ef0ad21f1442c86b90d7633e242cc7a70f46) (q (ReplayFast.packedGroup 6 0x7c421a8e890436499c135844281f71e9c3d180fb188d053e02b814b1de6013c3d387a50f42129438b89fd0d3a1a6c0f88435029e39bc452932a829f12a424240b7811a020c11c8ef30436000c02b8091009e1e9c3d286450c660f4c1e0829709b6029c1808223106620e493b926b255202dc34e869b03e210d42208547187e03ec2088ed081f72a5c35b8c42816f015c0a58ef301223b346d28f0b13fa234c52d8464811b086c1e483d30122020c13182391de6015c3228641005e009c44d814b1d9a116c6d28f0b095602341328a9708fa120c5f08eb6811b015c0a58ecd1de6369425580911e161914320845b0c66136c0538f0d14aa14945f084448107000c02b80910c8a18cc041814f011a00bc0a584db016e070444d81d51b4a3c2c05384071e1a09bc50640b780ae0234017814b0056053c041804f0f4e1e9432086330fca1a740ec81d50ae2029c322863309b60c940bb80fa811b053c041821b00ae013c3d387a50f420f4c1e783c1052e02342a280b710021a743f2814b005a0c4c19287e1019a0c0420d8716864b024438c40b7829e0f4c00180570122191431d83cf03820d8c02b80030382086c0a783d307820a5c04180910c8a18cc1e784db014e0c0410b80b71da2366c2038a0c816f015c3d3804f0f4a1a6c0a7821b07a60f0414b80a7060202342a28325121a276c3d588b0811b000c02b80b7038207c404640b7829e020c02b849f029602da24fc21b07a60f0414b87a70f4200b440b80b707e20c0438b8425272a10a21f8c2b1083e2842180c21b185a282a046c14f07a6000c02b80910c8a18ec1e781c106c6086c0a783d307820a5c05386450c66136c02b800303820f3c10b830107e2015c3d3804f0f4a1a6c21a821b07a60f0414b80a71de6024404682f5039e0aa44128ed11b362d3c76a408d84360f4c1e08297014e3bcc07d826b01190fc60488e7d1b1e285450f43258c8a0f4c0a780b500061602180c6450c82015c3d3804f0f4a000c0e083d3079e085c34d84550c660c042b4414f8106015c013802902961b6405bc057009e1e9c3d283d3079e1f94107869c811b015c3d387a10fc23a1476c88b1094a1c5c96540838006015c02787a70f4a0c940e081c503e202dc0138029004a053c34d83f104ca02340418223106649ac24f85451426160628c818100cd127e32083cf0faa1e943d08633093e15c45848c0b181227ec5f580e30eb6383a24fc2f503960bac2d443f18c8a02dc014864100ae1e9c02787a500060c940e0814f0d36115421a83cf004a1f5401381f10f420fc424f8717011e16022d4c3d3079e0f241e08ded1aaa287444345818c8218cc1e783c10ae20c4c2c083011425160658489fb17d6038c709449f8c8a18cc26c88a511a212167408e0b088728a415482ff1e410fc677986450c66088c419926b07e213644688441839a3a021f8c7a101221e9c38b84a5152e2f9c78e40b780ae000c19281c10122191431d83d3079e02dc0178363816a085c0be84a300cd0c9610d8057009e1e9c3d2832506c602dc6c5802f062e205c71c8d510d3a09a472a81fb16e10d8e02b804f0f4e1e941e983cf004e00a40a5820f0d3a3952192c00300ae013c3d387a50c8a19041e983cf07920f041928027005200940a587d5041e1a7422d8c0f178e35a45b989d7021a11146ec8541093d0c9610d8057009e1e9c3d286450c660f4c1e080b7005e00b418b8817031202d434e8c0f15da25ac5b880711b1e350c17bca8905bb003c94140b79de6086c02b804f0f4e1e941e983cf07920f040a580b7014e099414b81d505ee088c34e8bc7106636947668f1124ee12ac2a440b780063bcc05b8dad080e03243d78066840b0b7434e40a3997a049457240578f2e1ee432687a70f42013c02b8713064a16a4744820507a60f3c1e483c126ba099438884a5014617c441492a90cce05342324205864a028c32686450c764c8c00d824b046a0c9432687a70f42013c02b87130e2208a41028066864b3aa432687a1009e1e9c02b8711094a1c4c1328669064a275454b43258146199c0a6c0910f963c7205bc6450c660f4c1e084df053a234202bc65b00ae0f4c1e786690431015e4ff836300ae3c9438f87970906196c3338eb680af3c9402b80b706c627fc38f814d0ed61e943d1832507e233c4681841719f21d6432d8f1087e3028c04886450c760fc4251432580ae02dc79283630de2053405187a70f4a1e8c32286330d4a0c9468d8bdd18b633a426f808b13c62682192c057014602443d186450c760c942428ccc864b3c944ff83630e3e015c05b86f10e4205343b5840b01461604220885711c6199c05180910f46191431d84a3178a0c943b6444181221e8c322863b0c66110422183e1094633c461d8bc509be022c021899686c7191405187a30f4e015c4ff80910c76199c25187cb19fd015e4ff8f250cb6015c38f8f1480af015c32d8645014618ec0488667094627fc33487a70f4a3c5476087cb1cc6005c67e8bc306c61a0c1f4414d8cce3c9405180910f4e1e8c322863b0946053404086c10dde33fa0a6c65b0c8a18ec7928797095a12943b589ff0c9e1904319848317a23adc014814d10951b0679289ff0c8a028c31d80910946211c02b86690cb61e5c25687cd094a1dac02787a70f4a2f0c67e8c39189e10bc21a88590d82) (ReplayFast.packedGroup 6 0x1d740e7442986ea058220fc58b0ee90e162c38384883719b4351440786de4d821fcc61f0c4a189c1c18bbc87e317641f2c8f90ef90f5e307839d873a1e421e9c49117f50f3e1bb86df0f090f260fd868918e6073a1e0c01901ad0ec641b811486e70dcc3c2436384660e4c11a43258cda1ca438a43178bba178c28d430380d60194180c2bf01690bf631b815f0a6a037c06c83330fa90b5e356849708ed013e0278b948563013c54c42ad809e1dfa13ac04f0b4d09260278b908423013c17e4205809e21fa0f2c04f0c9105f602783d682ef1cdc39982bb02eb0924119414f945e0faa0a6c545081d052e23e80cb894a11da050c0a316c902460938aca80b74afc0d2405788de195a027c05b07ba015c048804f0f4e1e941e983c91e3a028478a8f290db2195c35686b11e4a275413188a28143267c05080570f4e013c3d2869b086a1a740f887a30db205f43a387491cc63b0428f82d5016f005c052c91107d5028602b804f0f4e1e94322864108aa1a6a040c4c908f5016e322863b0122016c4cf84a280b71b6402d80a5029a05f44ff8f1500ae2bac21a8d7d01020f4c1e78e630432028405b8937103222a441f8688816f1e9c3d180b6814b02944ff883f010102960658ec113fe1e9c3d287a30c8a19046818cfd014a1ae421a814b08ba015c02787a70f4a1a7444d81f110fa398a0a5c0a513fe1e8c3d28d030f4e33f435c80cb00ae013c1e983cf0296081478a414b9d1210d476086d91cc607dc43e40cb8db227fc02d817d1e2a015c1ed8091009e1e9c3d183d3079e0f2410c80a117862f1438f86b91e4a2dd48e782628193007425140b78d7a1aec5ec40a7871e1e2a052c05b00ae013c3d387a50d36332c1088f1481433c546be81ff1cc5023e301838f09b9023653f80e31365021e56b8b4d024a32b2041ca6f161604a4582408187ca020202dc05702963c5402b87a7009e1e9434d86450c8211544338ef300ae024402787a70f4a0f4c1e783c90782000c0418087011a016c0a586551d3a1edc74d80270d3a226c0648d9303aa098c25580a71d421494033408d810e00bc0148d8f0c8a0f4c05a8633078200b40c48057009e1e9c3d283cf06263a140468425083e1a6c3708e7b07f20c0c065897b0eb61d9a046c087005e3a141e783c1005a0c4c0148d8f01060f241e987b71de6015c02787a70f4a023434e80a10836029425680b71d010236043802f1d0a0f3c1e0802d062600a46c78ef300ae1e9c3d083d3042e05d405283b1095a1c5c740408781063bcc02b8091009e1e9c3d287a10c8a18ec046869d0d36023c016802902fa106c20f80c90762128c38b80871b623c64790892f04e612b461b4087879e0f040e383130f4e1e8438b8633031202943f081771c1636b417f808704e9023e02b87a7009e1e94046869b086a1a740f8808300b6195404780251be23a94066c55705fe0aa2047c0830caa016c3d287a7009e015c046869d038e191431984db0762364c0538c00811b020c02b808d00b6052c74d408d838e020c77986450c8218cc1e983cf078200b401487d5031202d410b808d0836107c189808f019a36146a18db103f60bfc07dcaf3173a03944ee40cd879e0f040e38313019a233c06981fb1aea0bfc6a540d395fe2f24039896e819b0f3c1e081c7062619043ea80cd01a61d8c70740d385fe03a40738d7503f626da066c7a70f4a021c6428b990cfe321a043c0870f4a12b416b87591d4a3c8405bc6af10f1023e1e783c1038e0c4c31981890f4a0f4c1e48da5178e3c4405282ff010e076c3ac82d6811b0f4c1e781c7042e191401480b5005a020c0038ef300ae013c320863307820c4c0468545084a15b404783f90606032c4bd8657016e3a946d886af095a3c8205bc633078206243d282ff0eb61d9c6c2408f80ae0f4c1e783c907822f1c6b48f1105fe287495e8dd8811b0f4c1e781c7042e00a431983c1005a0624041800700ae013c322842b09be02348e78e9a811b0f3c1e081c70626015c1fc8429019a25ec7078d7501d207ec57b408380ae1e9c3d083d3079e0f0410d808d011e00b418b802901060c0438b8175084a4e5410b8313014209a46d280cd1b61028673d80cd1d09020e047821b062e023404182391de61e9c3d083d3079e088c41c88450142355405b8e7b042e0fc4158841b0e2e1e3474040b7812239f402b804f0f4e1e9434d817d086a261c73540a180ae001c0278657010608e4111883324d6023c10d8317011a0f241e9809104c6191432083cf0142085c05b83f1056211740e681d1188207ec3b28d74816f20e46b4899d104e3762050c0830472088c419926b00ae013c3d387a501a5023e046808300ae052c05b8025011e099405040d38d3a07c40e640a18472088c419926b07a60f3c1e483c1014239ec5e381d105fe3c42050c21b07920f4c048826300ae013c3d387a50f460282047c0b7004a015c0a5808d04360f241e980910106098c11c804f0f4e1e943d187a1029e03ec38b808f010a034c43a81e51d9a0286050869c83cb015c02787a70f4a079434d8435082107961e983cf07920f045e385491e21034e1e4808304723bcc00180570c7649d4442822503ca119419e859b08fa050c0a6840900ca058406982d081f7053c7798057029627fc02787a70f4a191431984d901f60ab4452869d0d36))) (q (ReplayFast.packedGroup 6 0x44e32186350c8e18f45e885211b41030e0cd8195032e06640058003003a006c00c80c312a6250c4af8113017a02ec4c6897f0e821d0c3a28993132a0c9c2c283650bb2078418d813d1322049c0a88e1b1a9a385440580a5113a07fc3b641e1833606544af81991286065c4a983cd078e0f441df8103131e03946f48d491be602940f881ff03ea2f1c32a8dea8227066c06181991286065c4a9801900360074001800b079a0f1c1e883bf1a8a34e46e58a8f1386078418d8113131a174c2bf821f033606644a1819712a6062c4d789dd064607f41ae8115054612ba10fc3a707520ec40a941e1833606544af819712a604f44c881271b71044e00183cd00320f1c1df83d100362a3c6a2800b018600746e589b303ea221c0f881ff1bae19c40f5826503fa066c0ca895f0332250c08989c31a72065c4a9818b063626342e987b113ba49d41ae819f02a6203c1db816f070235fc10f81e11b8d270e0cd819512be06644a18103131e03946db49b3878e0f341e883bf151e26be0cd819700022b3c95f847d13b606924d2c46b00d121661b2877a8187030c00c8de2818700744d28199032a270c0cb89af0032006c001800b1366216409d8a31024a030a42cc00b0006006c00c89b3033206544e18197135e001442c813d1482049c061ce150186277242cc9b30332065c4d789d510b2030e061814e90b30cf41e683d10332286416589d71bd2352442c81f1041e086428581a70ce2196c132881b0cae49d411782271bdd21661e683c707a20efc0cc89e103fe07d45e388591bd5275e0cc8a21032a270c0748a3f00020dec95f89d703e227744f18e3713db0bfc72e49e393a207b24eec001257e066c0cb8acf035211f44edc23900d1275e02681a71a9d274632186350cee15c24d9cd591c7e26cc4e889d51be600041bd804d03e207d40ff8e691d6a19c40f682f5143a15142188eab0aae3aea4eac199032e26bc0ca810302020c6c51e80c3059628624e8c199032a270c0cb89af027628c40928e1a936706640ca89c3032e26bc09e8a41024e386a4d2c019003600740018195033226946ac810d007e37cc081810105ea18ec2a28d59021a37cc32183cd032e18f41e88e69041e0aa454a8eab017a15942a18bb4934b002c001801b134a066c0cb87bd00022b3c43792bf08fa0fac03480c1047206a24d2c3cd033606540cb83d10332353c086803f1bd204044d28a77152a083c0e9809513662aaa4d2c199032a353c0868de9020200fc1e6819b07a202ec4d28b891642083c0e98095182626ce0388d88934b06640ca8101079a065c1e8863b0596083c09d8ba715ee049470a49a1a52e4afc1f580c1034d029605e80bb01490c6e321863d0635267e0cd8199172e288401f898093370bd499d49978f9e1eb24c3c43f087235724bdc32d03d925ce198832903d925be00d934092d70d140be49478cb22e7a49ac4ab139124be25892c88bfb0acc27987248ae70c9c2c281170bfa02aa2b7c5730c5e15ba493c32b056e074c10b4769864e1da230bc6170311245648a82d3122341841ca81870ac6244248ac39b0d7a061c488c60b0a3923ee24988fa921b1944484c1ef03da0b3c1698393056e0cc4174817c91df163c2c3843091a319dc01785c10b7e181c2b081bc919f18b431c84de84bb17842de425784ba095c0be48cd908a22e2458c4c908ed22960de83d70e2d1ce639c8b6b15a5228e01386751229226e338869e911f1ab42678476862300ac18881ee90ff11e427d88798c0e138242cc67103d9215e2ef87848363000c0d881ea90971e143a74579849608cc11a83630af10f3e2f483ce908f18243c846458d620e6432243cf879e1e141b68234873b184c1ce42bb8e221c6c15d8ad2902f1ac423b85a5085e06f43b5c6050ed51fce3088bd48af3006c12585790fe6205c0e2483f84ca08ca40bc367102d20de3578232904f1ac434e82330726205e15b817c900310fc1f447f38496006c2bc833103891f962c385708a4b00bc29247e1804e19d414981ee8f9b178c0f247cb840e19c40e0800303d91ee601781bc8f5f13d426f47ab8fa621ba3d3c43b07d1011e03880468f4b19dc5ef47a3821a01323d0c6070c1a1472371c285004e1abc33a86e304811e5e11b836904651e3613b82c104651dfe35786750e351dae2c482ac8ecf12b4234475d84a62174034806706d604dc00c81608e67123c22481e48e431ac438cc677005e08dc371c1eb0dc308cc1c886d986561a0a360c2370d0608ca35ec39b01fa18440c446b7895a11a499f807e8d3b1ac411a4683857a0da40be46558ce21a82324c1eb03ce1944322c391046d190601381e08c7706540cc86e28c6706540cb834d0275189e0cd819503c116a600f83f7832e06646e441e1850a02520edc52107d9034e0cd899b032a258c03b89790b02038c0ed810d01c2190c1e68647077e0c4c0e981df03c2034c0de8045131e115439d83f68b4f008406c43f7832e06646ef802101b23b5c2a885810c86066c0ca81970c8e06640698d73007e0434022898f12c6377c22a816507ee38bc06b82cb027516060cd8195033229444a380731395151e29a84f90e6e136414d82c70c2a025229ac4f90e060aec39b45258cee10ba24fc0f1082a1fcc43d44858b0e111630681e488870e5430581390309110693592770826) (q (ReplayFast.packedGroup 6 0x2b1c279819515321f0c3cc85f7135a062c04885cb1e363c8c38f8f1302da29841938585134505b60cd819712a235e4020803f157e1a6454941158336065c051812712a2054c56384f3032a2a643e18799022a17dc4d6818b078e18f4376878b12061e1404885cb115e161453088fd11f2240c0c581970b961dec457835f0afe2acc3a08ac282a706540cb8a990f8604540cd80a3024e25442fb89ad0c8e0f4439a8ad30dda19ec3c588ff113a054c5308a5502cf2aac5494153864e16143b64115832e065458240a3832a065c0a98b35022a32e4051838f07161f0c2ff8c208147065c0a98ac5032a2cd432383d1022a32e439a870101460d942ec86ed033228dc0b38cbb0b0a0c9c69f819b1312062c0b687c30c061e2c4818905115e106427482a719621c0c610416d8c8e0f4439a819b1312065459a818b0bfe1bfc6108cb1054e180427484dc814f180c0534169939e1db208ac19902a628dc0b38cbb1a7e065c562819b1312065459a818b078e18f40b48785014503de0b684f3056613741db814901aa280c07b8165022905b6159816c82d30acc193836502d205b60b6816b076e035407b416986ca176427982b30b0a0c9c26e862b02d20df407b41679a7e054c0cc8a37032e066c4c48195166a2bcc0b38323063e2eb46318a55153232e43e184f30c06066451b8197158a065459a818b0e821cfc65b80a30ba615fc4dc416782a62c245798171033228dc0cb8ac5033626240ca8b3503160edc1068a0311f2059c5d6803f0ffa189465b416782a62c2457981710336262452a816709e632e2584c195166a065c582c38f113d2bce0cb8153158a065459a835d06ca318c39f80a282cf066451b8197158a065459a818b076e083450188f90c4a32dc2e9857f017a13740b3811495d7035457246258e7a028c2ec877a82e3066c4c482af05662eb452a8cb882a7066c0ca818b139a05c4092835712ca054c312861f0afe160c2c28b5b168e2d8c3c388e915da106415782b316022bac5b04aed832a0c7c3a08b2291d3065447b873d15d91e1e0ca819711d1054e0ca8171024a065c0a98b010f0e227a571c323055e00fc1db80d501591e1e4e68323033606540928965055e00fc1ab818b0c8e0f443cc838308320edc48280d5015a186c279878b16c21bb439a4153832a05c409289cd15c6054c193831f16c62c8c52a8b610bfb06540cb812515321f0c0cd896509e60d5c32183cd03161cfc3ba8a5916ca19ec793877b11e623d43a888af0f0e17f20a9c195032e054c474c383113f2a643e1480f8c6a0efc3c94701878e18f43c245ff8c8e0f44380873482a705c40928ae3033606544b2818b032e0f1c323863d07a2054c15382b316322d8439a8aeb0dda1c0c3808b4716a61f0c27885ff0f0a1e2c52c88e882a705c4092819502a62c8c4e6819b12ca062c5718357095e0a8c1db80d515ca203c20c889f11ee2bcc3a18b5b0ba613ba0a9c18b02e204945718357095e0a8c4e680bb02a60462277c0bd023213bc2948033159d2bce0b88357024a065452c8aed8ef62d92575c64707a21a5c5694ae5808213c40564ae3832a1e7c3ce8b6114aa2d8a0a9c19502e204941e3863d02a61e6c3c28b6482a705c40ca8125139a066c4b280330f7a21bc0208b4701760d5c0c58197076e203c277808702a62d6c1f38acb87de3afa0a9c5d302a505c631e83c7032e05c43c28ae4956f27bc0564171832a065c5408381139a0d6455b8ae3064e16143cd81970336255c0ca8a810c6a062c32383d1077e3c6c3c887c30c0605c433d8ad315c20acc38f888c82e3065c3cd819b12ae062c5658ae1056605c2565c195032e2a04301864707a21cd4376878b170e23fa55bc9cd0c860f3455b877495931d0456e4ab7832e066c4ab8d79008200fc568869915352aae01f8d78953318d41df879094df066c0ca895d05662cda530c195032e2ce40938ac8812306540cb8090935b06540cb8199135a049c4e04a5b95c604945b14a59824a17645b249cd832a065c0cc89cd024a26d252ac64707a21a54569409181222cea528c19b032e00740324a4f8bc20582214c5e10851290e1a282d094830d0c16840d18666034451fc593024128f614281ea94631abc38a4a2984de1bda510c017090d03f607e8611030914fe35884768a7b14f429f81e4943f124423c4a198d5e0a3411b45778aee1dac5c94a15886213dc0de4a13a5b60892508c47909ea11ea064c06900c617740644a0d887e07fc49b8687141722a440c46fb8df613e439b47a780221e9a4ffc4ad262527f61a6869c93f716dc28e49e3851209e40be49e18c9a1d1c19a874e93bb0b4419482d29217124c23a483d8c5e18c40de883d08591b661c881c50db2242a242c4f5062e1474242851a93b71ab423d49d787a6181c23c49d58336065c1e386470c7a0f44251806904c6270e0cd8197003601924d9c2ed121526be31e86470c6a190c5e8845d1a8210fc0614995833606541e883bf0136025c0138298932706540cc8c8f16be038c530498d82020414016856892ff1cec6d74953804a025a4a1c54f0aa23832426cd65087a3bd2405c19b032a195601484c9012d0ec632d869e87534c1c0d243a783ea21f218dce1f0876353210fc43b018507f60ca819910990786747843b1aad05460cd8195032e025404d8003156d) (ReplayFast.packedGroup 6 0x17f43ff40a58336065435c80f7024a25941ab89cd01461ad4321818b032e191c3d48419041a0edc42188910ea223dc9a38aeb168e063c571835d014a137452c85d70ba6021c5ad86d307de1ffc22e867b0f8d029635c80f7024a06545a3835701461ad430c83610e461ffc052877d014102960ca86b901ee04941ab89cd01461ad40cb86d50da6020c5a6824309d6121c51080a486c301bc0ca86b901ee049431a81970c8e0efc37684b316a6138420b8b5d0bf61e4c3e1435d831603dc1ab820d031e066c0ca86b9024a1c1c4b2418f8336065435c80f7024a25941ab80a30d6a065c27684f3010e1ffc36983f1014103de35c80a3033606540c581970c8e0f440cc8929166a28dc4c4835d031e0d84380879d0b0a198454c87c3071e03dc65c83b50cf61cdc35385d919621bec32b45d983161ae40ca8b35033626240cc8a3706c21c043ce8585031e0d740cb80a315321f0c1c780f71972180c35a84e900e61c1c1558bf10daa02842ec88af17dd1c1e3d489ef01510ed63ce86b50f6a1db465e88e50daa10641558bf086c31ae4584818f06ba066c4c48199146e065459a80a30d6a062c0cb8a990f861e643838cb9056603dc20c861f0afe23dc65b877d0e7a32f20c7c35d033228dc05186b5076a0c9c18f870118c61cfc3a080a1196e02f40c7435d8d72028c1d683af06c20d740a3836517e2318c65e86d5197222cc0cd898909e6066451b87bb0afe161465b87410e0122ce5f880a30d96318c0cd8989033228dc49483cd07a200fc0208bad195222560d58b77043122363be84ed18951f1e15984f30f8d21860cb819b12ae2b1435c80a305560acc55286d50ffd216627988b310c51dde0ca81970d7221640b38127135a066439e873f01b62ccc05e8de282cf1ae442c89ad01461ad40cb819902ce1cf439f80db158603045594167832e066c4a889ad0c860f3404885cb0eee23cc3a887750cf6218c563869502cd216605186b90d6a190c1e6819b032a065c0cc81290256252c4d38859150e0d643bc88f30ea21dd433d886315061a545558a6c90b306540cc8197134e1cf439f80db14fa29cc060c0c11bc51ffe0ca819715c204945b047258d72190c1e68775139a066c34a86930e1635e401f804513211c2e0ca81971536049458047078c860f343ba819b1312066451b869515562eb2382c6a710811c0635c87011975028635c8195032e0282380c195032e296a37fc1950332000c08146fd8cda28d235cc195032e04fc71946998d4e1ca433687128c4b1a9c4a34623899e276a30dc3d1077e0a5c33a829c8c03191c1e883bf0dfa1cdc33882988bff0acc39145f387be0b4c32b851d061e27422c1c6a9093211e2277c6470c7a0f741ec84a287f3386c321864706360e3622a80c28717204c70a40a3832a065c09f80a31c6505c67108e2908fa120c5288e1a82db12ac0b4c269152d054e256826f152d045655b8894814705a40cb80a3022a04ac0cd81950252252c0a98a8309e60acc3cf8199134e062c3808a870b960d643bd88f5115e15fc2c28a7d150a1d0454c8a730f860c7c1fc4169814606540cb84ee82a7028c08a8129025606540cb864707a21cd40a985f50be61f0c37f8a7a82a7028c08a812b025205a40a98195032e1c0454383590b961e6c0c589b882d306540cc8197134e160c2c28a7702da2a120a9c115032a028c0958129032e191c1e887350e022a1c1ac879b0dda066c4a58199134e062c30d84e909e229ec53b81710e0605b43e18a71150a0e0c153832711190456051819b032a062c0cb83c70c8e18f41e889ad022a29d44ae838b02a6298419381690c3613cc2748b3716621cd40b887030f0a1bb43e18b1101220e341538365111905a60ca8115014626b40cb8a7502a629842c2838b0b9a062c0b487c30bea12de45788e306bf1d4c3b441698c6a0efc3c9838b014626b40a98a610b0a06540cb811514ea17340c5835f115e238c193864707a205a4569867b0ed905a60ca81150bfe2cc4376838b014626b40a98a610b0a065c53a85cd03160d7c315837d10be4cc445788d50336257448f8643079a191c1e88b3714de05a43928ae50cfe2cb457a821908ba116c335840b0ce612dc03a8b110e0e195a2ffc6ed0716028c4d6815314c216140ca8197022a29d42e6818b06be18ac1be88af11aa066c4ae891f0c860f3432383d102e21c143858b3714de05a43928ae50cfe2cb457a82190c4611721afc0a302a629840ca8197022a247c1e3863d07a217cc5988171166e05a440787050e1e1c2c3c28f1b1e26024435c82370cfe020c32b8af5035e098a0b4c67b022a065405189ad02a629842c28327032e29d42e6870101220d940b441718c8e0f4437f873482a70e2c0ca81150146065c0b8835f02a613be2fa889e871706540cb8799113d0d7e0ca8115014626b432183cd0b062cb43ba81950336257434c8aab15e905b632383d102d905c60ca819b12ba191c1e884f309e22cdc596816d8d262b4a0a9c0a3032a065c08a8a750b9a066c4ae89ad0316191c1e888af10c218ac47a9347274e0df43ff8153166e2b4c52a869315ea2cb41578ae482a7028c0ca8197022a29d42e6819b12ba26b41598195033625740cb8a7510b22cec39e873f16662c7c18f835d15ca13ba08ac3c70c7a1e1408a819b032e028c093895102a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c53f40a581461ae40438091025204ac05283830bea02840ca8199032e269c2c2879d0316217c9c489e4814b065c0cd8195129613b42798a790da62a0a048c0a10f3a021c35c80a30d6a066c0ca818b032e26b42c280ab024e17344ae8a990f8617d4052804109e2029c06088af075e0aac47a877d01061b5404840a5810e06540cb86b90156049c54c87c30bea066c4ae85cd014226b42c2879d0316029427684b6814b021c35c80ab024e065459681970146198448f8a990f8617d42e680a1135a0c9c2c2879d0d6a190c32383d1165e029405f83e101821b1c36980910f6a19ec22991d70e6d03060ca819b12ba062c59b8a6f09e6045205fc1950d72021c05581270b9a02844d683270b0a02fc5658b32817f02f408c8529274e1fda052c195165e2cb40cd895d0b0a1e743218647007e00cc57a8acf014a030422e88db07de4e9c59980bd0a5102ae35c8087135a066c0cb8951015601040198abf017e17242e38ac1159e2b2c56140bf810e1ae40ca819714ea066c4a889ad01462a643e1838f0bee028419385850f3a062c05f80c111c62394457841909da13cc5608ac70dae1b4c12d40c18b0a0d7a05fc1970336254435c8087135a02ac0208abf007e2a4c0ca8a7501460acc15582a7158e2a8455486970d920302055c195032e1ae40518a990f86021c53a85f70336254405089ad064e16143ce86b5031602fc07b8ac701560ebc1558aa10dae1b54560888d012102ae0cb818b135a066c4a8819514ea17dc07b8ac7071e036c05540f7856613cc05540bf832e1ae40518087135a172c2e485c70b42167c0488ac115863bc4782874309220d445598ebf1bc602fc58140c1832e021c35c8127122e028c1e683d10432085c33281d70cad02ae060862b06fa02aa06dc19b032e254435a818b0c4213b456086d70da6096c048841911ee1df2052c195033625740c5867b0d2e0292053c04109e20452052c859166d028605380870d720284093819502522ce42e680a30d6a065c32383d115321ddc3e180910bea0d943be88eb271202941d58a6f0f161a543768736814b028435c80870252049c0ca8b390eee02441b285cd01461ad43be88f30ea2029c0cd895d0c860f343ba867b0d2a02943938b36814f021c35c80a1024e06540948b39033227040cd895d0b9a028c35a8af5064600fc3bb809106ca1df447882a326aa1ff45998741163e02ec16c40a589e613c459b86931659028604386b902ce06540cb8a6102562a12043c6b90c860f340cd8197014a2b144ab8087055e0acc54d87ff01421c0434a87748143028c05280870d72065c562819b12ae0acc3ff80a7055e2a6c1538aad076606545408199136a0f341df85850142045c07080e3137a2aea050c0a5010e218405081970336255c1558aa501461ae456282b30ffe1b5c56b85d5075e1ad41f287f6818305940b589f5022d029e0cb819b12ae0abc54d82ab154a06644da83cd07a20104568869704be0862043c195032e02945408199136a066c4ab8ac512361ae405183cd07a2021c053816501820eb41aa8353154a2ad4365873f0e02161406d8117007e010454d889515a1036e0518197014a021c053806f032a2a040cd895700e22ab40398adb041a2b140608353156a1cfc38086b906aa2a9436a87ff0f8605ac07b83810d6a1fd43fd93890ea2036c393867f0e15036e0cb83d1077e1e243c5875b0dda2aec0e9829e814f021c0cb80a5158a1ae40cc89b50336255c05180a7007e00cc54d9301103a03041aa833f06a62a940d28ab50d9609b40d58d89048238ea060c199032e02944da808701821c04193879d158a06545408381031612bc44e8199032e02944da80c10e0216140ca86b915321da43a987c2818306640cb80a5136a1cfc39e8ab515ba036c06040a7810e03dc0cb80a5158a065454083810336255c0c580ab01aa063c38080a70e7e2ad469f8353076d063e0cb819b014a255c07b80ab01aa021c562819515020e040cc89b50146190c31a83cd03160efc3ce83270ae60edc07080e301ca0d5455d8adf154a0c4c2b686cb0db617ca053c199032e02944da831f0e7e2ad2043c0f7032e029435c81950336255c050818f0baa17440438add014e0d5c12180aa86af06640cb89b50336255c020803315a22b3c5654243832e029456280a106b2028c35a82430fb9029e0ca8197014a2a040cd895701460f441df806f00e22ab4053885d0539029e0528197032a2a040cd895700e62b6c0388aad0d722a643e180f7158a028c35a86ed0e06029c48087fe848723e43bc420d8e1e203a0c7c0a1032e029456283590f3603dc0ca8a81070206644da86b901461ad40c5877d11ea23dc20c8327063e1c0455a8a990f86180c457857f159103de0cb80a5158a06545408381033226d40cd895712361ae405186b503160f44314862109da13cc27480870ffe2b6c36b86c70da6028412d877d11ee1064191832715361c0434a86fb1081029635c80f7031e08343c380a4841b066c0ca86b901ee049405181970f3e1e6c3ff8b650da61b54034418f8336065435c80f7024a259415987ff0146065c15580830da21b241538b19124621743008656814b065435c80f7024a0d5c4e6818b014a187c2bf858516b61c04576841911d102960ca86b901ee04944e680a5064e0c7c3808b230e4a) (q (ReplayFast.packedGroup 6 0xfea1d7c42f075e06f2098c16502620fea4a8d31901e10ebe40584c9075e22c23d5c015087e07ec08c87ab0f45251e39d908c822f1d3408b874891b3120c46c492992e6013a493c3970f25248e26a829306ca1f8248fc74f0e8e246e19a841e8aef1ab42bb48d991b20fa248bc2d50e9d241693a8b40920709ac5228a9c920312b447848ffa606498a47ec4a508fa14fa47cca0110dd23de0fb88e291eb004421f8ace91ab10d428f83ea8f1323543c448f3847e088a28bc43f021a07fc28b48f184de200a476c43f0f452166330885891d7198432d901891d3282c55748d589062352472c26f044d233633088cc91c7291440448db89a613040f248d5908a4aa446c857c919b196c90f4787847e1e1a391c8cd0e45229e11f88a691671cec82748a784de2e3a452c4d50526228c39980988263201409845ff88f617fc23c48a188f611dc44fc46b0a4a1dac136489d887a04340fd804c912f07ec0e6489589564c4a448c39503092236255929e81471c7c051486190c219ac331915a90c347dc332913a8ed3199c3b4480f8cc2203a42fc66110bd2176330885c8d7310e435c480f8cd2203a42fc65b21a9217632d91a690b3196c8ed48478cc2196c92048438cc2196c83f483f8cb61984917480f8cb645b23ddc1650f751ffe334866722791ff6334865b22c51fee30a81848fef196c3309106875307dc1d485f08feb11f4581414f802a053a1bac37504691f7e1608ad28e1f10e438747dda64e10423e5c47d160d1f1e13284a510051f0e13988028f77155c07847b9802e0054820472188761c823dac00f0df51ea611f8a128f370054827478b802641ba3c4c23f103a20e43c3c8ed2559032e23e80cb08211dfe21c887b10de10440a580f28efb4c0441c8a268ef309bc2588a568eef08fc513476d896227223b4c65b0cc2480a3acc1a508a617c2399c2c304311cae00a87258a422c0a391c1f7155d1b86326864b050a0fd419386e104811c8660d87a68e3310e47b7421983d607bc19582188d9710ec365470f8a420faa363c43b0a421b1a385c43b08211c1e21e8c350db11c0e2d193128e0310e460d80f28def10e45e740a38dee028c2f846fba5062612377c71f047e2832371c521002e07fc086843f02321eac02646db801e004c7a046d9802610f40ff87a28dab154420a46d38e76454a368ca2f02310e7e1cf81848a23225c28845cf8b46173c28846cb90e61ae2364c52108720054363c3eb13621ae235dc439257e4a5c45392ad01e61aec34346b98aa2104a347c30503dd19fe14381ee8cfb153c20a45eb80c6019c2f581608c93181c5f1463f8a8a09b2315c4350a8a090a314c15501b118861d981e5097211da30fc483167d1866326834905a60e6411b461786860dbc11a460188f611dc30285dd0b7917fe26283b280d7018c4f8806a8bfb0dbc13145fb866616343ea45f7832e066c03145f5860a07a22f9c4770c0e16f20c6c1f1034d023e0c6808e82bf057c03545d988762b3a2ebc63f0ae1174609b85d0876712341d945d58876104a2e9c3910ba5172e32585ca8ba70e4c3d245d186d605822e5c55b11de1462222c47b14221112126c64d0c960624126839f0e3517261cf81888b8f12fc39583648b8706640cb80d6816b0ae405a45c18ab6113c12145a1850e1e5a130c7a109b50966130825902f915de263847b0aee11da2cfc30f059d15fe13585f08ae70cf41684529805a113c2af843089e3176c2f1847889d7193432584ea89db16c42b844eb889e1a3c0f286090e2113a621c8412896f006406e44b38976123423b449790e2104a243c55d0a3112161328bd688a708e441f4441890a11ea20cc3ed136210521f8c5db03c90f962d192ba876f0d3416843b584ca17c205bc43b03ea02da1d9c49703c90ebe3b5847a875b1f5499a83ab8b1a10aa1d1c4a5183d0e1606b88a101bd0e0e123827b04650e061358bcc811f1e64047419383261f1a1bec39112d504a6332812886ef00744d743658ce622921b0c01713410d7e33486d886bb111c39943578e321e9217ec01905f9036e27a80da81530acc05443558922275a1a9c2830c910cfe39087a4864f009c51e43258d52287a10ac6670042150412a4213842a0f2c10943238d4e0c9218fc6e30fc10c26302838485b3197c3e542b5850e1dfa155c34d02850a9e3398b1685471ac423c40fd873603f20fec02d03f909b633b87b884b719944b7424d8746185a121c67717d908361cb884683571ac411b418f80560c220b5c5ed0fbd059e2208688825711f423b41298d5609340df8233124e0b3a08cc011087e0faa08bc377022b17943c240f787b64d9a079c4390af9036e27b8ae8818312c41398834817f0d0c4f140a989e602a407985fe8157170c31685c0814f19d4015827f03dd02962ab84128147230c41240a1856a0a5a048c6510c961224202808789ee11da041c195032e1ae444f80a10d72021c0488129032a06640cb812b134e0c9c2c2819b12961e7405186b5031617d41c180a5150e172c1ac877d11ea23dc457841909da13cc1558a7915061b5c04140a581220e0c04385f501421ae409481950332065c09589a7064e066c4a5879d01461ad4321818b0c8e02942e485c714f229f436986df1506020c15983550f8e106433d867d120a29dc3c5878907de1bbc3ac845314f6) (ReplayFast.packedGroup 6 0x11542778635077e4d4427086dd0cae19c43c981690dbe368c6b38ecb096210ec36646df8c8e0f843218455130e1c7c4088c310dea339a36ec6470c6a13841f0864308aa066c0ca8ed31ade36ac21d86d790a21b344ba807712bd1b360cd8195100d05a6323863509c20f8432184551b4e35ac7678f17087612c44084007800e11f41e383d104c6126436686dd0dae2b22003c3e1047211f431a86470c7a117c25186b504be094c36686dd0dbe1b5c0b480f7000e38ec722816d15da362426d84ab152e099433a871482db18d40cd81950c8e009c04a809705261362003c0f7033606540b68653000e245c48382930129241e376864707c2190c22a80070ca6117c31a819b032a136c38a826512261a7c4c18921120e24b449580730151260e0f08987152e368c2558eca9227005c0f881d310fa244c0f0491788be18d432383d1077e13644ca829d03d607c4956887d103a206c0f092a924ea241623382251093166c19e808282db005c32183cd0cae19c43ba8849160505a631e864707c2117c25186d70dbe1b74366825304be08e423e83bf15d62414050816d094a245c71b8e3b02d2362248bc239002e119444092bf252e06a448b83ec82db190c1e683230e2a19cc3ba816d002e2ba44c18225067a020c2cd88492531260e00b88391062211495f83ed0352147c4c1416d9c6e38ec6c4816d1c89241631e864707c2117c251825304be08e423e819b032a2bd404d809704ca00a45808e3b1a9e24141114b01802e2e3c5744af588fa191c31e83e108be128c12f825315d61354252847d15ea353c722843b0b892bd6252847d002e2bce95c846495d7117c31a819b032a191c1e883bf05322bac04a809b00521362575c239079a0f44576820f15d52bb671d8e5902a63622575c6350c8e117c26f83d1077e0a641e683c715d63a7c6ab87b71b2212b413981f516f52bae57581531ade39fc54492d9144d2bae6d58d411b1a09ac5258a8895d30f341e383d1077e355c3db81e1074d2b965718dab1b1a09ac2548a9695c712ac0a98a9704d239fa564c2391c922b2407b8d6107c2190c32384551d8610ec43e81f103fe226c7714ac99ac239241e683d1041e39c41d38435087e10ec7718ac91d850e5e1cb834e95c32efc5414add85be0b3a56dc5410cce1d3256bc2d300560ef41c9850b14d92b4617686690e992b2e21c89ba8ff70e543fd4ac98cde1a7a563c6090a392b1628e851b0b0e18342b8441f8eea107c561c5910a3107b60f682b703dd0d96017827f03d60b141b24ac190ae2ab43c247958e2613443c845e58f261e54307851c8b1b16342c985188737161c2f281e483070e6c0838182957f0cb41894abb87220c4a55ac37105a129661768a589567151428c4aad8a66146a07ac0f500112a761968a9c93cf0cb44f346f7802e1bda0afc5f703ca0ecc0af4aab83f610f406649098ca6001c4844aa984d60732520c64d0c2e2902552c2910621042e3e88845009a0fac085851f01b90e9621381fb074a23b2550c66f0cad2a762c689e69537287456682f50fce0b3c16a80c69527003c0fa930a84f70a2c13d4a8786160c3c0c24a858d620d249b44a8380560402540c30b03cd29462788a5094ff177423585be94fb1ac41194a7b8bba16fa0dfc2ed037d29ce53980aa94ef0c140158a77059d29e636b8b8a837f19a40df41b184ee06c235fc2d30d7e0b421bac375027529de1838333020129d62b7856d0b1210ba539c5bd0bba14fa537c71b0e2e19b45694a5b82761fee1cd82d285cb0b9416841b1840606c239bc0950ff60262283c5070e6d09162f381608363091452d86510c9a06c2536c02b061e079a530c34d0461296e1228277046529661af82d086c300541bd81f506c2013252bc5190006199c3b5430380ca13ec0428302818f043400680c694ab048408044418ca2110423c4a518b0e1112523c43d179d28f62ed85870c0a07923b5c76b04a928de194832f0e911dae204876b0a351f3612a84050b0e1f32491c44d16d61a6a44ec66f0d45114e0fa8a8908a60732291c43b0a451ca633987288f3f003444e46c7802a1b1a0c9c79f03251e8e00687a286ef19ec1bb467f804e248a313c6750cfd168635785a086ab1aa41aa45298cde14a2259c6ad09650c7e18f80270c4d18ee015863a8bff06640cb80d91b8516be1ee92a68b2f16bc2da85fe8757165c1d542ad889e0ab20b1c07f0b360cf40b181428b5f17fc2d78620945f0f740044a2187b64a9a13dc27b02f9171e01786771246228c2e38a1f858a1ce2508c66101ed28360fb89a6836306fc0d881c08dc3009c31386e094074a0c54449f980223dda1d7c4c900520eba4fac3dd13f10a8626482a0881b10e420649f185aa4a020c6c2d5031927be17f8a5293cb0bd44ab4759903a20a43ac48a58d562292128c6ab04a20d1c11a49d7a5661eb24e8c8b90d11273e307878e8b8f135419087e1052610bc2c485c708b9096e176825a939b141422e48ed802a23b24e0c269202526f60088f74922f147c48b48a584a612643724729914a1ca449149b9948a4b324daca4514a526be08680ee935b09ac52349a790b606924d1cbe50e9926868ec873b23d1264688a873b22092626869896f8e76438a4b5c2ff12cb07dc5f4475983ee1d6246cc86f111623624aec2ff1891255e0b2895192a2))) (q (ReplayFast.packedGroup 6 0xe477141e3840e19c40f440398c8618d4323840b087a136c22d81da806b066c0cc8039006a25020a9c4ab1b19039637a8eb5087a356205cc3cd07a2085a019d26d14a500c625086430c6a066c0ca8199006600c40f180250ad601e4384870d020615a41ef83b08143099463b4031817236740728e7104d208e411180b91b3a0394738826909423b0c31a864709b60efc05080330372066c0ca8199106620e493b926b14a6073417a8d6103f63b8c19189d507b200c4082854508260114021893e8063358401892ed133a374205cc1b902a602e2092cad90b7502e60dc84a1077e028431a864709b6039405c81250b36119c44585a91afe0bee5008d40824b08e4041833d044a20e40dc85a907ee35fa05cc239033606540cb8125095639b4513826910724aa405c895b129e054c233859b024e04f470f40b984d212ac0ca819703320bec0398a710efa02e42d48dce824b08e40928153152e119413488831cda49dc0ca819905f610440208d52824b08e40cd8195032e25dc4b0895504d204940a9c47d138504960ca8197123a0cf4092813b1c31039625086350c8e136c1df80a103720f340cd8195032e0f1c1e881991d261edc7478d910956054c4b089450036019423e87c5144611942a280e5110637bc935810505ea073c0228d5682a706540cc82fb0336065c00d806508fa054c3e240338c6a191c25084d9132a0f441df8299037208e40cd81970036019423e803307a20efc14c86350c8e13641e6819b078e06647498e9f0f6e3a3c6c8831b04e61f14503897702a701046ab403380663b4c7748ae31b5500ce31a864709b200cc0a98ae51b3100ce0cd81991d8639c46ce84b104e61df4503897700663582250c1b911c2078a20acea30e763a5a1fbc99d1a810ec60dc8c190cae19ac4ea43a79ce239d42d18e1883c70efc0dc83cd06264cea0dcc1e30336065c0dc8064863712a42568d98837308e400c8195032e092c09d833d1d4e08940dc8838849718d431e85bf0441078e02f83d1078e098c2508e3f1ab2003c02f823908fa0f1c1e8826309423abc74587bd2602222c41c890483ab12c420a4079833606544a9405f87ee0e9c23580070d620f74125823908fa017c00481d5005e00a4016807907620f74004802f0022078c9418a890c6638620f1c6331c2901e61e883cd041e166c0f18011063636246f4813102ca0cf456787b1046e1b0c13280790082010c3f7431b8022066c0ca8199159e000495f8a89255a36346f58043008a059449d41e38b36353c6a08d49002e04c419e831a83ab094c11c819b032a075432081510452078c6a78017063722dc94041e38022078c30d41d5863607521d8c6331a990c6e11c8d790022078e0f180111405078e2ec8e4483ab0f74004859b0d6207546a78d411aba354c00b802b1a9218cc6a686d7026235bc19e84b1165608da0eac63303aa386470f8d8706361b5c3d38e2b10d212c434841d58022191c1ee80090b360f4430d802b0dae1cd40ea81ab067a17646cc81311bed0756008864707c2190c22a81d503c62b3c1d886f48daf0a1c212461b8022176473644258d62191c1e881ab041a29ba1fbc00707c2191c31e825309450e9e0ca8197000e020c09e822d0452191c125823908fa18d41ee85a5094a017c1298009074e10946a78d411a9a005c30d84e108360fda30dc4a5005e00b42638d531a921f0c6b7442588fa06540cb813d07ba00241d385a5094a186c017802d098e109428e8e871c66384400886d71b421f0c77d46d7802225fc3e18f228c3718d432383d109c2106c569861b0cea2a6438943a78b4a12941f08643079a066c0ca864707a20efc4058641004a133c22a820f0dae004436e8313074e10ec7228df71dae07d417f89a6874f0e9c4cf89ed1bd11b763908e6c8daf191c1e887351aba354c6b78d490c8618d41e683bf062615c43c98d7305fe155c41a89930de23252366c73b1c9d186e1e883cd041e191c1f0864308aa06540cb86f50c3617fc43e8af7152a2ee40938e148c37394c1d38e788bff07fc0fd8e3687ef353c6b387011ab9097e31a86470cde19b427041db8336065436b41af8ae214620b4c4cf0531001e003816907c2097c4ea86dd09de017c11c847d035e076c23d851d00120bb421282cf01fe2b12110c0830c8618d40ca83c70c8e0efc36641db87c2097c4ea83c7077e16dc1a78b9a8373378c4ce8d78835f06bc1fb86df0372076c73a877d1b41076e3de87b110de49d40ed83cd078e0f441df8d7f144e221a0dcc3cd078e0f441df8e970e4a22f20d7c3e113aa066c0ca880b035e133c04d809704ca00941fb86df260220e411182211d2d06be1f089d51016190c0cd81950c7a0f441df82990ad60544041833d0b521b7c2a181af0442186c0dc826b1cda17fc6a986c71bd5186e7698d6f1bba1b1c7044221879a0f1c1e883bf1d1e355c6f786c7117906e69818220835f39d474b88ff1df505a61f0800704be275402f89f502d2001c12f84ef00be0f844ea861b0012077c0d781b9059d06be36e865682d3001c1f0825f13aa1b740b48677005e07ac0d780f682d3001c1f0825f13aa1b7433481688deb261c6b3843b1d951b7e00880151a891b763218635032a0f1c32383bf08de020c366c2b1069d05a6323800704be13bc0b4935114f105a632383e10c86) (q (ReplayFast.packedGroup 6 0xd4130c523140235fa01ac643081618d42b4841310f64bec0e8826508c60aa40fd80a10c8e030401a80ff14021bf422a81db04c228bc00587bc8dfb00e42d38ddd0c36375a01ac463006a1ef230dc6af0df9118e0b4840b0c7600e432181950c8e06646b283df0e1a186c08285451aa6104c060887b1ade4bec35781d104ca118c22d86fd08a91c3631d8195033235043868d528c37186c2a286ff0a3a00e431986350336065c31e80650bee017c6ac8735823e16fa30dc63b007218cc31a819b032e18f4209887b25f6186c00180ff1aa6147406081d11ade099435782370b7e0b2c2e18d450de2047c6ac461b918a16060058008884b35642d38d44871700e43198d4d02d200e43198e2307be06540cc838b084a151408281030a320bd4012851f1b0e16044149315108a104425284ab1c4214fc23e83e70a6e386a2c0c63b007218cc70c8427039e4b342c04425884a00e4319863b1c3202846c3841310f64bec0b48e2307be0aa421380c10b0307d47128e2b1c2a1abc5d04425807218cc31d8e19082621c495f819503320bd4167810105aa000c2c040a1832a066401280a105ea04020b4c199032a190c20586350a1215a40818025131a0bd431d80391af2186c2a787351d061e4c3d68bcf24d6129425584b1084e07447768f1f02d209942d2832308491e4e0cd8197001e204c72e461b9af200e4209861b10f516061c580390c66066c0cb88130bee385411c8580871700e4319819b032e003c1c5461b8336065c3de800f102639822ffc00304a90536252814c80670bd419e80328b7320a40e742fb83ea2fa2110c3cd07a200ac10b40b7816e17fc73c41699d963c3c2a78ef4807300e411040b783ea07ec7294039833606541e883bf0c7600e405b80250ad605a404b40b780720f1c1df82fb03fa16dc1a782d31db6186c2dc800301fe02da2dcc03905f607f42db83bf078e0d3c16982f51db6186c2dc87931a82066c0cb85231afe0034462843b023e3652291c5a90b4e36242918d948f270bec30d85b9007207f476d83dd001216dc1df83c7069e0b4c17a800b033606540cc9301118a272441481d1039e294c03b80751aae011449d461b8c763a1a2dcc63b00720bec0fe8edb0a8a1bfc2dc80b78b6e0efc1e3834f05a2066c0cb861b1aae047c28c851f05aa3a2c05b82ed1c75186e2db83bf078e0d3c16982f50336065c30d811f000e3652392c5a90b4e362405b8d948c3709a4529882524ea186a2dcc19b032e047c0038e6885f706640ca82fb0a8a040c01686ff00721c942dc47359b5e153c6cc47258336065c08f80071d76153c755461ba52617da2dcc19b032e047c0038eb285f706540cc82fb0006040417a8643007218ec0cd81970c7a047c00c801b0a86030c1e883cd041e002c1df82970c3610542dc8dd51c9e07d439282691b411c960cb819916fa276405e8a8c8c3735946ab85b98e7626d46d7458183ea0682231c19b032a260460a807116490bee1e883bf0c760a5c01c83dd0c8618d40cd8195032e191c0cc898d023e0194004800708d600b407f8e8b1cd236546ac84550b0209a40ed804112f100e631a863d007216e2061ce750e763a0a01cc63b032a06640fe80c31d8639c438681950c7607f40618ec31ce23a4c01883d1077e066414b8d9d0e4a151428982fb02020bd45298829262a104c21a8d9d1d86358401c85d51d5e00743e442fb8062000c2fb40c383fa00c431d859b079a066c0ca83c70c8e0f441df819901863a3c3db82fb04c23644255873508c6186c441854524ee49ac082841105ea073c6ab8043008a251239ac19b032e1fb217dc3bf079a0f1c31d83d10f6e07f4747819503321c32061c1fd07be00c431d8643033606540cb86470c7a0f441df82fb004a01a443384a30bee15ac22a829901861894072470d804a040417a81030a8a0286012819b032a15ac050809685f707f4018863b0b360bec3868e6d111a1514392c6ff0bed1c362cd819b032e1c243f684668e13220c445926b0e031efc37aca5326424c3a17dc0310b360bec6ca819b032e0664034847d08ce220444592970de235fc2d4801901b2362428f8a5c8de300543de42fb8b36066c0cb85a71afe01a423e846705f6222a019c033261d1bae00b81a6843f190c323840b043d001e0cd81970bee001c032421f88aa087a36ec19b032a25b40398af682a7054c738403f833606644c58a3b007e2eca36bc6df1b951a4601880688b4f065c0cc85390b4d186e25588b52536118a2ddc4910dd50ff61fe851a87ef36846b28e750816190c31a83cd033606540cb864707a23bd4426845b042e07ec4b68af700e62ecc08f84da83b3003c94341b988961f220b6c5451189034e0cd8195032e253c03b894a8073358401c8ec2806300c406981b903b2034c0b6803083b3009c46f40d38062034c01783db117e06e2069c0310c7606e42d481d901a635246c18dfb1b6e37dc6ff84ab001a250c4e440d3837216a4018863b03b2190c31a85710c8e136c1fb80d30aa735cc39d8d6481a712842d485531ba235fc6ea84ab01a5154e250899b143912862a885571dfd0fde6ae8d991dae373c763810d0aa616020ecc1b9003607621d8cd61021a37420ecc3df006206e44d982ed059e076400440e581ca1bd4755431b9b06350450e8d7e81a7034c03689c88073) (ReplayFast.packedGroup 6 0x146c95585450a3e03b458183b109063c6a0a8c2711d7e05c4091814705520a8c2cd853f01ca066c0cb806910260284005813105f6000c00582392502000416a92bf05a2069411481f102a235041bb8a891b46363412f81ea8553066c0cb83c7077e0d3c1548069000e0b4411c89f11c7505c61388171063638ca0b8cebf0336065c0fc86331c4201a412980a102e2002c0018d4d07f223d459f866f1c490e2e78281470262168c778431b8c6600fc20a41db8c6a0f1c31e83bf04c216f40ed427181ca0aa413842fb9b12353c405821f1c890aa60cd819700160192138c19b032e01a411c8ba884cf09bc98841df8cde189463a41b78d4e475a072c33d05a20bbc0724149a5b6289a072cebf0c6a18f419e8083032a065c130813b0b7e00d41df80e50a7e1afc34e8239035606540cb813b006a0b4c17a82d105aa0f7c04181470c6a066c323864103be0a1c00484e1001606dc13885450636255c9408e1481cb18d431e833d010606540cb8261027616fc16883df03360f441338e8700d2001c03285fd0d52198407b8657029219c40724271805e19dc28c81bd0e8a11c407b412f82ca04ba133c33d006a0efc0e386be84c3020c31a8195032e18f409d85bc84431aa437441fd85da235a0fcc19b032e1a420edc2a3069d062e14388368143066c0cb80a082db00142fb416980261ef20a9c3db0d5e475a0a3c0351c2103fe19e8a128187196462c403f832a065c01f40a180ca017c2fb40078336065c00d8813000d01d600e81970336047c33581c5008b204c018403f8b6e04f201ec3db113900ee9808758807314e428c403785de170a01acd79006e00d431d80390c6618d40cd8195032e18f40cc803f1c3200ec021804501fe24e449d81fd024e39b44a4843b0e6a39a201dc037007e18ec01e80c3006a18ec0fe85a7007500f601a83d10c760f3403a820f028e00dc01f8e371b8600f405d9284807b00d40a3863b007218cc70c8635033606540cb863d033226dc09389eb0b7a16fc0fe811f007739b421d8e68806f00d431d8039079a066c1e88199001e00ec0068037007a24f405085a9041d00fe01f80390c6638ca0a3c19b032e06644a68041135103fe01a80390c6618d40cd8195032e18f40cc8043008a24e449d81270b7a252201fc03f079a0f1c1e883bf26ba01d601c819b032e204a01fc03503ea0f4431d83cd033a083c01c86330c6a066c0ca81970c7a01d4020894d12b24c04093803f12e101d601c86330c6a06540cb863d033226a44db9301024e27ac01fc5bf0d6200e440e8829039e073417a8265046608e463381a0806b00e40cd8197006a01d401f85a90032170c03285f705aa08e412984ef137e00b4722800f250103064cb804a807f01d401a863b0072066c0cb8813018239b472281f5001e051c1ef8149001200946cc80ff007d05263218647003a0e3207fc3df0072066c0cb88131c8a00242fb80ff047227c4167403f80de01d401c819b032e204c01a8e450c7639b40fa83d1079a083c37f851d0a3201943ed81810dba00fa0a3c63b1cda190c31a819503322634095c2f517d1030601c819b032e204c03a863b07b600b4004800b003a03047418ddf1d76034c72e40c1807206640ca802d07b6002400e800b02020bd40fe819b032e204c03a863b079a0f1c1e883bf0182221c17d80a08183030473482fb1c7d030636680c10a4239d4069c3610001030647c83ea80eb00d46ae81fd0aa500d601c86430c6a066c0ca8197033200d417a898d018201d406988131a9d034e0098017084903060ca8199006a0bd40828545082621ec3218635131a1ef401c800f001a004405085a90b4e38fa050c19b032e204c6df4075832a066401a82f502da041201ac63b08c600d403a8dc30b5238dc007816d006a18ec0b48e7500ea370c03cc53b0a3101d60b4863b006a39d42318039001a01d43de88c510f621bc2a284110a3212940a9851f0d6211dc23e83e715b239a203ac463001a06540cc802500f2040c2528a04806b118c0b480390c6618d40ca863d033200d42a286ff020a040c01280751b42147428c851f014235fc00687ad24d6109c0e881cf1b4609940f881f51b1216fc32f81c3059606aa050c5c305aa1c9203ac199032a00d42a28103004a118c1c581690c76102c321864707a20efc050887b0822129425584b1018201d4069829f02560fdc110845b0dfa07ec36e412b8c3600e2069c169081600e431986430c6a191c31e81db08b619ec37e85bd1df6276c76f4075894e17e40cc81950c6a066c0c583bf001a4c0441481d1039e0994133827100ee01d40fc80d312761e440a481470af625a43cc84dc8183118c31d8169006a1514050887b082212ac252886f033206540818025020a1bfc20580390c86191c1e883bf08aa076c132829f03a21abc935812b018200343d640c19baa2e8c060412b894a18ec01c83cd07a216a42e1820f05961b7411a81f51c9238fc02f847681831b5c6e58dd102560f9a050c199032a041437f80390c6618d431e92fb140207440e7826503e207d4291851d0b7e06ac16585c3136636fa01ac46302d2102c321864708260aa443d81fb03ea4bec0e8803501420304500826108aa1bf4291ce4f0b523752130c19b032a263c0388b44814302841308da0806b118c209887b0142102c32186350ad2)))) (q (q (ReplayFast.packedGroup 6 0x198c19280b90b750d1e29580a0867f07fc474898483c314dc0f0431ba35207fc89143099ed21c647b342fb889a0282178c4bf0141061e00b8013238214e483240a984d209ac05441838306061a158c01724fd0926010853904910ab6303883c855319dc1368a150c0e0282018c1030212164c01842a38cde00b417887eb0aca14a43038261142a16b4050429d8c16184428e427b868e0dd213ac24704ee08c2138c5ed06f20582130c5190c92147212fc5370491049600f812484b344d439d912e8493092428c4005800a195a12bc2d3059e174c1b3808c800f001c52c424b800e2422124c0070ed508a60038928843f001c13d4205800e1f320fec007073507e60038a5083cb001c22241e1800e295a0efc0070881076e00382ac8383001c2cb41b9800e15e20d7c007113d066e00388a08333001c46d4197800e0eca0cac0070c4105f600384ea82db001c2bb415f800e09620a8c0070a7902fe00380be828f001c1be412d800e095a093c00713c50496003835e823f001c4864113800e1b0207dc007104d03ae003868281d3001c1ae40e7800e205a071c007067d02f60038356809f001c02740bb800e09d205cc007049102de00382048143001c0f2408d800e05f2031c0070c9606f43038a150a32172c1f8403f800e020c031803e8107122423b4063947a11ea02fc799071212ba01ac10300630cb40904007800e065c0cd811f006a007403186330061011e2558468808b1ef443d840e8083011c075403f8cde4cf201bc66318c900d60228edb1c6618d431e80a10b7e190c01a80450ae2020c28e814709420cf401b819503320e2c0208a5f16ba02dc0718c8d059600fa020c0a1008a18d431e85bf0c8600d42b883bf0106147419e80370716051c250824b079a066c0ca8197033236cc32083130082023455c40418142011431a863d0b7e190c01a8571077e020c28e833d006e0e2c6d9824b0336065432083a7079a0c4c0a384a10332049c02f8b271396258c02082ff1ae502de1df86350c7a02842df80830496190c01a80450ae2051c1e6819b032a065c0cc8a5f16ba2b7c0718c8d06260b2c3208c6d017635fa03ac4ab08c9017e01b814709422312022c00707b218d431e805f0cd6011432b8075010602dc473846f0b7d02de003805f00ea020c1e683bf006a19ac02282d306260f6432b86350c7a0c241368471024901d600383d900be19ac022865700ea07f2022c00700be19ac01183cd033619dc1e8866f042e07040cb80450143001c0cb819b023d01d61e383bf045a0d3a02fc007006a190c31a83cd07a20efc02f856d00ea0c4c10780b9016e02840a3407580ea18d401a864300be15b4003819b07b2065432383d10c8219dc017824304da2a7c10c828709be1ac489581da817318d401a86430ada001c1e683d1077e0c4c10780b9016f02dc32e866f08962934350800303721d0416740b7816e359c6a781f71aa501d602f80748173051c0ca819901f5028605080e901ce1fba050c147032a06644f480e315fd01d61e383bf069e098202fc007006a0f1c1e883bf00be194403a834f0496020c35f880b0d5a11c4017829d1516086203ac05f000e18d431e86b10b7e2bea02fc00707b2190c31a83cd078e18f402b87750cce2b6429b86570a361d1c21185bf07a6215a02bc66f146900fe00380210b8500de01f800b006d00fe01f80571a9e004c6a24057807e0f341e383d1077e003c0068a8e807f001c1768074800f015c00383cd035e190c337877502a2192c01f80a11d7e017c31a83c70c8e18f424c815f0f0a2372003c15100ae00fc0508ebf00be11f43218635032a065c323863304c204f419e846b0932057c2fb80070dbe000c5678435085e05b40f0843b175235ac11f8d4e80af05440d783dd01423afc02f847d0c8618d4323815f0dbe2c0c28f80b91b72353429088f51c46389432d851b0cde015a05ccebf02a2191c050864300be18d40af86df035e202c23e8acf086a1eb495587b10d862c0c2fb8003028e02f447a81131bae35fc3378165085e02e4252804100f5044e21a8147021a02e40b28112817310d40a3819b032a0664076893b0a8a010c21882430fde19bc05c41138a3e054440580a10226368c28d866f08d610ba05ec0a108fa05443218ebf00be18d4323815f0dbe06bc4058b030a3e1eb495581471a8a35042908165025a359405e8ab301d906be0a880a11d7e017c23e80350c8618d4323815f0bee1b7c0b6821f1606351428f8521035e35920b6cebf0dbe028423e80350c8618d46e78b030a3e14840d78ec6818b043456687e70189057e00c815e82a308a431e86470142128c12f8195032e04ec19e819b1d7e017c031800302a21b7c0b6847d0c6a07e46b08e93043e23d456793111d863b8c21a826503bd07e611481f90b36028423e84671d7e054436f92b883bf02540ef425f8c6608a631e86350b7e097c28d851f0451097e7788e331e0a3afc0a886df014211f41f2422982a23afc36f87f5014107e63218635032a191c15841718a760bbc3a74151803200da096c14707f62014096412f91fe09ac3d6833d254504b60b2812d109204ba072c3df2665028631a819b032a065c31e80e51d7e05c4091815103f216fc041806904a60284114800b0006006404a86350c7a048c2df81471b6605941c587ad0a3a) (q (ReplayFast.packedGroup 6 0x1da400b8063108e14841f584350fea207c12182f510be151450e406383f2105403187f710be15142e9414b906a21bc43d880f0ed2005c326843b0295032e41a886f10f6203c3b4864d0c960ebc466843b019615f2335d2fb25c219aa41ecc69039d20ee32d86611f8520d64078769002e1ef2413c02b103f0c3c3fa481788a62172409c64d0c320f920f7c02703dd2046167874b065e107a405c017100f1ec43de8885100b21bc5d747f58c960dda3dcc3bd0f711fbe24c888e8fdb188c44784cf14320a34221883700b2026a3f4c26913ad095e17982ce83db00bc0f6825712e60b3a3f3c4b10a911f6e182808c8fab12a42a447cd89e2163c266c4cd01411f26224855b08611f160fd8aa88ba7059408685d315991f0e249888e8d031a0403e47b985861cda3dbc8f30d02315219bc33712f5028e13980a28f331cec8c847938e764852397c00f1e99197e11f865e85bb0b743c240c7959a1f9c0634425884a037a1c6c0630ac2192c073838d0972176e2d580a08b231d243a7859117c90fbe00781f508f50f46397822a874f0f441a7418187160fbc0c08029074d0aa62ed88ef05511e160ff800f034d0e9e31883a6861b0c3456b46918d5e1a422f6c4c70bd90c6e0ce831a84070cac10145d980221762277c4ad09dd085e1dd8216855300bc15447298696296a1b2c67506c91c36013872885e70cc4386412585e604923bdc67316511b461778ada8d8b181c53f42e586860b92346c4d50d1916761b688568717163c1c544a18cea2a921c1c6af07050dfe00886d082fb11340be435984ee05d218ec43d03f6128451242a580560c3c0834049802a043402441b587b206d2111c017090608fc94c927f0b3a21ac4379275115a4b8411282230d8a4ab40d4837f054a0d643bd831d176d1dae14482368e37162c050460d8d6206ca15cc1dd05720d8e1b1829e893b1834307871a80cf127403345078b12141405042c7858e141a39ac4ab179d084626182108e4b183c49347198726013a386c2bd15f90186030813a8dff177430280a08dfb431c86584ab1fc11b7e3238fa103ee3dea30bc5f70b66028226dc88b0f7e220495f823f12490ca630285710c6e16fa10fc6af06520b2c30b821f046d0f961a68c3d07ca08d20abc30f005605e453b815705a60d2c04684db04fa0b0c04a415782ae0d1409d46dd85c60ba404646d785de14ec25b46cd805205b2360c43b09522f3a35dc7b915de4462350c34d094d1a46146823300b20262346c0291725192631886ad0c910b361a682cc8d0721bc970886924d619ae0e785e798d21baa14cc439155d074e15b839903a60a62062c00d0189161e017867703d513162db8475098a12e428d851d027a161c2f380a0873f025c1cf809884bf199c12f465f84de29ac5a4883a85230a4438d464989960aea323cf67227e07ec88c464583ea07dc7c8431b8c8a0c6c7c2464583ea07dc7e2446b83fe11ac4c24643805618f618783768c7722644d884e88c6b02ec2024633891202820e1c1c3174918860fb847a8c2b000c303860b01390dde1bb82ce810712e4041415186aa054425e83d28c234cec5f28ad083df07b40f7897306e917f632e8248878305541e045fb8aca00b42fcc0310a3117de28e851b0853158429880a083870bac0e182ce80cb019421480668bdb1ab4339842b071611da2f1c64b0e99175627b8505012d172621c846709d1145625e84768127185404985c887fb199c29b840107fa0952207c43b0022103c23485450b3614541f545d3a63203b22e1c5890a3116ee96e84930b53193423b4049932e0122268c02510cd0bc626882f0811713ec04545a786f61fa22ccc2ef059d165e177803385a200cc167415d82ba0e122c9cf6d0b0b1cec7ba4425884a01e22bdc57b05de15a22bdc011002e15a42a9800b1eea1cec1678f6d0a7601e454e80dc8af30bac2cf45778c0a16fa110c499044115a661585538016001a101c3130406023210bc3bd0616085a29ec4b111e114a6803873b2011148e1828adc89df22243b344eb8a3a137628c81bd142a181c2ed88ef014105d63558174838b0f6c55041c3872207140e1832b01d5136e13e81e6894f0b4425382d289a72f5c4528535183d12fe30889fa85f329ac25882f88117022c05a44af8b06307c3038499003a16ec33180db0d1a163c40f80a0852f0adc10783bb052d129e19481ab0d3a191402744a3892242da250cc2f0099125e2ea89b10f4d11ee42d81a6871b193457c81e4827b04f41c6814088e31c541d087c088df10fc0ff86eb08d7282c34444678a8a2e8c1f54463805a10ba22ac1f70dd5111698a8845029710440a583e883f316dc0fc851c888302c403244158aca1052031c0630a3910962fd80d883f319342db81f8884710fc0ff86bb092d105628e802d00c50fe630380030fb6100c27b84db07ef14642d580ba87e314740fcc1f90a350f9e18787a487cb0b444ee804e858b0b14195808c87a30e4416743a187421e421e6c5310a350f1e1de8790877f116c20043b38b120282003c00726750ec63498864874f1154269883c873719343a3433b867616643ea438d872a06221c5c5e3071313f4050437d83221614457437984e609ac7fe437783de07b44b982d306eb0d9c1c9808c86bf19c4015830f0cb6047c125865686bb19d4347435787a6) (ReplayFast.packedGroup 6 0x28542278430835f4bec380417d8b6e077a0b6c16d0dbd00fe01f817c82db191c41d81ff231900fe0b6803f098e1ab40d9879282db00fc41a8673098e1ab40e08bd3075618a44ed85b508ee11f42cd8c1f0ad205b40ed842b0a8a1444290894682fb131c35689db05ae307c01f85090ce618042de842b049a05f40e240d981be0eb406c403f898e00fc4ed419b8d2e287a030c2d306ce0b3a01fc03f0d5a19cc3ec403f835e131c35684770bba066c03086730d9a0f740db91a32022490401f8839040a475412686a10b7909363048648840b09a447987fd0cad00fe01f80611f72004435684c70ce611dc23e884507d210d4215860502db131c33986ad02da13fc06241b78d5a19cc263803f00c2066c23b847d035e177436683dd036e3cd47dd8f7f049a08144148825108a49d432b9333107e3db41f488f3086a3e3c215860507ed093613282690e2a3e3c27f87df046508162f893331ed906de01f86ad098e11dc23e88f4835f131c356847707ba05b436781b683470044531880082db131c33986ad0e2a1f042ff83a0807f00fc030c061098e19cc5e989db0b62144c2f64061898e19cc35680610c6206bc23b406180c2146a074c5b10bb501862d885ab049900fe26386ad08ee018426386730d5a0a2c0b6842b05b613f485b89db007e03a430482ba82db0a2c0308835098e19cc356816d216e020c01f81a30576183c333820482db00b40b6428b80c2131c33986b5092a128c16d855f071101862638c1f00c10936050855b0a31018603084c70d5a11dc26386730d5a093421584fd13b616c40ed80c4849b131c33986ad0ac2156c4ed86ff035f13fc2384061898e01844ed41a38ce600fc074860f0c91018642684c70ce61ab442885b500c2020c01f80c585760e843c88715077a2e32030c8510b6a131c42681af0d5a1b341ee8fff231601848dc828b067a46e45738f9f01c219cc32b82d1049a0b5409d81a3028a0bac062906c85174c3c419926b13de47fa030c84d10a216d407086cd069a1a740d5828b03120182428c84d0bba19cc2de86090c9200fc900484d898e1ab423b44a389464342424c2ff0749211e17f8a1c90870bfc4ab483f802e00447b6483b83ea191a2b3c1fb0d0d0eb619983ac88c707d437541a3a31646e47cf913d23fa07d40d1438988c60b6c2b38388906b000c0b641a3847e292c0d1444f889e02822ffc4c70c12276a01fc4c70896197401f85ff151500fe35684c7007d207e1348896902f0c3c08f40ef8f46043421a8b5501dd054624881510811203e32d802f023e2a9c182830b011a1b749a982d087db0fb4449886b05aa49d44ef82d08f430d2404643f7902616f21bac64d0f4213641ba83f70a350dd6278858f01410a2613c8289009e0dd411a4713853a2242309c64d0c961c4c51886130f211fde4ab8af10261068e11f81a28f4b09dc1a1808c855300bc15445e783ee179c62443478b6216ac1a385188f2b1e140ddc1bb144905d61a1817501191da60f892848dc3143408c466b8ac2193e29980a08c57146c330865b05a2167440845c983ee005c335868310f617221c6ca4525150b160fb82ff08f5072e1eb81ca84ff1934325808d06ca09fc0f582c50f29072e1ce81bc833f0b9c521414d8962283c47240bd95b22bec031c5450b362232020c063107e067c4758041119a12ac4078769002e4c4c2cd819f11d601044668063107e12ac4078769002e27242a2850f0a3a211a020c19f11d6203c3b48017008200bc41d885d03ea02f442c82690c5502f60e580418c9a192c3fb885d0082216405e828304ee29043ed81ec8083010441d87f710ba193c413885f029a0e344078769002e031c48c9310808320ec3fb885d033e23ac4078769002e193c13287a50b0e0bd40f8882710be26fc421810d159a000498c837b008118ae9809311103a0cf445b81a6871b203c326862b10b220ec534881d10520e3440b462b833e23ac4078769002e0e3442e857d10750e36031883f101e1da400b864b005e2cfa0e5c80f0ed2005c017883b10ba4c0440e81ca833f067c3fb885d004e20ec031883f101e1da400b864b0bb22cfc466419f90760e34466876908761fdc42e80270c9e002400c88430dc221644078017104e217c063800112620dec0cf87a2871b1fdc42e80270c9e002400c884310761b8442c880f0ed2005c325838d10be00041bd80c703da24c417a819f143a18ac3d140c788fa005c94080c7018a08e41f181450092027c034438d871a1fde3fb883a8397203c0fa8769002e193454481a704720b541198265059e0bd452281ca8fef203c3b487f583ea005c229c0010f5a4afc9358415907a069a1c6c82710b9032e2cd8131067a129a031c0cb10b220d4437880f0ed2005c327883b08a621740318847071a233421d85d907d611f4290853f108612944e9885f005626fa1c6c0cb10b21b84475864f082905364df884280c7032c42c86e111d620d4437887b101e1da400b814d119a00bc03185cb071a210a0a6c43b0bb20fac23e851f0a7e053428c44539076203c06588590ed2005c32680010f5a4afc93584528ba720744148452829709a4980882903a20bd445582d2819720ec06588eb101e1da400b814b10ba15f60fa87e88297032c475864f0296233420ac02f0012018c00c884280c700bc41a886f101e))) (q (ReplayFast.packedGroup 6 0x43aa173c641050a1ccc193407580ea43e210bc6610a32158c10b407581b201d4875864305ce18d428f80d90c86005c885909321fe155c56542e781b200bc1bb82f50c8619840e085450e2a1c6a0aec2e702b91926177853b0c5502ce2b0855b014200bc298827d0166026218fc43901490816058839e80eb264487c873521d60364880820521fa1924886848309b643cc18f8fe500ea220494b87a71ebd0c7e241831f222212a43908f5e8c93036400b910121fa0f7c32186250c6a444428f84a90c7f213c21d8f5e840b440431f8649221e43fc24186432126155c5118fe7063e081231fd1010c7e440400b90ff07be190c3129093222612a450447358e6a44123c4c02f0f111dd60078f5a8e6b0364151865b0e2a07042a281ed05ea1c6e849866b8cd640fa38cc051068608c2335ca1d1ec10a9e01782a7007a17040e0866b101d1c561a881710bbe2342385c43b0ff21c2a380c0a1089a10c237fc1ff25091bde21c86df8822213c43a851f110a299428d46d18e1211a2367caf111691b3600e8a208d8b0cf4947457f8706290430c808c8a1710ec1b0445b948a15fa17bc0191441072611f82f681b3116c0e4402181b2008222dc5a71321100e1de850a8043008429c85590a320ca42ae85630b7e18e418b845b0805036606c85390ab20c5c28c85610b7d0ff629b83fd15b210043028a7a85af112c32e81e10a6e0b5c54586c508011a9e0fa838c806f0f6401b46998a6e2b6457d83890aed1a5e1358aa924da23ca307c51b0a32178e2cd8545254114262f18ad8839343e40e4839d8a122642191c323073a1a620e4c1c921d2183c881464987be030a307d1010c9243cc307880b221919261ef8017220243b4324910903ee136c8868705222229145544649a20243b41ef801709b64434312864922220bd44d6464987be0b4c19e862511fe44420e4c1c9132243ac1ef8c230c8f4404405910e8c6b146c19485188c1f0f7c6114205840a444a0e4d1010392183c877462984de12b437c460fa1d6264487a863507be43d430790ff22161c1488984a90ded183e1ef801709ba442c38285db2126444c41282c504d649d431445dba126257488541c9a202072487785db132218fc87545db93220bd487590f50c1e0f7c31290ff0bb6444a307c01707be137431291131206424a0e4d0ef220243ac30781c9132218fe87a863589b6443a307d10121d618d43078991059e0b541f790f509b63d72307c2ff0c1e264426e84db2121072687581c9059e0b541f78f6083930b3c03082d305aa0d3c1cb833d14921a640e4887b21fe444c3b1926883934b843df86eb0392089c87a4635a1d60f6c35186a7002e0b4c19e90f511fe444a307c60f21e1136e11f8483002e136a314c919044d176e254826b105508162418bcb040a22042a292970c52146226dc4db17560fb2218c0290bb610c2319c1f70d0603ca07fc23f059e0b4c16a80fe8c53147c158460f89ba423a0dfc1010fe6041a096c523025a06fa305c02b102d17fe252863e863b1b7416842378aa20c720e1c289046d05d605f834902e9037601083d90da21664177854101ba03d419d401f803e070a16cc43b1045085e48f82170a35078e0f1871905b117b628f89ba863b0034086831c8037006c00345e38ac2156c33385370712095405045dd8232298c44b45db8a6210ba26ec565005a13743f545cb8cce14dc57d8ad90e9e181410bc5df0b7d080e17686692676164410b830f04060db416845c3a4d212a451545a9895209ac28845a787be078496340ef839e20a43e887f101dd082604682090625157e21c87348a6b181438d43b38c0a0eca298c55b0331060e0c181028a2310f49778896897b19d4382411d8b1a0472223c8f325b22612041c4470972020c28884bc8a573dfc7dc81f71ed9102637484090dcd13de00e8064899b0e6438b411586da0452204c6590a6902ee333853715b202ec2004039804200e429c80bb0805079629884090a72079424580650a0a13ec2d4840483cb14ac298851d03ca242c05d84bd8c9a1012204c5b703f2147431a890a86eb100c20484f706e9112625e84cc81b300e401084490a7215842b28403088e105c20e85f70142178406c4511800611dc328842e875b16dc3f1847524e60eb2283c58f0b850d5e00e8356879b16ac1e644ff8d5a11dc23c84bb01d100c601680310c161faa224c52b0892100420180030b9511c623888b0806b00d408444c7804a00c219ac4c50eea0f0c19a884a898b178c1b9874687ab00941ea44a38142162c56144958ff60612247c029085902d628080b485b71c7c16d448b8a5603a2238c651054110a614381e887434d6448f42bb8ab6158415d842908e219341d044298ab612e421480e90a350e862b0855b057611c4328848b088e0e84548448b8ac2156c15d847381d211d2238c08301d211ca227c01d145d0fa622680e901420c5c23a40eb81d6129a1d6c4c9098903ee014839f0a0e10ba075c11b06860d2407580fa8757177c3a343a1800610121c4c667123e177c57d4367935e169c3d142eb847e4cb216dc89718e6159a12ac44704aa100400184f515210b5e22583fc8577123c31942a98d52125424586ff03c9021e0438400851710d44be424d91621774040420597964a6c93441db911620120e0c6770a320aa428e41b78cde) (q (ReplayFast.packedGroup 6 0x4fc8d643e58f660f941cc8c3c827f19dc017837705ea070435e864308be15148ef813b027e1dd209dc3df069a204c155813b18b2144c0b5891e85f7169c17d442f900e4612203c9ab02750bee02782fb0cde0f7c8c9918701860ce640391b085f7117c153884d0cde117c1ef82fb0eea0ce48028ffd01860ec64039020867307042a2866f005e0ddc17a895708be0a8c1ef90b32182030c40390dc82b70284226815a85f719bc01783770382158422f82a302b607042b085c10671056e292815b09bd0a5e1f290b280cf19cc382404f809e46b4027912708be013c03387750cde0f7c14b86252362136c3909192852f117c151820fa14e46cc4808ff880cf013c03384a5041e14742cd9312841f013c033845f0546156c42d804f00ce105c2b0845f054619bc10d84df0f5e13e41ef865b0d461a6c34f86b30ee2083c1de82bd06261b9c39f82ce80cf086c17d8067076215842ad866f052d0ec62b0855b08be0a8c226813d0141019e17d85610ab6117c337821b07be196c35188510d660284398844d0d362d0c34f87710006083c15e82c300cd0bee33785190a3a10ac2c785b30b5a0bea1d0cff512ae427a09fd0d912ae4072027c1c10ab619dc0178377027e013c30b41fd8bbe07f428d404f854e19dc017837706160c140e085610c86086c22f83df009e105c26f88cf0f5e13e4468851b0cb61a8c491869f0d661cf410484070dcd013e22f8677005e0ddc1858305038215842ad821b07be10bc22680a1062e196c3518aad0a661acc2ef874f07360e841d881eb009e1b9a42ccf3b143a3f720adc4f906160c140ad413f827e216242dc13d05e121660e0855b0cee00bc1bb86178c860bd42a289e70dae17de86c8fc9143a420a1e3c6170b5a17da09fc677005e07042b0855b027e10bc19cc44d067104fe33b802f06ee0c2c18281c10d7a15842ad864308be105c09f84f902b7196c44d820905d2290a09fc4df01422a9c2d68147011a056c09f42978cb60a5c396833990a2028214bc69b0d3e0ce414b820f078e1c5a428c5ad155909565268a8b0a6e158412a84de909b00bc54f8a8b0ac2233c3d780ba827b18b40ac85ad0279212e3de886f0a1a0faa054c1fb087e2d9c0548896907b0f6c95384d5051a00a404c8051046520ee36e82ce898313045484835955231cc55748338a721092416c507139a15841cf47018cde158438047e98fd22f2a415cf950c4a3e4a412c6dd011a28dc1674823801e005c7ce4777947242ea0c9d30110721ddc0c9481793de49b43bb43b5876a2f5a407d31f18a920262568464900b10ec00787bd118a21bc2a28ba305b11b7e25486de9003004c795406386a2018c03c47ed9f9a201c7d3471589561c521c3c3870ecd064e25681928fd34aa434347d7895608523bec65d0801071632c81c4870f4c6c40441f3a08e005489c405da51201742ba419384d61df43eb87bd0fd21eb447b89b9047a0e1c46481f325ea28a40c9807c8d231fb401286908faf09a43eb4691899e1a4444747fd955645123fcc43b08891fce39d909c8fe314447b647cd8e7644d2164c0af048e0b2227bc013001e3d12042c493036611e4433808509ed1f06009905e8db7005c36d46c5802e052a343c839105209ac362926281531a1c054804a88c720f423147bf84ca02623d3c62524191bd641488390de91e36007878183ea4c0441481cf0e8b0bd4167869785aa07622e9c43b088a174a0b3c7bd0f5a22ec0b342b9857208ca319c019145d176e23e888e87030e040ec40b983ea1a5a048c091017115de0fb87e88173192c47d801d092606cc05c84788123192c47d92dd036602443e64573841a1c5a273c017001e3e7a1c0c2d507010ece00781f511c50d863a28572842f0a3441b417580ea2642079c1f70f5a4a1493582d509ce3122066c4a9076501d603a80cd21de19d433b91010eea43ac1d5864b21fe444c34c8451095243e481f8017087203cc241910f1ec21c1c4278361212503361d5869921f205d43ba90eb03ee0eac88080cd21fa10e431986830906208c886851f042e18d2066c1750eea43ac0fb83ab220243fc31986830872033424188232126443c1b0c51f042d05d61d5869921f2440403a86730eea43ac32585db2222114481e8f5f03ee10fc345857706c243cc8868821084e202417a8fe505a60b3c17181748bb701d43258451207e01d4339911321d61dd41d591011ec210fc2bb8361221e20842ed802d0fd6159410b82ad17c51dd61d5910a8ec7151456c472380324a22345c00f08b515de21f872316cd0eae4c890eb00ea0eac336911322021d8c2bb90f888a305c41a8905708a216722bbc01709521cd47b041c382ea070c168445182e20d4403c87810aed0ece989850f13910eae325853707fa2bec56c84510d160eac1d9460f8a6e183a3b1c66f21fd0e561ca834e8b871d8c3b085c28e6b10ec36f4733802e1dd2320c78d0c25178e2ab89348b8b4c5495488d2842b199c2a08215105a10d423e85c4873b14e428c85e30ab101d61ce807481b3155c50e40758e6601d406c91050a6e1902399c07513221c8616b8508837706ec49b467f804e09f45514075873a01d20cdc02f0d1a19fc0cd88a281e703cc435888517951c6e254871593922bc4989464795e211a203ac99100ea4452320c6430c6901d687c80750c8e) (ReplayFast.packedGroup 6 0x451210fc02f040f2d2c88c4111805e28ca00fc01b003d043e99d82ed0cd20b441c883130786028e5608a36806b19cc0878508803f028c7fa80a3052e00d480d82072046007c22f845b1ff6087c34c87bd20061eb40ed926b076a407a01ac2970146081c00f811102323f8c2b2802d09ba1464328852d203a409401a8ffd0d163cea01ac3e5122a00d2088c2970146044400f429788be081c09f866f01460f6c19c80c3052e401219cc01f204a04bc7fe429781460ec2103c0a31fea19cc10385090146007c26e83db0e0a0a5c80f880b20050a5e0888fe2840f028c1ed86730e0a196c08781531fea401481084db1ff9044617f9301203a20a4624410f8cde0442051c0a3003e043c8bd82070855087e1db87b305aa0bd41f786211f8d081e1ed86730e0a14241038339043e451424d9172843f15dc10f42078ce613740c982970f7a45140ed9172832742fc40390da8147043c00f81930146081c21087eb0b3645e41cc9136840f081c3f5859b080207dc2bb838723cd100692c91df07331c243b342078c5242cc2bb90d88147043c08c8193003e028c32883e5122a081c1cc85fb213d0e6608c85fb06cb436447b90e081470f6c26e8c23040e427c86c90e121ba12b4051420786ca10020c9c01f07b619cc38284dd0a120e6433984dd08be081c84f90c110164372087c01f08be19bc0c984e5021e1a240a591e88d1319bc1ed8c230f7a48540ed925e89cb0f6c33786a30e0a1abc088814b0673470440391e08327117c00f866f09ca043c19c819322f204bc89b4193803e117c15186292166064c870462985fe052c308c9b923cd139633783db0d461abc08884e48af3114482b85990dae0d2c55f44e587b619bc22f82a30e0a0e6600f83992166430486e849b835e076a1d5c35108a10e6617f89b52386201c8f1435186a205c40cf88568673117c151865b02a6108433783db1846117c151833907321144860902d21ba1bc40ed439988be0a8c1db87b305aa0bd41f78f588673196c0a9845f054619bc17f839906720eaa018c26100610e660e383b7069a1ecc16a86bf07324b5c5304433a1be23dc86b442ba4c223dc92d4421a13e100617f89b922f10d9617f9301137220a462492588673210c3de854510de26e413080312425081e17f8206852f117c10382f5059e0b5494281f724b5087e92991dd09b6481a103c1b900ea1fdc19e82d1043e0b4a0dbc2ff1371044616b81e10f920ce2087c13f0a11023e29d8432809f18dc317855b036d007e2bc801f0cee00bc0e083770ab60c2c5f2804f05da184416889c7040604b408a404f803e19dc2bc8509040e13741ed82971846013c0478fe321c642cc7ac90e1095a09bc860909f087e07fc5348364811f007c14b804f07b619dc61185790a120464103802f06ee0bd40e0854510b200bc33b837705ea07042b0855b0a8a117c262807510a20284272808f1faa2874846408f884a10840479051143a3dda047c4011e924c044988b3f0f5a286c463823b047a1204955810f02223f4c078808f0c51100621f8a1d03fe422c256826f080110867cc8a1d20cd10069808364852f007c33b85790a12081c0e0802f06ee1af418584dd08be100403a813b0d66108414b84dd21ba430426d909e8843007c33b81c10a8a00bc1bb82f50af204642848421100e10967d48a1d20e110868438a1d1f9d100600f86770af2142426e840121ba201c8604401803e19dc2bc8119005e0ddc17a81c10a8a131442c43659172231c34487530df10bc615e81ea84ff06c4172808c840f007c2bc81cb87b619dc382802f06ee07042ad8be5060a0c2c0e5827f078a0ba439c82d106da16443a5864d0a66081a13fc02f1582023413f874706ca14cc17843398ef60f1a12dc49b0801083e13786b6823314ec03c855b023106e635783e4823319242cc82ef134500c628c88d50855008e2b285190fd62f8c0108030803f007c2b285190a3e1fac2cd84dd0af246b401185372325008e33987bd26263fe443784ad02323e1200fc01f0372008c33990ef041e461a011c579003e117c01181b9003e0f6c19c90ef230e1c1410741b984b61944325801f0af2117c000837b0d3211448c981b90849096e00f857908be0f6c611833900471a648c9401f84b619441f2801f1ff2464c3de888b0046449c8c38a392362219c210897c8047008c8c944258cca013a12dc01f0af214248c9401f803e00041bd84250672096c332d1271f12429c82e861783fe23b2212c5792359007e00f815523260074419401f803e0f6c4df80030f7a21bc0aa84250a3e04647c4401f8af2013c00f86650c2d18b6382925e804719cc011831508fa20248d94617900e469a2bcc01b0cf6013a262c02f03820ddc2a289e4840f0bc43884203840e080a228c64908a10ff633b87888657199c1fe4209865608220f2c01d03c9122632584c48063159401843898a6e0e2215bc2b70f710c362bc830c83fb18b40fe41518cc605420e1c6ab0385021e24480868b1f0a0c3d241ed8cee07b20c0c58f03010ab630282ac86fb1e741be430380060c0a0cdc6770335024600e8090897b0f7c25e45e187be00222e8c6b107e105c632481708107122404145ad8bc21742085c011021513e600886c089bf214427582fb8ab61c0212ac6af107904fe32e866f03c20952027c04f05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11d207bc01f0052137a072c029098103462f4891e818f031c59f4035825e429a00fc01b003d00b6291827f01ca1acc101812c803f007c01a801f005a007c041c6670a1214dc56c83890ab6158420e80a104b60cd201ac08305760d1c28e402d806a04fa00fc02d01a23fcc068801f005a0e641ed80f702221ac422390031fc22274358901b03ee1d643e881191fb623b479c411181ee007c01680d1007e408c7fd83811e7103de01680d1003e3fdc33b802f0382190c1bb85450ab615847f082f501ee056c05080e9022103de068802d2006406c07b851b0a3e0dfc79c40f7805a034480d86770c863f840178377060a0bd40e0855b0a8a007c28980e90972149499a8f3910b20b7416a84b681a300b47fa802d003e00fc068839907b603dc7fe86b1094e111c1a48fe30306227480e418385fe071c23682c481ef00fc81283811e75034600f802d1ff2401433b802f03820ddc32185450ab6158417a8fe301a2146c28f80f7203a056c050811195f2216207bc37f1e7503460708ff90cee00bc0e083770a8a156c17a830501d212e429293350dae2162016c02d022245ea016c111003e03dc01f9179030606240db909f0aca00b422381030a3244dc0688032831324543fd84bf0b6e1fac0c44183822204f64fc914681ef0444893801f022204f433b802f03820ddc32180f70a8a0bd41d090ea827b002c10f8a2e8223007c1ed813d0cde044435886a28223007c09e866f09ba04440c181c5029642ca0e2c03f038a47a40979260838b071401f81dd102e04bc92e41c58d5207120eec2ff007e18420c1c0170855044600f813d055219bc26e811103ba060c85341dd807e060c8c383a32365060e0e085c10ac2056c05080e91559056e25c844d0a4904460058111145d04f600f803f027a056c00b818303ba1ac425383e50ba2111c19e83490b360d941d4813108650ea635883e5002e444488482730be20ea44108239257e29f422a829f05aa0f2c4cc4365a1da04c485242a98b6e0eb428e855b0ac2065a0eec18302b604f400f81dd0552496c0ad80170aed07760c1813d2369060e0ad813d003e060c22385d10b36129c1a4833d0d620f9400b803f03ba0d9435883e503ba04c417f910b0c4211b650682d504720b3c53e831307960a7a0eed0a7026243ba0c1c01f027a056c0ee846d0d8a04f400f90a7005a13740be818288db007c09e815b0553005c01f91df23ce23dc8c341dd855207721f6c9cf158e1e3a154c017055229144f742a9802e00fc8d983a30b6e0eb428d851d08fa147c2ad82a907da08fc8d843a384de43bc4538803074646c20eec03f03b90de62db83f083bb03840ee801723be479c8c381f7058a0de416a82cf05a20e442f2831302360cbc5c2875317050e2e0078fa682b70e2c09e842b02b64304223c01f0d620f940168183830628ba1c5c13d003e10ac0ad86b1094e0f942e8833d0b3604c487c415ba386464c2bb9208827b007c151813d002e19dc321815b07b60e2c3548840871700fc87090b304de436486e84471eb10a8e017867706ee0c14253858f01c5056e33b84c5005e19dc1bb82f50382151407b81190cd504f633b8643218200bc33b80f70062131487c4031801628ba00fc01f22c200c400f900e8063007c09e815b00620a8c8fc83db0c4a19cc1c586af0d450e2e00b91d1054f28e491c42a3a3f2005c8cf923300024c0495f88290bcd00c60ad801f027a19cc26e83db054618948fd8017006206e415390cd2472205c8e942a7a33a28e48bf4031802e19cc00f807509ba433401891a08547056c00f813d054647ea018c7bd108621bc2a28030854719cc26e8017219a46844b59234839728e491b415b827a0a9c0e5413d803e04f40ad915d2276007c2b281c122360a8c8ac85190a3e3fb413985dd1ed5056e00f923d003e403c09e856509ba19440e0801f0546056c1f28823234248d42bb91d282b704f448a92f305ea159428c851f038200b400f91fb002e0984216843507d621a493592cd234104f600f916102b6007c91d838b02b6007c411813d025e47443d983b705ea0b541f78fb4827b007c09e919f02b704f400f882308da403a09ec01f0716433400f84cd038215842ad802f0cee0ddc09e815a899b00bc33b837705ea07042a2811920f228747db438b803e01d41c5915d1fda457c84c84cd223644ec17f89b900223daa266d13b0cee15ec262438b80ea007c1c584cd201a48ec8cf83b31f69133600f900f0716007c8fd801708db007c91e90cd036e46821c5c01f201e007c33b81c10a8a00bc1bb82f523f6005c4ab90cc830713743288182832b19dc001800b099a039a0c1c1df0b6216ac0018565030616340ca40f783f20eb42db81c101ee146c2b0846d07161492266c7c701c50f5e16986bf07ae133200fc01f0016097c35b8553003d1ade00f842b002e27e2314c2ad17c50ed61da86288d3f0b3c55d82d08d37450c0088f728d131a2400b8015205119a633480170f351a2684b8013205519a63c591448c531f0489444e59f4e2874837449b8e5e259a22dc6db167910ae8a38421801e3ea2200c4011fd6004c7ec4401802e00547eb43b5802e005482143b19f16003c89442079466081a1ccc3991e5e005c7984399801e00447f54387870e20047974387801e00347eb43399eea00348274297937a) (q (ReplayFast.packedGroup 6 0x30e016801f005219bc275856100ce03dc09f83db018600d405985e10016151406380d10326007c01484eb0a8a000440387ed167e0dec8b9908503ea1e8c1f18a9a81a3187c8d740c7a28a46447d38745034502ce016866f003e00a427582fb0c7207f40b840678036007c014802d0cde13ac17d863903fa044401a80c700ce3ed48af865b0a661a5c3a74067806a077433480c707b600b403380b307b644d4097880722ee18948b940b387b600d401681dd018e019c334801f005219bc27582fb0c7207f418b83db0d46196c556853307361d3c2cd82d50f7a4c4c94081db03b2129411c8fcd16861a4c37340678cd247048a2812f14721e9c908402d803e03440338255026600b407d82130276062431c853303fa247c408864d0c320b8c36e817705120b22016c06701a200b40874067803e00a41ed88bf00cd00b617682d126760e4400f86770b8e00b2033c0d1023200d41ed80b302b606dc06990b1213a435c7ab90cb0d16136c86f806721b5034e01a811901a202cc0ad81b70cd2060c83b8fb522be48cc21f80d28307007c01a81190166056c0db86690052060c42881990ab6158429880a10162026404b82650ff61afc19e84430a36147c98891dd20ca1eac7cb4183806a0464059815b036e19a43de886f11764c04000882906f607140c181ed025e08120f6c1ed2269060e00f84d50d1a060c1904205a4ae02a47e841eda3ba185c7cb41c5a0ca42040548f46836f19a41ed91c1228a3e9c903812f0f6a4844033920c8347139485f415b8cd246448d5912520b6429428b8f868253007c1ed8029117d00d600f802907b622fc01a410f85da04a4087411d8a460c2c13f4035803e00d40ad81330a8a047433782fb0c7207f40d180c7036e458400f80291f6e43340fa82ff01de05c483c41b787b619bc061801f0052178400581b721ba23643788171205906de00f80290bc2002c1ed82ff100e286c4df8fcf021a421a0d1c01f0052178400581c5228e43041c6816d83ea3ea207bc66f01ed04fe337801f0052178414281ed064e2a1c04a830b0e320822099c01f005204ca08ec035023a151409f81c70276084c0b681a3003e151401483db137e45c484f90511eee07ec21f82048347007c014825507b60fb40d18f5921b207d421f8bc10ec21d4c1e441a38bc2002c17f838d137e07dc2fb413f806a03ec09f912682db105c0c1413f806a047407d8119027d056e00f80290bc21324358853f0b4a0f942d88053073d04ee1a683e50d7e19443fd813a823b451c08e801f0052178400590c1071a07dc904411d81a2007c01a8029023a04ce28e851909d60ab45f1865107c9047601a919301f7007c0148677050a07b419382e7043203f415e8a60806b007c01483db018e071c08e866f09d60bec0d180fb023a007c014866f09d6151406381dd08b600d4106909f05fe28748284035838e0934099803521c104ce00f80290cde13ac17d863903fa0bfc1f782d501ee07041d382d081f7047433780c703ba44dc00f80291f3207d483380fb2165047606381c7003e00a408c845b023a13543468673007e0c8421a850708ba141428185610c7206dc0b683d702b6140c27e8505026505b600f811d0d1a0c842a284350232031c0e3816d1f5241c4860820585fe0d9a0dbc01f023a0c842b0868d0a0e117428184fd0a0a00fc33984d50232116c06381c70052470c103864507ae3e640db813386960d142ea80990f2204cc140806917fe098a08ec11908b6031c102821f023a083484f82ff20a20e948b8411d818e071c08c821f07da0474109825b03ea0a54154810d108e1d7c4f942a9a1b21a2c8704295a1061a2c845425b818e046410f845b049b04bc7e9421f818e04641028f9920ce477c42490b2840b031c8e1811908b60814063811908b6470c0e3816d043e0e3485c868b2179087e0978fa4841b04bc7b94207a0863d94898884921290816097914282b70cf42df87130a36026c28f826502b60faa0dbc50708ba18e42b08505003e16fc389851b0136147c1c682650bba42b20d1c4d50d1a03dc31c81fd0d462ab429981c107361a4c1eb820d069e0a5438b40c7836e068c10381c5003e00a433784eb05f60774088863903fa3e2432d85330e9e0b5400f8029224e468485380c720b9077617b801e838b464c0dbc1a3003e00a433784eb05f618e40fe8377061606dc0e0c65b0a660ba43a741b78cde00a41bb83050412023413e85868347068c89381a3003e00a433b837705ea07042a2811920a23ddc50e909e834704640d180b3027d066600f80290a3a1464156852d0142066405880970ff6110c35f415b98f6089a09fc01700020dec33291ac816704fc00f80290cee0ddc1858305038221440598147828e0c7209fc01f005219dc1bb830b038206240ad813e8347464c860801f005219dc1bb81c102320bd42a284248313007c014855b0ac214c410280a08307007c014882c82b700a413e82b70b0d04fe31c81fd0dba14cc40840fb85fe03ba072c1a3084d034607d80d0809f007c014804f0cde03941e382d68223007c014804f0cde13241508b430ac20fa207dc851003e05f42db83ad0862414c28d40d181a2194400f80290992020412684770b620e7c28080e90ab614b42168595183e1222068c01f09920ebc150864d0ac203ec2d5853301a2) (ReplayFast.packedGroup 6 0x60e4138249061e0b4c3d9891110da29dc541855d024104a6094871b01f505de2468514810f1ac4039808702ed06062d984d882f314e40da855907f218320bbc40b0cce14dc57d8ad9079a11842d885710b161222043c6670a6e2bec56c83cd010e16c42ae80a082cf0f2c183883a8123063c33886b10622044c10e406d8d620ee41e2829f0f2d0176036809100ba450c34d80831ee5058e0d786d110f61b3a0b0c87b111621bc20740f98b3201e407c86d680bb017489b415b8a5a121a02ec05d012201b48a3857b0e3502d621d86de80bb02d42bd805c82b3146c3f2851c80bb02d402e8158810710ec0414159a13e3ddc21d88c50aae45ea0abc43b02031474080851a80bb02d44fc805c82770c3c43682d30a8a04ea02ec0b500ba3dac21d8083012104062a285ec80bb024402e81590113190c015830f02fa24544368a77020215740ab812080bb0f7c012872300ba02240ac8643061e167c33881df05a60184171841f0b560d3c24487fb0a26131a0acc12f224d055e187859f05a60184170830d069d01761ef85b70aea01740ac89fb08ea1574224411190962312048c09100da450c7b9843b0d36459c462854f22ed024612c8091016a13e42c940b580da451a048c06d022201b4048913b22ae3dac008843b118a153c8af409182ae451c05a8f6d1fde20fc21d8090816b451c2c2843b002202d45e784b1025e3fa20abd16b0b0a451c1ee80250012002c21d80b5118a153c0979124816b0c3c0ab854f0f7a21bc1af85990169055e21d88c482a300941878132827f1aa49a74111a2d6451c2c287f300221b2a081c0030c2a125404e406da2f201b4081813f022244ba09fc06d0f9904ee19e814c80db01b4081860f07c20f647b5813f027614e42fe82490a32456443085450e3e1de47f68027137d04ee09d9099209200343d6927722be155c3f38a1d144a3fb417a9159004e04ca09fc40b223601c434385fd133a412209dc643104e19c41249159209200343b180c2826719c41bb406d825201b47b68133223a16a48b1865d09521a1c3f4931508fa104421a8405001604ba099cf6d095204cc84d813b042a412a09dc00d141245a2099cf6d09520854825800d148e0d7c8b1411982ae04ca036c12900da046425482151165046639d912502323dd2036c129027604fc03684a9042901b62548f3d2052274c0368c33070d04fe254873b027e00347ba413f93a6427209dc30f02761664459413b89a20c3c1af82d3067a04ec0068584827712a41338f2f148e3fc2099c30f02f2285c53b8ae08253040c8b0406d896209bc03686d5263e01f208cc00d025d0446307912c821f12c44e940858cce0212081c40b0205041e258867c8207033c07dd17b0e7645aa039c491079a01ca072c58d0a5e0b8425b40d3983e2f5c24c8253081102ee248832506aa16f431b863909e20efa038c07122a902162a092dc80e302148b0807700e102d68a28669209e1c3c8b740778e7645ea038d17100e2449a039c0bb07a501c608180d3042645ac03886ad00e6188c44784cf08fa3ddc21e91470022039422282f505a620a445c88970ace099438e857280e73fac1cc80ee80e3115c356806f122a043c07d8f77087a07ec57b80730a222ecc1328071097620dc180896c80e707ec21e806f094a01dc039853f020e02d44b6410f8dea043c40f926b0f5a00448a3410f86123d9c222859708b503ee8948f65087203ea081d16b1eee07ec21e825f22f6002c0b340d38d5a0de48b54085a2c202148b8409189622f3a042d17901221b4c08191270122044408780d304d602147bb86a9087a0b6c8ba4111a24e040c04881110f9a1ac48a38f77087207ec0088445105222e444b829904ca2f5c8ba411181a61f34358808581ba0212081d127012245c48bc86d30d42040c3e6810f84d6451c7bb85dd0f8a1434414931509d1041e21e8a2c8207040c2c2826b087a1f1416d85111052129498a83d316de45ca081c6a10f9902460489157229245642d3913b08723dac07dc01101050246048915481a3002c12f40cf892600740f283750b75024689380d122ce024489e91631eda20fc0674091a2ce458c0488fef096209cc3f84091a2ce458c7b683e1087a07ec00e815122ca20d489787ff0d62024423040d181a2449a07bc493003a0c52060c43d03f62f3c06089d7094a027c3df40d39fea034c7bb40d1a2f203448b840898d520fc42d583dd137e307c24c84490aba163422c810702060c1c044815f00d205842d68ab481df10e404140d187ba0344004800b019e3dda068c1e101a23ddc8b891791fea034e25882730a2103468b880d11ee6450c34d843d010503467bb8025019e00443fe849a819f07ec21e87bd179e275c45d86f30acd030e21e88c48167000446292970dc1020e00088c5252e119a033c767095a09bc0b188e4809f1c340cd4035a33e1cec8cd402d803e0f540de809702f629d2011c483002e2cfa00fc01f005200b42b285190046132423881810859008e01685650a32007c01483db006a00b426e866f0aca146428e801f0052008c314403582f2033c2fd402d805a013c041802d825202cc00f806707b600b43378111005213ac17d863903fa158401a80f7027e030c7da919f22be432c83b81f501de0bd403082d30d4614cc4f08349045e0234063c0af0e6d))) (q (ReplayFast.packedGroup 6 0xd7c4c442438f7a21ec10392290fce48aa103c4ab0a92493a0bcc3d902f2434c01592c6827f0c3c015813e82f3090c2ab924b248605e47df419584ae102c032413f8b1e0ccc0df410f821e0662027c25b04ae081c09f802d1342090433a83d90cce195c305873b039612ac027413f84ae04fc0ca421f84de1de403e807f0df2218c301838f119605ca09fc20704ae1cec81383d9043e19c409f819913423f5402d925e843f0d5c0cc89a10962496c32f925e840f095c205821f00ca1cec0c7861b0f7a21ec7ea8207144a496a138cc2324bd087e12b821f0329081e2a8820684871db449a88c504863eca10fc25708161cec10f426d937e1b6a133c00f04c71cec7ea425da02e096e39d902684b31c14911418f80560c3c3134091861e063c048425783da095c128c793240108d611c8a6084531aac0178677069a094461e823506b20a0c114808d060a0b3212bc02f10cd063e0c782558b1e0b4a0d9c2a3134100e624981b305fa00e2106d161041a3dda129c7052001092e437843908ce2312124c4ab2626143c49a42458d520de20fcc1f90425090e21e92308483199c109422f8aae1db210fc0652429087680e86252041016e11f8a6b05f20874418804300b50876258826f0d0229aa10ac4bd23c5084e1ee86750a4d011621d85d911fa0112106c4ab02c108267998f371e5a1f5479c41378f7a21ec45a8136840f102c86b8f570dfa291a0bcc4b1148d04de3b6923a81b7003c3d692f50f7a222c980883900cd0196358801d0926183422780db08f21f8c1fc8179091613ec03240db8d62124c306844f040e11e41818607026e036c14381aa840f1ac4249860d089e11e4181860704b9081633084d283fb004c98041b7802e004c83441b5802e003c7cd404d809a41320cfc67103110636009800f1e8d06261ef86a282bb01348a84155815e17aa063c27d018d04368e687951f1903f62cf818d14d902ae13882c700d100b633a8036800b001417b802d015603f407d8027000a0434013921d249a48b492784a9186626fc9008653002e190c50490d28157001417b80aa821b0a4c3f088a306ba0c3c1858019056e057404640ab800a00b407e817503ca009c05589bf0ca6190c2b781510b4624cc2a8854f21c503f6002801913e900b60168004816f04344fa404f93a62622016c027137e00640aa86530e520ddc0cf8305011a09f41788ad4800b001400ac285004e02dc0c480150ca219c412082330f2e0d2439b82bf011a0c1412b81e6802b062405b8285004e0fd4193868f06160adc046834305a20dbc1184005809e41f400280270cee00b4027922d06ee0c3c4c48677004e0ddc17a806f249e3c0c7838c33240200547e0404f928e001401680fd009e05d40a8873b002630cc90a85210e0617fc2e740fd928e009c0028119009e19dc39d896f06ee0c14185814703b2496c7ea86e318664852027c005009e02ee0269178805b00b407e4005800a48740f28005800a02ec07d922d036a1f8417a81b703bb0c3c86941b5a49a493c83e8fc10952004c5048a4713922bcc5e784f921a649142a2847d086a48040c7877d147e0a9205dc1b50fc20c3c17a873b12de3f5405d908c837b155c5048a6712a106de927907d01b23f020dac005004e02cc0cac151019a06620a8c73b247d047e08f81b5049502ee2a88a1c8167002c00483d908b500160f689f5021a02cc92680b3249e268405d89f5021a0014059813d02a249140fe859f24020b547e0846f0eaa1e520a8d245240210e40ca40bb93ea043400280b3027a077405d91d9248a065421e8fc0816730cc002873b13ea002c92d8fd5242a10e405940bb8d52198c05d4005800a48740f2800593ea043409e8151036e001433889f50016009c4c489a106ee0bd451c87ad248e4aac0de907c836f054461981b683bb07740f6c1e52439047e33886a3036a047a0f2c73b244d077608c89f5021a04f40ee81e503da07f64c49245183e12940fe907b0e0e3efa0fec54910e241f47e0837b0db107960ee89f5021a046461981ed249a27d4086813d03ca26840fd9243248e3efc8ff8439067d07ee2ab9201248a3f04211924883db0774619811913121cec92d92150d9242320dec5570379079686890cf215604a47a7400593ea1aa4338800483bb009c33881d906ee06d618581b483b319c433f41c58a9a26ba0dec9af1f8106de4a389890e7648543638fd4836b0c140a341998e764982086c4cf0526043444741959f820cfc92440058cb20012094c43d067d043601383fe81cf091428d404d8dda04a407d8049803e455200aca1d002a00041bd8b41110a04342a285550a9609b412184a5086a1194024804d090211fc0cc40e3832a28ba049c1af005e19dc07186b1150a27f407382770452024c166827b0fb506be1a6890e834719dc18783e714922f6a07ec02f0cee16bc15084c90a4a0ddc2c4830f01fa15b432a860500a611d2016c02f07b6002433b82a10992149401683770b120c3c2b685b502f60d6a040c0290d62132404088b10c0229cc24782ad07e616ba06dc01d0c1a036c270413da2f204a6094813d01f60344094419b8b66101a0b3c3bb02cd066615789f6825304a407d914701063dda0c9ca6d14ee163a0c4c2850b3e190c1af8a6d0ca20bcc11940b7850a0f943d983b714c2194418580b7064d) (q (ReplayFast.packedGroup 6 0xcf4098822f2225024e2ab80e1003e024c1bc85b70d622b1423a847d092e3e62049c0170aae024c078c76d23cd024e00b85570ba2129c358859b067a04c40cf910b08463d8203dc01f019d019e01180670b4e47ea03ac023003e0a6c01c891502ea059491e855709622d643b0849e80cf00e4011801f019e155c909842b0ed901162bf86568073008c022803900ce202c33a801f07be0962033c023008a007c03d8023008a00e40338a39001e007c7d6406788be007c033807500b6472a033c12308be007c8fa91cb0c361a6201cc023008a007c01c8067242d021608d85f480cf019c00b8675003e0f7c0eb40398046011400f92170cea190c3568039010a019a01cc00f0026007c0da80391e85021600f8a3900f747d4016922280cf010c032c67501d601ec2144045808a0214011404f802e0c3c53b825501f90116011801f008a0194912801f00ce0d7c187859f05a60b5419e804f24421e147d6404f903649d447291ca808b0114011801f009e06bc864404f808a008c00f89152192190c1878a770ca20b4c2c783490226064a022c023003e48940498017008a008c02787b313fe036e2cd851d0d7a0aaa027c02307da007c022845f0536245403a8165009d024e049802301b6019c0158866804324541af830f10da29dc541855d00420482049c02300ca021600f922680cb03840228023003e019404280932449036e00f91f48127010c00f80db1f5902161a687b3076e2774185808503360502042c37104ea0232032c023003e011422f829b122a01d40b283ed003e4894027c01f095a2d64027800f1f59013e1fd93190ebe1d8407840458046007c022921700ca0212022c04f0046007c90b80e1002e007c0498045014b16dc28d8ac50f9611d2022d22521fe229c0224093802e010c00f85d1094e0d342cd833d026243fa042c01f01124322033c01f2191019600f80e32191013e011801f242e007c06791f4808b23c42528c1f2445010e00f91ca804701140119016805f005c51c4023808a493c01180450086013c00b8065005e48b2032c023009e005c2ab893500c900be13d855f2489008e022921d005e19dc022802303ba0dda011c045243a0194022804f004600bc33b83db002e187c3829248804701940228043009e005c01193010f7a1eb441c888b25ea019c9264023808a00bc33b8043009e005c0428175134200bc33b822900464922042c61f23b249342568803090a4922032c045008648b2022c25b009e005c02282490109011639d9227009e010c39d8085008a024c017867700c9024e04981e50cea0f6c1fe862c8127005c3d692f5260220e43de888b24c2019e480806702e9021639d8043247d019631e90e2808b1cec8f4873b03ca013c017867707b6010c00b923f0c3e09c2021c04f008a01940219015007e401c33a8017014a404421c80930109029633a86ad0fb1024e43980a48087013c02280650086024c33a83dd002e28e438292468127024c13d8093009e01140328043043619d4321810e8127013c022806501261ab433a83dd0d461c141f081fa821f0f7400b870502f1024e0218065008a013c01f867507ba005c51c87052431010e027804500ca010c4d086ad0cea005c5428287031608e403d81e903e2044c0d2820b103a4b843fc877f1f7101ee14385a1150a1ab4182808d0c82084a021c6ad007e005c8e38287031e016c0c581ab218643ec11c833d1f5605940988a691682166c40e86c313b611e495684a508fa01ec0218ace80cb01140329016810b190c7ef4065808a013c0328085021e434c015830f249a0ddc33882d3248a0cf4049892e821f01944c489a101c71ac435081b2810b01140328085243a011410d81a321a502160228065134248740ca90d280cb01140278065010a493a049c8c111c9021600b8557045e231421d8fbc80cb01140278065249a487400b80e3114e4922032c0650d622682032c065010a0f948e3408581262682032d21d220a01948ec4045810a043c0278045037e005c1ee8675014e1c14103ca3921b9029e18784a1014e20ea0dfc1bf042501160878045040e42cc4138212840f063c4b74045810a043c02780170aa21ab433a83dd0f7a21ec35c8207008a098a103c6a323bd075e51c8258837f005c3de8a3910f61ae4020410f821e096a0d9c02b061e129c2cf813f03660cc40f3410f83320214258804f021e005c3b68bcf0a9e10e413d925a821f005c08741b3835e0c3c0158a85027e044c0f34085810a013a0cac30f07ce00bc33b81af05a606fc19b858e81233d640488fc8810b02140f280170f6249d400092bf0cee00bc3c3873b24be038e3548a10810b06cc0f24065805e038a02dc2870d5e30f2027c04f24021e4c027c257009e003c13384f71e6a016c3eb8fae80b7099c04284f6809f016c016804f202e016c33a806507b2199c32b860b1311019612b804f00b601940ca89a103ae28e492341d78bc648b20cac24100b505e686890ab1e9e1bec86740658816019480b818f13121ef443d82072459016e027825702f2016c80b89a1249a493c121840b053609ec13784b121a63f04916924500560c3c2e181ff06ee305c0eb8b9880b7013c80b835704ae013c0bc924d13423f0402d924882f3013c12b819502f2405a13fc34d0f6627741858275028d05e60bc824304f7) (ReplayFast.packedGroup 6 0x852033c021008a016c01181f923a5013e05e91d2808b008c01086750c86011402790b300bf19d4321801f050e1abc02f83290a3209845f186090569017e00f851d093a0562027c045004219d432180652165011601080390046017c02285450aae146428e82610b362f8c30482b5009e4742022c04500ce474c49a80172385019e8e98935111a004c2cd855920cd011633a8287010a0f7c357804480bf008401c80230426019402f80670a8a155c28c851d21e6166c1b0813080cf0084011806500be01d487a405f8426005c33383b0809f12ac0c39312808f20147c640218072008c02380210246013c02f864300ce05f42a28073061e0b4c19e86430ca2167c413923d111a22d4511859b10e221d423e851b257e49d43a18227044a099411c823f01fa1ba40078fca80bf013c0118021008e00e4091805f21c201cc2a2851d0b3609bc86684ef0ebe438a039c26f09621de40a681d5067a21d416886c324ea230c16a807d00fe23cc37c84f30566180c1c78173043e20543ca8ab680bf007c2db851d02b2151414e8143067a0534870404f8046008402f81af00ce151402791e680cf0c3c169851d027221b2027c0390962008c0108047009e017c0d7835f00ce470c00b91d30dee477a033c0390042008c2cf82d5035e0d7c023804f0c1e043202fc047004209fc859404f86f205f43588643216500ae1c9858f069d00860118915008e00e4027802b004204ec0398017012100c657d832915b100ae027821b0046011c01c805f21c200ac187859f05a6018416a834f00620e4c3b48a8080bf245409d8067002e12c43b685450a32147c427843b1eb1013e0118915008e00e402f807b004343840109213002e21b42a2830f00c20b4c1af804f10324b8493b824b116a48c203dc0230072011c48a805f00f6005c048830f10da0b4c030854503aa21c495f804f809e187407e40918eda151428e859b112a433203dc023008e017c03d90b30042470a03dc0230072011c48a83df00e600ac0c1830f0b3e21b41698545027e0754438826d257e03f2039d0c101a21d8c3b6405f80462454023805f0a8a21b403d8073215d01ee02380390046245402f854510da146428f84b100f6005c427843908760244859407b808e008c48a805f0a8a21b4033c01f019e430202fc0230072011c02f806723ce01ce07190e080cf005c0ea8871257e4a5c03390b3061e03f416980610c39019e25880e31eb217442d88017003e0b64049870a80bf011c01c805f2386038c860405f8046021c04490b2808f019c01c802300e601ec00b804700be15142ab851d0b36029444a923a814b008c2a285190a3e00e42ab80170962213c21d871b1f69017e00b8123015a017c25587351fa5017e09180ad2479011e03d801700e6019c01c8023038e24540ba87bd0a7a222c02f85450aae147491d859b008d017e00b9301103a1eb495587bd049621bc0b280e1003e255c07682f503220c6416782d305aa0cf494086eb026212d411d823d0b36173428e851b02b21c9428f85ef07d60b6421b8201105e138c1be805f0e822db203dc039004601ec2ab8763242901ee0338073004601ec0918039015a029406a800b001e097c7d440d58bc648f2056c4b104de07543bc814d10ea0cf4361927505a201fc03e8a6b11e60b540b7823d068213cc159885510a603543a880ad0f2a1c9a03dc07300ce00e4011817500f615142ab85190a3a166c06d923b2422225429c80132111036e0b284b104de083c3db87dd246e0a2c8fc407b807201cc0ba8067004601ec06d800b04be484a06dc07b126a48f2052c137001e3f4203dc4b104de203c0ea407380ce038401c8023003e01cc00b80a5002e01ec2ab92610a7a445203dc01704361db4889807592ae0bd416782d300c20b5419e834f250a04c41c981f10b36077c0f4407380ce038401c8023003e01cc2db851d02b22b1423a8545053a124c0a1833d029a484a039c0670072008c03985450aae036c03a807b2421036e56c90f680eb155c078853c80e701cc03d921280e712c413781d510ea1b0c93a8c5511e6443c03990f880cf008c03a80670072036c00b81370a8a14742cd811281b7043c2a2851d0b36036c089d23f13fe4982087c13701b7004c91f9261242a0e74846407580ce038401c8023003e01d41bc85b70d62147428d8ac523ca151428f8475096211f424991c1002e106203ac0670072008c06d85450a32147428f859b00ea005c08788051f2d043e253833d02624444258863e81e3007c00780cf1f4d036e011803900ce01d400b80db0eda479206dc0e1003e174425386b10b3616c419e8131222212c40cf9109087218ec427809388fa147c29f85190bae138203ac02300ce007c03a80cf238101d601184a7067a17442cd803900ea04c4005800f145e07847d34075810e43da033c0390046007c2ab806708be12ac45a829b10e221dc94b931907da01d406d888d0b36146c28f809305b23e62049c0e10aae024a06dc7b301b62232049c01f111a166c0ac829d0556169c8e140758aae038400f891502ea05943dd8b5916a20bd43ad8329059e2d5c3a0851a80cf008c033809307da00e48e980750f660edc18582d5247a0d343f38871257e0c7497282770469024e01c8023012603c41bc86b10d52478a078c0170aae03c42e884a70b36)))) (q (q (ReplayFast.packedGroup 6 0xbd417780fd003203541314109802e259207ec3ab0b320bd417780f780323f0406ac1f50876042c2dc40d18066012406880d501b3251c83e40d58066012400b80d50002142c13140d581a2005c000850b1f81034606883df002e1c6c3de880504963f24069c6251fa5034626d88051f9d01f607e8f54809300cc02480d10036071c03e80fa81a3006c07d801b027a0f7c2b4862501de45c2024c0490197006c07d4073803620fa024c01b0066012400d83ab0ad2201c8b0404987c201240418f70806701cc01980d081830f740654033818201cc069801b00461bd401984af01ba0352019c01b004609a401982d51526037411f814900263d2206ac1fd210d034e07b825c818301cc06080d18036008c802814b0026165c83840c180e603042d3852901ba41d400d80230026052a060c0730b4e006c011801d04ba1bd40fe80dd20f2199c0694073818201cc12840cd804a01841698109142e05fc1a74073818203540688073095e1f0c131873b0173066405c925e80e713440f280dd07b2006c39d894712de01cc7ea923f046e033492d8a390332189492f40d189a2037406c80d120f9036627b921b1f561a9c86140d181ba13dc1ec8989025e28e47e080d101b2491c92586252485035606e80c109a2035400d807681ab006c8b4904b2296426c0688f6c801b3db4006904a8183169c06080f101aa03161ef86ad0c46133c44780cb0fde12cc2d885ab032e031429685190a6a1222078c53b05de192436b80f901e103068fa81c700fa0f7c08680c101ab006c22d80d481834854089801b08b6009451c920f1f5218940609208822741c47d480d12181043e3568038821b006c8a340fd8c4a3d42078c33b0e9903b622f801b038e01c402f80cb8cb6032a073c21d2049038e255887b1116191c45a40db87ba032a016c5b10059036600689970f3d0356097921281a7171437a40d185fe0362067c6af173d032e3568b9e817b41ac4ce8f9c815b293c07340a98ff60d2c2d98142814b155c0e2409395622af429f4091a36e12a48df4089802202a2042c26b1381020624e857080ff007c040407d81f215e203dc0050a5501d600f815880e7063419c40658f060702031c01f1589017e09e815c80b71aa40694005800a0082011c0231fe9013e3338152809345040088f708047008c07d4039883601c2011c5a7004500b626585a48047008c024402ba26218948994023804204f4011801f005601c433691370d5e0622015c06320a2451c22f86f10419008e011813d003e0572011c021003e4554015866d0046458435681888057007c0388023a24e12ac0b140218056169c01180211fe9008e0108023005a45aa018c0cb0ba100b60168021009100b60109147004200b409e86750c86427a016c021027a00b4018805b0072017c356857b00ca44d487287bd0f5a21ec955804e80bf017c896405b827a016c89b4031806200e42bd821b027a458435690eb0f7a1eb443d92ab22f6013e33a85490f76129417a82d300c20e5c148834e807315ec01c40318af600c401cc4ab0f7a21ec0b085491ee900c609e81f922c100b6010802322d2155c2bd88c508763db2015c02122d6008e03b802180460084018802b005a016c7fe8039200a403c26d84bd204100b60118021006200ac01c802d200a409400b900f016a3cea01cc01f0b6e05f428e851b0c86151428f8ac508ea11f48028a5d10d249dc805841308763cea015c0310042008c01c804f00ea245400f9005002e3f8c1af830f10da29dc16980610a8a00ac07e881924ee403c8059025081a4072027c04f00720084039802280eb19d43218fe280e7086c0448fe2809f008c0108039122a013c7f1830f10da29dc541855d08a20482027cfe301c63ff201cc0230062008401c804f005a01cc33a8075002e401203ac3df0f7a28e4129824b043901ce807845108021c6c812402d804200b4011404f804600e40188021005a013c039805f1ff901ce07087bd10f640144028208809f00841cc4039804200c41cc8023003e00e4354900b033e4014077901c807300e40108031073228e4810403980460084018802d073200e47fe40458fa6185a01cc6b1033e1ef443d8039200603bc80d40398a9223f42ab90050c764072016c01f201500860228023004219d43218031005a12f4039402d8062008c010802d008a00e425e804f06a21b6a027c1f9009e072c2558a39241a1cd47e6404f8bc60a9a018c5a7004500b60228023004200b4018804e80e7081c00b90c0809f19d4321804f097a081a027c017093500c601180210cea190c120801f006100b60118045004200e4016807302ea12f4027855700f601d2027c04f02ca086c33a895705ea0b4c0308377067a0d3c0018ba9096a0ef411c814500d501ce039855700f612f403a407b802e0e2a03aca3924bd01ce25e80730e6628e48874073843601d4027c017084100b602280210072008c016804f00e615142ab85190a3a14e42cd818d112a072a039c6990bfa019c46284350655019e009800f1e91013e1208020808b008433a8643008a016c8598021008a016c01181f900720f7c02785450aae146428e91d10a3e166c255846911024a5c56c91c1002e1bdc15891dd0c4a4782027c021008a016c01181f90072013c03388b5111a21c42cd92970a36147c8e1801724fe) (q (ReplayFast.packedGroup 6 0x4c229800680b3036400a807f000e1ac4009801f007a0214471825c802b00540f68093000e0054912900b01b2006c02f801311c6015e0fa8fac802b1a8407e80d9003604f4009840b0d6201ac00a805700b611f402c80691f4e1cac7df40698e763f0202cc00701be094200ac06b000e071c0368ac10ba216c42d58007038e01b40568915094e0d24205805901b2006c09e80130d6203a40758a7d021201a413283cb091a065c34f852d05aa146454980150a6a27147e440eb800e08e4123883b104a0bd432d811081d317442d880ad094e0d240b380e9011a065c123806881d316342ae81050bf20c1c001808d048e17aa035c4a706920d0c03583cb05c620ec19780e90cb6209408a874c81d3129c0358349079620ec19782f505c6102c07e809301b2001c00d813d00261ac40e3867908c203a423c847d079e1d2c28f80eb04ca29f411c8111810a269a075c1d11052203412840e9894e1ac42ce874b09e2150c31783f681271ac40bb8007038e03ac2e884a701d201ac28383cb0126044433c84610a5a0b8c31541118ee61a9202cc6b1000e071c15c805910fe14fa035c343069201aa02bc639091a015a07ec5a701f9036606c804d9e92169c00d804d003e41d44029070802b07dc98485f0800f00540038003002200540d8852305ca0234141834906a606b41184015802a0042087c01f2331036e35883f101d218dc296803708c2036c28c891b091104261b18232805b00b40cb84fe80f3007c1f884ed00f103f635886a10cce042201bc52d0e9a162c28c401181fa464c01b801f233200447c4404988160122086c0f50431042e0db81f28107415c2cc8125000a0f7c07a89be802346d4008873b23490046008808282134b7424984f100ad03f62d38037806e469207dc01b0045037e35885d2800300048e7400b8f32462c11f86b5033a24c400586bb0a7605c4177816b01bd03de7c3831f1f0103d6013802081e729542b840ed806a00a48e240e78fbe2e3422040d383de0082035c08d048e01aa061c5b302f6050a044c00f03fe10f406193010eaa2742039c23f00e501ee253834306921ac41f8837909660e0c34880e9011a24542c68088806b034c01a807b2311034e00d911a806b169c01a407b80f6466c00f9195100a3df2022c017008a092a067c65b019d034699d8203061604b2043c0d31ff2007c068801b0046402c79d81f5100a40140078ad9010e151407382d508f6069c17a88190f6649dc58e832a81cf0edc2e540d38042034408e933a81a3032c7fc80291ff9032e00d8020817f155c06140bb8876053a05cc4a5140a0982045c3df0c4902262ae8307020901fe350807e80d729f405f869c80cf18941259182802b0054010400d803e09740358067003e0034044924511ee4932006c00d00d50226033873b24b601ac47b8198810b07dc0fa8fc880cf112c033878d003e0422006c0130019019e00d806b0d1a008a006c017001e3ea406e8f488003006c07d800d0002004c0798066801b19b4006873b24b5012600d804920850006000800d01ba251a033c675236a1cec006c00d00cd01ce21e81bb0eaa11aa006c01b01f619b400680f32489003600080dd003613dc006400184a219b40449245010a032c32880890ce600044d080730075022600d873b0112005c14b40898e76022400d917a8113021439d866d01e6496a042c0670cea1e6404280670cda19d439d91ab0872006c89280170221021603386730cea1cec8cb407b8e76467a033c6752349016e23c887908ed015e2f98478807f2f5c02d84990b06307c2ef808b0eb900de39d91b480670e0c10b8a19049e1e82014c033006e005c01480570296096a014c033006e000402b83db005226fc39d8067007e314c05c826280cf005c03387810499019e00b83db0ce61e047a48fb71aee35ec290870504463f3a02bc001006600dc1ed8017003e006c0978453147207d403d80d31f7500de0198001006e02ec06e80670f02098a01bc001006600dc00f808900ae139c7cf857d1ffd015e00f80850436037400e84f701a2039c0fa81cd10424afc0d2823f00ae124c2578b132481015e00f9245089625f4359805681a3007c06e84f70aee405a044c001003e09443668000806f19cc00f83db01a200dc7cf8fff03ea0bac044403781ce19cc00f803703924922073c01f01ba13dc0a58f3481a31b3405dc01f04a1022638291fc80d7006c05d40338002006c00f80fa800301240f6804900021e347d6400187be0124019801b01e23da402f80ed0ad245241ef801b26021ef44038001105222e4437914f06f61894044914c8093012410d80d101ce166482b8391069e0f141e1836b06d203d400c806a81eb0bbc1ee80190e460e12073c3dd038e16641779057069600641e0832d01ea0c4a068c03301a2005c02483dd01fa03dc37a86871472114c0fb80e681fb00cc02480d101fa03dc40e8829021603dc7a48fc10d0e1cac2ed8fd2821707d4231410984c63f0207ec01701fa4c0437a85c9002e0f7451c812f01cd03f60628805002e093207bc0172601034600d804908be0f740e3810f02790126068815101a20124019922d01ab20147db40d18066012406880d50b320bd482b833d24fa099495280f702121cec0cc832324b5023e177808f08a103de2cc82f505de03c407b40d58b32) (ReplayFast.packedGroup 6 0x7c2d3803100e217248e140318b4e0134012801b038e005422f800b011e017401885c903ee024402c931516fe3e2a031c0151f32169c40291c2809b169c00a804d2386022c00d8025002a0174028c8051f31013600a91de804b009400f804d00a2091490b4051809a043c00f83df00a203d44df8057060a0c2c0af921700b7198425e86a9093208840cf80ab0dc900ae07a802b00410146068810e809b043c068845f021e12f401080f500b6012408c804300830d14026806304fa01440204063803e025404e80b10302018a021c119009212f400f82d113ba030c18e815f015e076413e809909b2151c021405b821e03d41ef8021137e00ac02b830b00b6031c18e405b821e008402b83050616057c07a83df137e00ac00a8661097a00242c0833d05960d3c1b685910e9219c402d81eb04ca005400f93112395016e0e9869518521cda02bc0f500420054167806105a60b8c020834f0806079a015c015003e167c187802b019a056c0b382e905a60e540794051860a20ea026c29d088601d2021c01f008613d428c87430dcd01261a59364808f005c49b92e10495000e001809c808718c42eb404184fa0a3c046400b8036002a015c29d0ac617e2005c00b0b4e029c01591930b4e00ac00a8029238500ae00580a7003e00ac016803580524662016c015008500ae00a802d23a600d401680150b4e023c00580a700620f7c02080490de2076c125802a808300d42e48805005a00542d3808f0016029c01886ed07be3e444158f3f02d2076a01ac02d002a002c0539117100a3de2016c08f0016029c0148035005200542d380a7006200b40208050805b00a400a85a7014e00c41ef8625005a00a405385a707be189400a803101de20147c0404189b600a48d8400b801600a400d80410021002e00d8015226e006c023800b00ae00542d3808f0062013400f91cb00b600548c3405b802a17248ef90b3002a214432d808b00d20b541b980670e8e147c03581f100b501ae341847b05620bfc8f0406994860b3c051869e80b7022c32d885106e6019c3a3822b07a214b4396805a80cf007c3b787410a32146c2d9857080b7028405486dc80af169c02ac0152385013600a91d3008e00a401a40478036010633a8021052603d434788a30fc2002c25e830b028e0af41618099012a130c0318135019100f61ef8019804e22fa005c01b0b4e002c0108041003200a47fc80350e2a023c35d40198082002c01085a7002a0f7c047808700621ef401e917d00ce006201ec0150079010600a801f2396002c01080338052004200cc015085e00d2005c5a7002a006404580330082011c8e180290016463a023d119005244a2020c0190116010428f8033011e00542b48047009a01440148807226501464039120809b15a4026802909b63e0c08780bb20b1013600a801f0f7a201c43791c905b23e4a023c015003e00d40768029008e44b2020c01f0c6900fe00f832900c500ee14e818480670064045865b003e03d43f081d905260c2c31a86dd063a14cc08a87130e921cdc04e80b109ae128a00cc033003200e60878025802a007c01491ca803300542d3808f006600c400c802480630ed401486ba804b005400f803500e200a48db85c92399006601985a70032009401887bd0f5a21ec3e78039100a03da01cd18d20aa1b647bd403381ea19d44518293056e0432018c5a7002a00c485090a9097a1dda018c7bd100e092c85184bd21a900962d3802d004a425a016c7bd100e092c88f84bd22d9009688c80f50fc20a4c17a81bd228900662d3801500521eb493b8019226a4254898831f22510066014864508a500561ef80070036005422f8019005a00cc2d3808f00621abc06780250d1200ec85c40258072021c0188a1906920a34357879707be033c10b81b9002a117c944802502ce107c0e1808d00a22b04160856b0132184c14e84c304c21d1c2ae864e8063005422f808f0b4e00cc0188019009a004c38d9212807300e400a8031007e006201cc033002a117c2d3808f20e100ce00380310032201402085c9002e00b400a83df0de21c6c40380e3010e00e40b381c300663f2a020c007006200642e4801508be0f7c04780d9019e420a01fc16901c500e603e8f52805b0064003802d0b4e00e40b68452807300b400380e10032005422f80310b9200e435781b90f7a201c98080b901c62074043828d1432085c3cb83490e2608e404d81a9057e0b5404682cf065e01045eb8116807300c40168019002a201438d8fd2806300b4003801908a6001c00c801f00ad00b62d380190026005c07890708033006c00f805f0036008c50c83490d5e0a343cb81b9042e005422f801f070600cc5eb8ac1003202b40b388250c6a192c32d86130a5a0204073851d04c2040a00cc3df00321c8c07282e10e260b3c19680d700aa026c1088062802b00c43588039002a03042538349040a12cc016838301b614b436e862a80731b5c07c858d00f100c601880070036071c00f83df007e04f4357803880b320744148414807f169c01880d523f500c600f921701e21ac41f2801f21fe007c003801b0b4e042c00a8691010e00c4358803f018200ec03d90c4807f006c00f8023007e03c400a403f80361a448a4403d80521c548e94015807e006c00a807f0046036400a8059000e071c358803d0636))) (q (ReplayFast.packedGroup 5 0xc00040198006005e1288009002a005c00d801900ed005e00b80198fea001a00bc003003645aa00ac0031341002e00181ec8013098c0018fc0800b000c00d80048007002400580630005002e016800980520024008400381f600540058002802b03140014009800600c404380b70015000e004800305a60b3c00a8671002d005600f80108007006c2d38015000600a400c813d00a2470a001c0030021007e2d38019003604f401480550052006400a80508033007c00480390ce2006200fc03900070c2c1828009003600840ec808d01ea0d7c00180150cb6067c08f86dd00ca00ec01b86b313ea112404b80b100a611ca00cc2d3059e005e06982df03c500262d38009003e4894004802f0056032c012801f0056005c00483df0032017c7d686ef2441009600f802b002e002400183df23da47bc8f891f30e3e00c40438019004e3e6c4df805f08b607fc8348985103222a434287570eaa009450e90b4806301bc065402f8006007c911402b802e002400f8034802f00b4004c02b0196169c0158017001200c409e802700060f7c2c08033147200ba019c3df004e1604001830f0b3e0b4c16a833d0f52480c37f8fa2806300f4015402fa41a480c7d180bf217500ae00a802b005e005c00480030062169c8c6918f02523dea018c029002d00be2d38009002e006c09e8003240a484490580731f49005e00a802b002e00242d38015238202247c54017802a00242d391ba8013005c00a800923bd00ae00d805c8013002400d802f0279005e00d813d002e03ba012c30f01fd002600d80030012495409e80250b92000c8d84025802e10e401280f5004218cc01581ff008e092c0ab82390fa64b842d8804b0f0a027c16a82d10b3e16b44d2839e8057000c7e740258b6e0402004c13d002e000c015800924a202d47e1400980120092015c003100a3ec2012c003100a3f2a004c439002e1b7a001c003002a03c401980d1048a011402d80570616057a001c025008603c401980d1019600ac1ef8027001212f409e85a70062007c020803f0c6a015c28f830b0076000c132827d063a0cf41138839108a02f416c8fb6808703c401980d1019600ac1ef8027001202cc018845f008200fc02b830b0076000c132827d11560c72020c0f100660344065802b004e12f40218049008100ce0198030807f00fc130404587760f0c1a789dc806300c400a9187097a00c400a9187004a034409e80f5010600ac0268045002a42ca022c0151f32009404185a7002a470c21d9067014a011417a813323bd01362d38015238201347cb402b80420464015404d900a0092018c04d0cf6006c0e38025002a) (q (ReplayFast.packedGroup 3 0x54003801b00160024011801907b2037407e866700020364009800f02d2232400e8003202d00760019301105200742588273259a1db437c83b30eca3efa00ec0032499003e00d802304b6037406c80130016092406e800b01b2004c3de887b247a041c91f4009802a002400c83d90016199c000801d003e002c003801b027a07d4007802104f2091c1194021825620ea00fc3490ed50076003801b07b2199c000813d03ea003c00f80dd0042018416782d305c60d24116808d003a0552010c00707b2199c000801b027a07d4007812a803f001c1a683b70f66277416a82e905ea049c0e78a61104208e495f81a08003) (ReplayFast.packedGroup 1 0x2001400840018052000c00b8001002a0024366800d000d002600a804f0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42376 : (runProg 6 (evenMask 217) (s42376,get4 s42376 0) p42376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h68 h69 h70 h73 h89 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s42376 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3443,Z7132,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1014,Z4968,(R (R Z7753 u61 61) u125 125),Z1014⟩,⟨Z1759,Z5482,Z1759,Z1759⟩,⟨(R u48 Z2410 48),Z6268,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z331,Z3661,(R Z7281 u123 123),Z331⟩,⟨Z1184,Z5068,Z1184,Z1184⟩,⟨Z1929,Z5679,Z1929,Z1929⟩,⟨Z2647,Z6436,Z2647,Z2647⟩⟩,⟨⟨(R Z559 u73 73),Z3884,(R (R Z7467 u61 61) u125 125),(R Z559 u73 73)⟩,⟨(R Z1381 u25 25),Z5203,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2071 112),Z5813,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2822,(R Z6648 u123 123),Z2822,Z2822⟩⟩,⟨⟨Z771,Z4839,Z7571,Z771⟩,⟨(R u32 Z1575 32),Z5336,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6104,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3201 122),(R Z6812 u68 68),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R (R Z7166 u61 61) u125 125),(R u65 Z70 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4992,(R (R Z7786 u61 61) u125 125),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1801,Z5537,Z1801,Z1801⟩,⟨(R u48 Z2462 48),Z6318,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z359,Z3716,Z7322,Z359⟩,⟨Z1200,Z5091,Z1200,Z1200⟩,⟨(R u70 Z1969 70),Z5707,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2678,Z6480,Z2678,Z2678⟩⟩,⟨⟨(R Z617 u68 68),Z4216,Z7496,(R Z617 u68 68)⟩,⟨(R u32 Z1426 32),Z5237,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨Z2843,(R Z6696 u123 123),Z2843,Z2843⟩⟩,⟨⟨(R Z904 u17 17),Z4901,(R (R Z7611 u61 61) u125 125),(R Z904 u17 17)⟩,⟨(R u96 Z1607 96),Z5359,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2304,Z6142,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6842 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3530,Z7202,Z159⟩,⟨(R Z1116 u6 6),Z5016,Z7818,(R Z1116 u6 6)⟩,⟨Z1839,Z5561,Z1839,Z1839⟩,⟨(R u112 Z2482 112),Z6363,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z475,Z3820,(R (R Z7361 u61 61) u125 125),Z475⟩,⟨(R u96 Z1242 96),Z5139,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2010,Z5749,Z2010,Z2010⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6568 u61 61) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4739,Z7526,(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5269,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u122 Z2182 122),(R Z5958 u68 68),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z2988 122),(R Z6754 u68 68),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z932 u81 81),Z4926,(R Z7650 u123 123),(R Z932 u81 81)⟩,⟨(R u96 Z1647 96),Z5381,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2346 u125 125),Z6180,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3331,(R (R (R Z6868 u61 61) u68 68) u125 125),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3618,Z7230,(R u70 Z293 70)⟩,⟨(R u70 Z1141 70),Z5043,(R (R (R Z7851 u61 61) u123 123) u125 125),(R u70 Z1141 70)⟩,⟨Z1873,Z5597,Z1873,Z1873⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z6398 u61 61) u125 125),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z512,Z3862,(R (R Z7394 u61 61) u125 125),Z512⟩,⟨(R u89 Z1336 89),Z5183,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2028,Z5778,Z2028,Z2028⟩,⟨Z2781,Z6604,Z2781,Z2781⟩⟩,⟨⟨Z720,Z4776,(R (R Z7545 u61 61) u125 125),Z720⟩,⟨(R u32 Z1533 32),Z5303,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,(R Z5998 u68 68),Z2226,Z2226⟩,⟨(R u57 Z3012 57),(R (R (R Z6792 u61 61) u68 68) u125 125),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z980,Z4942,(R Z7680 u123 123),Z980⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u112 Z2378 112),(R Z6228 u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R Z7066 u123 123),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3452,(R Z7143 u123 123),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1022,Z4972,(R (R Z7758 u61 61) u125 125),Z1022⟩,⟨Z1763,Z5496,Z1763,Z1763⟩,⟨(R u112 Z2430 112),Z6278,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z335,Z3668,(R Z7288 u123 123),Z335⟩,⟨Z1188,Z5072,Z1188,Z1188⟩,⟨Z1951,Z5686,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6448 u61 61) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z564 u73 73),Z4056,(R Z7477 u123 123),(R Z564 u73 73)⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z2829,(R (R Z6652 u61 61) u125 125),Z2829,Z2829⟩⟩,⟨⟨Z775,Z4854,Z7589,Z775⟩,⟨(R u32 Z1579 32),Z5342,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z6114,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3234 u61 61),(R (R (R Z6817 u61 61) u68 68) u125 125),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,Z7174,(R u65 Z127 65)⟩,⟨Z1070,Z4996,Z7799,Z1070⟩,⟨Z1811,Z5543,Z1811,Z1811⟩,⟨(R u48 Z2468 48),Z6330,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z377 u6 6),Z3759,Z7333,(R Z377 u6 6)⟩,⟨(R u32 Z1210 32),Z5104,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5712,Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R (R Z6492 u61 61) u125 125),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z628,Z4536,Z7502,Z628⟩,⟨(R u96 Z1440 96),Z5255,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u58 58),Z5861,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2867,(R (R (R Z6712 u61 61) u123 123) u125 125),Z2867,Z2867⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4905,Z7619,(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5366,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2318 u61 61),Z6152,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,(R (R (R Z6847 u61 61) u68 68) u125 125),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3564,Z7207,(R Z163 u3 3)⟩,⟨Z1125,Z5020,(R (R Z7826 u61 61) u125 125),Z1125⟩,⟨Z1846,Z5565,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z6370,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z497,Z3825,(R (R Z7369 u61 61) u125 125),Z497⟩,⟨Z1250,Z5145,Z1250,Z1250⟩,⟨Z2016,Z5757,Z2016,Z2016⟩,⟨Z2764,Z6576,Z2764,Z2764⟩⟩,⟨⟨Z678,Z4746,Z7531,Z678⟩,⟨(R u89 Z1503 89),Z5274,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2198,(R Z5966 u68 68),Z2198,Z2198⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R (R Z6763 u61 61) u68 68) u125 125),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z941,Z4930,Z7655,Z941⟩,⟨(R u96 Z1651 96),Z5391,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z6188,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R (R (R Z6873 u61 61) u68 68) u125 125),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3633,Z7248,(R u70 (R Z297 u69 69) 70)⟩,⟨Z1160,Z5055,Z1160,Z1160⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5612,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6410,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z531,Z3868,(R Z7409 u123 123),Z531⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5189,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u48 Z2039 48),Z5786,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2785,Z6614,Z2785,Z2785⟩⟩,⟨⟨Z738,Z4783,(R Z7550 u123 123),Z738⟩,⟨(R u96 Z1547 96),Z5307,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2236 u123 123),(R Z6008 u68 68),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3075 u58 58),(R Z6797 u68 68),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z984 u81 81),Z4946,(R (R (R Z7687 u61 61) u123 123) u125 125),(R Z984 u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5430,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z6238,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3422,Z7082,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,Z7152,(R u1 Z39 1)⟩,⟨Z1037,Z4976,(R Z7764 u123 123),Z1037⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5508,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6290 u61 61) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z345,Z3675,Z7302,Z345⟩,⟨Z1192,Z5076,Z1192,Z1192⟩,⟨Z1956,Z5695,Z1956,Z1956⟩,⟨Z2670,Z6460,Z2670,Z2670⟩⟩,⟨⟨Z569,Z4084,(R Z7484 u123 123),Z569⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨(R (R Z2105 u9 9) u33 33),Z5827,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2834,(R Z6668 u123 123),Z2834,Z2834⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4863,(R Z7595 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5347,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z6122,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z6823 u68 68),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3517,Z7189,(R Z139 u68 68)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5002,Z7804,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1815,Z5547,Z1815,Z1815⟩,⟨(R u112 Z2474 112),(R Z6344 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u70 Z383 70),Z3763,(R Z7341 u123 123),(R u70 Z383 70)⟩,⟨(R u32 Z1219 32),Z5114,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z5727,Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z6540,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4628,Z7506,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1450 96),Z5260,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2167,Z5870,Z2167,Z2167⟩,⟨Z2878,(R Z6738 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z923,Z4913,(R (R Z7626 u61 61) u125 125),Z923⟩,⟨(R u32 Z1635 32),Z5373,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2332,(R Z6164 u123 123),Z2332,Z2332⟩,⟨Z3321,(R Z6858 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3589,(R (R Z7214 u61 61) u125 125),(R u70 Z285 70)⟩,⟨Z1130,Z5030,Z7833,Z1130⟩,⟨Z1856,Z5577,Z1856,Z1856⟩,⟨(R u113 Z2511 113),Z6376,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z501,Z3829,Z7378,Z501⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5152,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2020,Z5762,Z2020,Z2020⟩,⟨Z2773,Z6584,Z2773,Z2773⟩⟩,⟨⟨(R Z695 u6 6),Z4757,Z7535,(R Z695 u6 6)⟩,⟨Z1519,Z5286,Z1519,Z1519⟩,⟨Z2204,(R Z5976 u68 68),Z2204,Z2204⟩,⟨(R u122 Z2998 122),(R Z6773 u68 68),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4934,(R Z7665 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5404,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6202,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,(R (R Z6879 u68 68) u123 123),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z308,Z3642,(R (R Z7256 u61 61) u125 125),Z308⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1911,Z5652,Z1911,Z1911⟩,⟨(R u113 Z2605 113),Z6418,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3876,Z7427,(R (R Z538 u3 3) u9 9)⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R u48 Z2048 48),Z5794,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,(R (R Z6626 u61 61) u125 125),Z2796,Z2796⟩⟩,⟨⟨Z742,Z4794,(R (R Z7556 u61 61) u125 125),Z742⟩,⟨(R u96 Z1557 96),Z5313,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2240 u123 123),(R Z6016 u68 68),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u122 Z3093 122),(R Z6801 u68 68),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z989,Z4950,Z7737,Z989⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R u48 Z2402 48),Z6248,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3428,Z7089,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3489,Z7158,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1041 u68 68),Z4981,Z7777,(R Z1041 u68 68)⟩,⟨Z1797,Z5526,Z1797,Z1797⟩,⟨(R u48 Z2456 48),Z6298,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z349 u69 69),Z3703,Z7312,(R Z349 u69 69)⟩,⟨Z1196,Z5082,Z1196,Z1196⟩,⟨(R u70 Z1960 70),Z5702,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2674,Z6468,Z2674,Z2674⟩⟩,⟨⟨Z591,Z4152,Z7491,Z591⟩,⟨(R u32 Z1419 32),Z5230,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5834,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2838,(R Z6684 u123 123),Z2838,Z2838⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4875,(R (R Z7604 u61 61) u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5355,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6134,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z6828 u61 61) u68 68) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z155,Z3524,Z7194,Z155⟩,⟨Z1095,Z5012,(R (R Z7811 u61 61) u125 125),Z1095⟩,⟨Z1821,Z5555,Z1821,Z1821⟩,⟨(R u112 Z2478 112),Z6352,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z470,Z3799,Z7356,Z470⟩,⟨(R u96 Z1235 96),Z5132,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2004,Z5743,Z2004,Z2004⟩,⟨Z2749,Z6552,Z2749,Z2749⟩⟩,⟨⟨Z660,Z4733,Z7522,Z660⟩,⟨(R u96 Z1457 96),Z5265,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2171,Z5887,Z2171,Z2171⟩,⟨Z2892,(R (R Z6746 u68 68) u123 123),Z2892,Z2892⟩⟩,⟨⟨Z927,Z4922,Z7645,Z927⟩,⟨(R u96 Z1643 96),Z5377,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2342 u125 125),Z6174,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3325,(R Z6863 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3614,Z7222,(R u70 Z289 70)⟩,⟨(R u70 Z1137 70),Z5034,(R (R Z7839 u61 61) u125 125),(R u70 Z1137 70)⟩,⟨(R Z1868 u68 68),Z5583,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3858,(R (R Z7387 u61 61) u125 125),(R Z507 u73 73)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5164,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2024,Z5771,Z2024,Z2024⟩,⟨Z2777,(R Z6596 u123 123),Z2777,Z2777⟩⟩,⟨⟨(R u70 Z706 70),Z4768,Z7540,(R u70 Z706 70)⟩,⟨(R u32 Z1523 32),Z5291,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2210,(R Z5990 u68 68),Z2210,Z2210⟩,⟨Z3005,(R (R (R Z6778 u61 61) u68 68) u125 125),Z3005,Z3005⟩⟩,⟨⟨Z970,Z4938,(R (R Z7672 u61 61) u125 125),Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5413,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z6212,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7043,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3649,(R (R Z7271 u61 61) u125 125),(R (R Z321 u3 3) u5 5)⟩,⟨Z1177,Z5064,Z1177,Z1177⟩,⟨(R Z1922 u69 69),Z5667,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2626 u123 123),Z6426,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z548,Z3880,(R (R Z7452 u61 61) u125 125),Z548⟩,⟨Z1370,Z5199,Z1370,Z1370⟩,⟨(R u112 Z2064 112),Z5805,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6636,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z761,Z4820,(R (R Z7563 u61 61) u125 125),Z761⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6026 u61 61) u68 68) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3180 u58 58) u61 61),(R Z6806 u68 68),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z997,Z4958,(R Z7746 u123 123),Z997⟩,⟨Z1754,Z5472,Z1754,Z1754⟩,⟨(R u48 Z2406 48),Z6260,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R (R Z7106 u61 61) u125 125),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R Z7135 u123 123),(R u65 Z19 65)⟩,⟨Z1016,Z4969,Z7754,Z1016⟩,⟨Z1760,Z5484,Z1760,Z1760⟩,⟨(R u48 Z2411 48),Z6270,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z332,Z3663,(R (R Z7282 u61 61) u125 125),Z332⟩,⟨Z1185,Z5069,Z1185,Z1185⟩,⟨Z1930,Z5681,Z1930,Z1930⟩,⟨Z2648,(R Z6442 u123 123),Z2648,Z2648⟩⟩,⟨⟨(R Z560 u73 73),Z3885,(R Z7472 u123 123),(R Z560 u73 73)⟩,⟨(R Z1383 u25 25),Z5205,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2073 112),Z5814,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2823,(R (R Z6649 u61 61) u125 125),Z2823,Z2823⟩⟩,⟨⟨Z772,Z4843,Z7572,Z772⟩,⟨(R u32 Z1576 32),Z5337,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),Z6106,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u122 Z3203 122),(R Z6813 u68 68),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R Z7168 u123 123),(R u65 Z71 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4993,(R (R Z7790 u61 61) u125 125),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨(R u48 Z2463 48),Z6322,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z360,Z3733,Z7326,Z360⟩,⟨(R u32 Z1203 32),Z5092,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,Z5708,Z1971,Z1971⟩,⟨Z2679,(R Z6486 u123 123),Z2679,Z2679⟩⟩,⟨⟨Z618,Z4236,Z7497,Z618⟩,⟨(R u32 Z1430 32),Z5242,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2158,Z5857,Z2158,Z2158⟩,⟨Z2864,(R (R Z6698 u61 61) u125 125),Z2864,Z2864⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4902,Z7612,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5360,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,Z6146,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6843 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3531,Z7203,Z160⟩,⟨(R Z1121 u6 6),Z5017,(R Z7821 u123 123),(R Z1121 u6 6)⟩,⟨Z1843,Z5562,Z1843,Z1843⟩,⟨(R u112 Z2483 112),Z6364,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z478,Z3821,Z7363,Z478⟩,⟨(R u96 Z1244 96),Z5141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2013,Z5751,Z2013,Z2013⟩,⟨(R Z2758 u53 53),Z6570,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4741,Z7527,(R (R Z670 u69 69) u73 73)⟩,⟨(R u89 Z1497 89),Z5270,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2184,(R Z5960 u68 68),Z2184,Z2184⟩,⟨(R u122 Z2991 122),(R Z6755 u68 68),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z933 u81 81),Z4927,(R (R Z7651 u61 61) u125 125),(R Z933 u81 81)⟩,⟨(R u96 Z1648 96),Z5386,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2347 u125 125),Z6182,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3333,(R Z6869 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u69 69) 70),Z3619,Z7233,(R u70 (R Z294 u69 69) 70)⟩,⟨Z1143,Z5044,Z1143,Z1143⟩,⟨(R (R Z1893 u5 5) u33 33),Z5603,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2554 113),(R (R Z6400 u61 61) u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z3863,(R (R (R Z7397 u61 61) u123 123) u125 125),Z518⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5184,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2029,Z5783,Z2029,Z2029⟩,⟨Z2782,Z6606,Z2782,Z2782⟩⟩,⟨⟨Z724,Z4778,Z7546,Z724⟩,⟨(R u32 Z1534 32),Z5304,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,(R Z6000 u68 68),Z2228,Z2228⟩,⟨(R u57 Z3015 57),(R Z6793 u68 68),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z981,Z4943,(R (R Z7681 u61 61) u125 125),Z981⟩,⟨Z1723,Z5423,Z1723,Z1723⟩,⟨(R u112 Z2385 112),(R (R Z6230 u61 61) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R Z7067 u61 61) u125 125),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,(R (R Z7144 u61 61) u125 125),Z35⟩,⟨Z1024,Z4973,Z7759,Z1024⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u112 Z2431 112),Z6280,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z336,Z3670,(R (R Z7289 u61 61) u125 125),Z336⟩,⟨Z1189,Z5073,Z1189,Z1189⟩,⟨Z1953,Z5692,Z1953,Z1953⟩,⟨Z2662,Z6454,Z2662,Z2662⟩⟩,⟨⟨Z565,Z4060,(R (R Z7478 u61 61) u125 125),Z565⟩,⟨(R u89 Z1397 89),Z5217,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2084,Z5824,Z2084,Z2084⟩,⟨Z2830,Z6656,Z2830,Z2830⟩⟩,⟨⟨Z777,Z4860,Z7590,Z777⟩,⟨(R u32 Z1580 32),Z5344,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6116,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3235 u61 61),(R Z6819 u68 68),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,Z7178,(R u65 Z128 65)⟩,⟨Z1072,Z4997,(R Z7801 u123 123),Z1072⟩,⟨Z1812,Z5544,Z1812,Z1812⟩,⟨(R u48 Z2471 48),Z6334,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z378,Z3760,Z7336,Z378⟩,⟨(R u32 Z1215 32),Z5105,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5714,Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z6534,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z634,Z4560,Z7503,Z634⟩,⟨(R u96 Z1444 96),Z5257,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z5862,Z2164,Z2164⟩,⟨Z2869,(R Z6731 u68 68),Z2869,Z2869⟩⟩,⟨⟨Z920,Z4907,(R Z7621 u123 123),Z920⟩,⟨(R u32 Z1629 32),Z5367,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z6154,Z2326,Z2326⟩,⟨Z3318,(R Z6849 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3566,Z7208,(R Z164 u3 3)⟩,⟨(R u70 Z1127 70),Z5021,(R Z7828 u123 123),(R u70 Z1127 70)⟩,⟨Z1847,Z5573,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6371,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z498,Z3826,(R Z7375 u123 123),Z498⟩,⟨(R u89 Z1281 89),Z5146,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2017,Z5758,Z2017,Z2017⟩,⟨Z2769,Z6578,Z2769,Z2769⟩⟩,⟨⟨(R Z692 u6 6),Z4751,Z7532,(R Z692 u6 6)⟩,⟨(R u89 Z1504 89),Z5275,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2199,(R Z5968 u68 68),Z2199,Z2199⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6765 u68 68),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4931,(R (R Z7659 u61 61) u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1652 96),Z5393,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6194,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z6874 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3635,Z7249,(R u70 (R Z298 u69 69) 70)⟩,⟨Z1161,Z5056,Z1161,Z1161⟩,⟨Z1899,Z5621,Z1899,Z1899⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3873,(R (R Z7410 u61 61) u125 125),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1341 89),Z5192,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2044 48),Z5787,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2786,Z6616,Z2786,Z2786⟩⟩,⟨⟨Z739,Z4784,(R (R Z7551 u61 61) u125 125),Z739⟩,⟨(R u96 Z1548 96),Z5309,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2237,(R Z6010 u68 68),Z2237,Z2237⟩,⟨Z3077,(R Z6798 u68 68),Z3077,Z3077⟩⟩,⟨⟨(R Z985 u81 81),Z4947,Z7734,(R Z985 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5448,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z6242,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3424,Z7085,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3460,Z7154,(R u1 Z43 1)⟩,⟨(R Z1038 u68 68),Z4977,(R (R Z7765 u61 61) u125 125),(R Z1038 u68 68)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5511,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R (R Z6292 u61 61) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z346,Z3677,(R (R Z7306 u61 61) u125 125),Z346⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨(R u70 Z1957 70),Z5696,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2671,Z6462,Z2671,Z2671⟩⟩,⟨⟨Z573,Z4092,(R (R Z7485 u61 61) u125 125),Z573⟩,⟨(R Z1411 u123 123),Z5225,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2110,Z5828,Z2110,Z2110⟩,⟨Z2835,(R (R Z6670 u61 61) u125 125),Z2835,Z2835⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4865,(R (R Z7596 u61 61) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5349,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6124,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u125 125),(R Z6824 u68 68),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨Z152,Z3519,Z7190,Z152⟩,⟨(R (R Z1091 u69 69) u81 81),Z5004,(R Z7806 u123 123),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1817,Z5548,Z1817,Z1817⟩,⟨(R u112 Z2475 112),(R (R Z6346 u61 61) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z389,Z3764,(R (R Z7342 u61 61) u125 125),Z389⟩,⟨(R u32 Z1221 32),Z5116,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1997,Z5728,Z1997,Z1997⟩,⟨(R Z2731 u125 125),Z6542,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z647,Z4676,Z7507,Z647⟩,⟨(R u96 Z1451 96),Z5261,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2168 122),Z5871,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2887,(R Z6740 u68 68),Z2887,Z2887⟩⟩,⟨⟨Z924,Z4915,(R (R Z7629 u61 61) u125 125),Z924⟩,⟨(R u32 Z1636 32),Z5374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2334,(R (R Z6166 u61 61) u125 125),Z2334,Z2334⟩,⟨Z3322,(R Z6859 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3594,Z7215,(R u70 Z286 70)⟩,⟨(R u70 Z1131 70),Z5031,(R Z7835 u123 123),(R u70 Z1131 70)⟩,⟨Z1865,Z5580,Z1865,Z1865⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z504,Z3830,(R (R Z7382 u61 61) u125 125),Z504⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5154,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨Z2774,Z6586,Z2774,Z2774⟩⟩,⟨⟨(R Z697 u6 6),Z4758,(R Z7537 u123 123),(R Z697 u6 6)⟩,⟨(R u32 Z1520 32),Z5287,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2205,(R Z5978 u68 68),Z2205,Z2205⟩,⟨(R u57 Z3000 57),(R Z6774 u68 68),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z967,Z4935,(R (R Z7666 u61 61) u125 125),Z967⟩,⟨(R u96 Z1656 96),Z5405,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6204,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3359,(R (R (R Z6880 u61 61) u68 68) u125 125),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z309,Z3644,(R Z7263 u123 123),Z309⟩,⟨Z1167,Z5060,Z1167,Z1167⟩,⟨Z1918,Z5662,Z1918,Z1918⟩,⟨(R u113 Z2613 113),Z6420,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z543,Z3877,(R Z7432 u123 123),Z543⟩,⟨(R u122 Z1353 122),Z5196,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2050 48),Z5795,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,(R (R Z6628 u61 61) u125 125),Z2797,Z2797⟩⟩,⟨⟨Z747,Z4796,(R Z7559 u123 123),Z747⟩,⟨(R u96 Z1558 96),Z5317,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2241 u123 123),(R (R Z6022 u68 68) u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3098,(R Z6802 u68 68),Z3098,Z3098⟩⟩,⟨⟨Z991,Z4951,(R Z7739 u123 123),Z991⟩,⟨Z1751,Z5464,Z1751,Z1751⟩,⟨(R u48 Z2403 48),Z6254,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3430,(R Z7093 u123 123),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,(R Z7161 u123 123),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1042,Z4983,(R Z7780 u123 123),Z1042⟩,⟨Z1798,Z5528,Z1798,Z1798⟩,⟨(R u48 Z2458 48),Z6310,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3708,Z7313,(R Z350 u69 69)⟩,⟨Z1197,Z5083,Z1197,Z1197⟩,⟨Z1962,Z5704,Z1962,Z1962⟩,⟨Z2675,Z6472,Z2675,Z2675⟩⟩,⟨⟨(R Z612 u68 68),Z4172,Z7493,(R Z612 u68 68)⟩,⟨(R u32 Z1420 32),Z5231,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5835,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2839,(R (R Z6686 u61 61) u125 125),Z2839,Z2839⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4877,Z7605,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5356,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6839 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z156,Z3525,Z7195,Z156⟩,⟨Z1096,Z5013,(R Z7813 u123 123),Z1096⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z6354,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z471,Z3800,Z7357,Z471⟩,⟨(R u96 Z1236 96),Z5133,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2006,Z5744,Z2006,Z2006⟩,⟨Z2750,(R Z6562 u123 123),Z2750,Z2750⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4734,Z7523,(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z5266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2172 122),Z5930,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R (R Z6747 u61 61) u68 68) u125 125),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z928,Z4923,Z7646,Z928⟩,⟨(R u96 Z1644 96),Z5378,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2343,Z6175,Z2343,Z2343⟩,⟨Z3326,(R Z6864 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3615,(R Z7225 u123 123),(R u70 Z290 70)⟩,⟨(R u70 Z1138 70),Z5035,(R (R (R Z7842 u61 61) u123 123) u125 125),(R u70 Z1138 70)⟩,⟨(R Z1869 u68 68),Z5584,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6388,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R Z508 u73 73),Z3859,(R Z7390 u123 123),(R Z508 u73 73)⟩,⟨(R (R Z1332 u25 25) u58 58),Z5167,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨Z2025,Z5775,Z2025,Z2025⟩,⟨Z2778,(R (R Z6598 u61 61) u125 125),Z2778,Z2778⟩⟩,⟨⟨Z707,Z4770,Z7541,Z707⟩,⟨(R u32 Z1530 32),Z5293,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2217,(R Z5992 u68 68),Z2217,Z2217⟩,⟨Z3006,(R Z6783 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z971,Z4939,Z7673,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5414,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z6216,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R Z7051 u123 123),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3651,(R Z7276 u123 123),(R (R Z322 u3 3) u5 5)⟩,⟨Z1178,Z5065,Z1178,Z1178⟩,⟨(R Z1923 u69 69),Z5668,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2628,Z6428,Z2628,Z2628⟩⟩,⟨⟨Z555,Z3881,Z7454,Z555⟩,⟨Z1377,Z5200,Z1377,Z1377⟩,⟨(R u112 Z2065 112),Z5810,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2819,Z6638,Z2819,Z2819⟩⟩,⟨⟨Z765,Z4822,(R (R (R Z7566 u61 61) u123 123) u125 125),Z765⟩,⟨Z1572,Z5332,Z1572,Z1572⟩,⟨(R u48 Z2249 48),(R (R (R Z6027 u61 61) u68 68) u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z6808 u68 68),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z999,Z4960,(R (R Z7747 u61 61) u125 125),Z999⟩,⟨Z1755,Z5473,Z1755,Z1755⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7116 u123 123),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R (R Z7136 u61 61) u125 125),(R u65 Z23 65)⟩,⟨Z1017,Z4970,Z7755,Z1017⟩,⟨Z1761,Z5486,Z1761,Z1761⟩,⟨(R u112 Z2428 112),Z6272,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z333,Z3665,(R Z7285 u123 123),Z333⟩,⟨Z1186,Z5070,Z1186,Z1186⟩,⟨(R Z1946 u6 6),Z5683,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6444 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z561 u73 73),Z3886,(R (R Z7473 u61 61) u125 125),(R Z561 u73 73)⟩,⟨(R u89 Z1388 89),Z5211,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2074 112),Z5815,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2827,(R (R Z6650 u61 61) u125 125),Z2827,Z2827⟩⟩,⟨⟨Z773,Z4846,Z7573,Z773⟩,⟨(R u32 Z1577 32),Z5339,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z6108,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3208 u125 125),(R Z6814 u68 68),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R (R Z7169 u61 61) u125 125),(R u65 Z125 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4994,(R (R Z7793 u61 61) u125 125),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1809,Z5541,Z1809,Z1809⟩,⟨(R u48 Z2466 48),Z6326,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z372,Z3756,(R Z7330 u123 123),Z372⟩,⟨(R u32 Z1206 32),Z5097,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨Z2680,(R Z6488 u123 123),Z2680,Z2680⟩⟩,⟨⟨Z621,Z4384,(R Z7499 u123 123),Z621⟩,⟨(R u32 Z1431 32),Z5248,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u58 58),Z5858,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2865,(R (R Z6700 u61 61) u125 125),Z2865,Z2865⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4903,(R (R Z7617 u61 61) u125 125),(R (R Z906 u17 17) u50 50)⟩,⟨Z1624,Z5362,Z1624,Z1624⟩,⟨(R Z2316 u61 61),Z6148,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6844 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3533,Z7205,Z161⟩,⟨Z1122,Z5018,(R (R Z7822 u61 61) u125 125),Z1122⟩,⟨Z1844,Z5563,Z1844,Z1844⟩,⟨(R u112 Z2484 112),Z6366,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z480 u9 9),Z3823,Z7364,(R Z480 u9 9)⟩,⟨(R u96 Z1245 96),Z5143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2014,Z5752,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),Z6572,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z671,Z4743,(R Z7529 u123 123),Z671⟩,⟨(R u89 Z1498 89),Z5271,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2189,(R Z5962 u68 68),Z2189,Z2189⟩,⟨(R u122 Z2992 122),(R Z6757 u68 68),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z934 u81 81),Z4928,Z7652,(R Z934 u81 81)⟩,⟨(R u96 Z1649 96),Z5388,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3335,(R Z6870 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u69 69) 70),Z3620,(R Z7236 u123 123),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1148,Z5046,Z1148,Z1148⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5610,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6402,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z3864,Z7399,Z519⟩,⟨(R u89 Z1338 89),Z5185,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨Z2783,Z6608,Z2783,Z2783⟩⟩,⟨⟨Z735,Z4779,Z7547,Z735⟩,⟨(R u32 Z1535 32),Z5305,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2230,(R Z6002 u68 68),Z2230,Z2230⟩,⟨Z3018,(R Z6794 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z982,Z4944,(R Z7683 u123 123),Z982⟩,⟨(R (R Z1733 u33 33) u50 50),Z5427,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),(R (R Z6232 u61 61) u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,(R Z7080 u123 123),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3455,(R Z7150 u123 123),(R u1 Z37 1)⟩,⟨Z1028,Z4974,(R Z7761 u123 123),Z1028⟩,⟨(R (R Z1786 u33 33) u51 51),Z5503,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R Z6286 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z343,Z3671,(R (R (R Z7292 u61 61) u123 123) u125 125),Z343⟩,⟨Z1190,Z5074,Z1190,Z1190⟩,⟨(R u70 Z1954 70),Z5693,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2664,Z6456,Z2664,Z2664⟩⟩,⟨⟨Z567,Z4068,(R Z7481 u123 123),Z567⟩,⟨(R u89 Z1398 89),Z5218,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u57 Z2086 57),Z5825,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2832,Z6660,Z2832,Z2832⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4861,Z7591,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5345,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z6118,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R Z6821 u68 68),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R (R Z7187 u61 61) u125 125),(R u65 Z129 65)⟩,⟨Z1077,Z4999,(R (R Z7802 u61 61) u125 125),Z1077⟩,⟨Z1813,Z5545,Z1813,Z1813⟩,⟨(R u112 Z2472 112),Z6336,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z379 u6 6),Z3761,Z7337,(R Z379 u6 6)⟩,⟨(R u32 Z1216 32),Z5110,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z5720,Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z6536,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4576,Z7504,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1445 96),Z5258,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u122 Z2165 122),Z5865,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2872,(R Z6732 u68 68),Z2872,Z2872⟩⟩,⟨⟨Z921,Z4910,(R (R Z7622 u61 61) u125 125),Z921⟩,⟨(R u32 Z1632 32),Z5368,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,Z6156,Z2328,Z2328⟩,⟨Z3319,(R (R (R Z6855 u61 61) u68 68) u125 125),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3572,Z7211,(R Z165 u3 3)⟩,⟨Z1128,Z5028,(R (R Z7829 u61 61) u125 125),Z1128⟩,⟨Z1850,Z5574,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6372,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z499,Z3827,(R (R Z7376 u61 61) u125 125),Z499⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5147,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2018,Z5759,Z2018,Z2018⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R Z693 u6 6),Z4752,Z7533,(R Z693 u6 6)⟩,⟨(R u89 Z1509 89),Z5280,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2202,(R Z5970 u68 68),Z2202,Z2202⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6769 u68 68),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4932,Z7661,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5394,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6196,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,(R (R Z6876 u68 68) u123 123),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3639,Z7250,(R u70 Z299 70)⟩,⟨Z1162,Z5057,Z1162,Z1162⟩,⟨Z1900,Z5638,Z1900,Z1900⟩,⟨(R u113 Z2602 113),Z6414,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3874,(R Z7421 u123 123),(R (R Z534 u3 3) u9 9)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5193,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2045 48),Z5788,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,(R Z6622 u123 123),Z2787,Z2787⟩⟩,⟨⟨Z740,Z4789,Z7552,Z740⟩,⟨(R u96 Z1549 96),Z5311,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2238 u123 123),(R Z6012 u68 68),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3078 u58 58),(R Z6799 u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z986 u81 81),Z4948,Z7735,(R Z986 u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5451,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z6244,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3464,(R Z7156 u123 123),(R u1 Z44 1)⟩,⟨(R Z1039 u68 68),Z4978,(R (R (R Z7768 u61 61) u123 123) u125 125),(R Z1039 u68 68)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5522,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6294,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3680,Z7308,(R Z347 u69 69)⟩,⟨Z1194,Z5078,Z1194,Z1194⟩,⟨Z1958,Z5697,Z1958,Z1958⟩,⟨Z2672,Z6464,Z2672,Z2672⟩⟩,⟨⟨Z588,Z4128,(R (R (R Z7488 u61 61) u123 123) u125 125),Z588⟩,⟨Z1413,Z5227,Z1413,Z1413⟩,⟨(R Z2130 u121 121),Z5832,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2836,(R (R Z6672 u61 61) u125 125),Z2836,Z2836⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4866,Z7597,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5351,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z6130,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u123 123),(R Z6825 u68 68),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z153,Z3521,Z7192,Z153⟩,⟨(R (R Z1093 u69 69) u81 81),Z5006,(R (R Z7807 u61 61) u125 125),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R (R Z6348 u61 61) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3793,Z7353,(R Z404 u68 68)⟩,⟨(R u96 Z1229 96),Z5122,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2001,Z5730,Z2001,Z2001⟩,⟨Z2734,Z6546,Z2734,Z2734⟩⟩,⟨⟨Z648,Z4720,(R Z7510 u123 123),Z648⟩,⟨(R u96 Z1452 96),Z5263,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2169,Z5872,Z2169,Z2169⟩,⟨Z2890,(R Z6741 u68 68),Z2890,Z2890⟩⟩,⟨⟨Z925,Z4916,(R (R (R Z7632 u61 61) u123 123) u125 125),Z925⟩,⟨(R u32 Z1638 32),Z5375,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2336,(R (R Z6168 u61 61) u125 125),Z2336,Z2336⟩,⟨Z3323,(R (R Z6861 u68 68) u123 123),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3595,Z7217,(R u70 Z287 70)⟩,⟨(R u70 Z1133 70),Z5032,(R (R Z7836 u61 61) u125 125),(R u70 Z1133 70)⟩,⟨(R Z1866 u68 68),Z5581,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z505,Z3831,Z7383,Z505⟩,⟨Z1307,Z5156,Z1307,Z1307⟩,⟨Z2022,Z5765,Z2022,Z2022⟩,⟨Z2775,Z6588,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z702 70),Z4760,(R (R Z7538 u61 61) u125 125),(R u70 Z702 70)⟩,⟨(R u32 Z1521 32),Z5288,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2208,(R Z5980 u68 68),Z2208,Z2208⟩,⟨(R u57 Z3002 57),(R Z6775 u68 68),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z968,Z4936,Z7667,Z968⟩,⟨(R u96 Z1657 96),Z5407,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6206,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R (R (R (R Z6883 u61 61) u68 68) u123 123) u125 125),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z310,Z3645,(R (R Z7264 u61 61) u125 125),Z310⟩,⟨Z1170,Z5062,Z1170,Z1170⟩,⟨(R Z1919 u69 69),Z5665,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2614 113),Z6422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,Z3878,(R (R Z7433 u61 61) u125 125),Z546⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,⟨(R u112 Z2058 112),Z5798,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z6630,Z2807,Z2807⟩⟩,⟨⟨Z748,Z4816,(R (R Z7560 u61 61) u125 125),Z748⟩,⟨(R u96 Z1559 96),Z5318,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2242,(R (R Z6024 u68 68) u123 123),Z2242,Z2242⟩,⟨(R Z3103 u123 123),(R (R Z6804 u68 68) u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z992,Z4952,(R (R Z7740 u61 61) u125 125),Z992⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u48 Z2404 48),Z6256,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R (R Z7094 u61 61) u125 125),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,(R (R Z7162 u61 61) u125 125),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1044,Z4985,(R (R Z7781 u61 61) u125 125),Z1044⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨(R u48 Z2459 48),Z6312,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z352 u69 69),Z3710,(R Z7318 u123 123),(R Z352 u69 69)⟩,⟨Z1198,Z5085,Z1198,Z1198⟩,⟨(R u70 Z1966 70),Z5705,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2676,Z6476,Z2676,Z2676⟩⟩,⟨⟨(R Z613 u68 68),Z4192,Z7494,(R Z613 u68 68)⟩,⟨(R u32 Z1424 32),Z5234,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5836,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2840,(R (R Z6688 u61 61) u125 125),Z2840,Z2840⟩⟩,⟨⟨Z883,Z4882,Z7607,Z883⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2300,Z6138,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6840 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z157,Z3527,(R Z7200 u123 123),Z157⟩,⟨Z1100,Z5014,(R (R Z7814 u61 61) u125 125),Z1100⟩,⟨Z1828,Z5558,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6356,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z472,Z3810,Z7358,Z472⟩,⟨(R u96 Z1238 96),Z5137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,⟨Z2754,(R Z6564 u123 123),Z2754,Z2754⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4735,Z7524,(R (R Z666 u69 69) u73 73)⟩,⟨Z1466,Z5267,Z1466,Z1466⟩,⟨(R u122 Z2176 122),Z5934,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2984 122),(R Z6750 u68 68),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z930 u81 81),Z4924,Z7647,(R Z930 u81 81)⟩,⟨(R u96 Z1645 96),Z5379,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2344 u125 125),Z6176,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,(R Z6865 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3616,(R (R Z7226 u61 61) u125 125),(R u70 Z291 70)⟩,⟨Z1139,Z5036,(R (R Z7845 u61 61) u125 125),Z1139⟩,⟨(R Z1870 u68 68),Z5585,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2551 113),(R Z6394 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z509 u73 73),Z3860,(R (R Z7391 u61 61) u125 125),(R Z509 u73 73)⟩,⟨(R Z1333 u58 58),Z5173,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2026,Z5776,Z2026,Z2026⟩,⟨Z2779,(R (R Z6600 u61 61) u125 125),Z2779,Z2779⟩⟩,⟨⟨(R u70 Z714 70),Z4773,Z7542,(R u70 Z714 70)⟩,⟨(R u32 Z1531 32),Z5298,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2219,(R Z5994 u68 68),Z2219,Z2219⟩,⟨Z3009,(R Z6788 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z972,Z4940,(R Z7676 u123 123),Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5415,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),Z6218,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,(R (R Z7052 u61 61) u125 125),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3656,(R (R Z7277 u61 61) u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨Z1180,Z5066,Z1180,Z1180⟩,⟨Z1924,Z5669,Z1924,Z1924⟩,⟨Z2645,Z6432,Z2645,Z2645⟩⟩,⟨⟨Z557,Z3882,(R Z7459 u123 123),Z557⟩,⟨Z1379,Z5201,Z1379,Z1379⟩,⟨(R u112 Z2067 112),Z5811,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2820,Z6640,Z2820,Z2820⟩⟩,⟨⟨Z766,Z4825,Z7568,Z766⟩,⟨(R u32 Z1573 32),Z5333,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6028 u61 61) u68 68) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3182 u61 61),(R Z6810 u68 68),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z1001,Z4966,Z7749,Z1001⟩,⟨Z1756,Z5477,Z1756,Z1756⟩,⟨(R u48 Z2408 48),Z6264,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7117 u61 61) u125 125),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7138,(R u65 Z27 65)⟩,⟨Z1019,Z4971,(R Z7757 u123 123),Z1019⟩,⟨Z1762,Z5487,Z1762,Z1762⟩,⟨(R u112 Z2429 112),Z6276,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z334,Z3666,(R (R Z7286 u61 61) u125 125),Z334⟩,⟨Z1187,Z5071,Z1187,Z1187⟩,⟨(R Z1950 u6 6),Z5684,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6446 u61 61) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z562 u73 73),Z4012,Z7474,(R Z562 u73 73)⟩,⟨(R u89 Z1389 89),Z5212,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2076 112),Z5816,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2828,(R (R Z6651 u61 61) u125 125),Z2828,Z2828⟩⟩,⟨⟨Z774,Z4848,(R (R Z7577 u61 61) u125 125),Z774⟩,⟨(R u32 Z1578 32),Z5340,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6110,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3228,(R (R Z6816 u68 68) u123 123),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R (R (R Z7172 u61 61) u123 123) u125 125),(R u65 Z126 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4995,(R (R (R Z7796 u61 61) u123 123) u125 125),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1810,Z5542,Z1810,Z1810⟩,⟨(R u48 Z2467 48),Z6328,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z374 u6 6),Z3758,(R (R Z7331 u61 61) u125 125),(R Z374 u6 6)⟩,⟨(R u32 Z1209 32),Z5100,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z5711,Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R (R Z6490 u61 61) u125 125),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z622,Z4512,(R (R Z7500 u61 61) u125 125),Z622⟩,⟨(R u32 Z1432 32),Z5252,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2161 u58 58),Z5859,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z2866,(R (R (R Z6710 u61 61) u123 123) u125 125),Z2866,Z2866⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4904,Z7618,(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5363,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2317,Z6150,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6846 u68 68) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3536,Z7206,(R Z162 u3 3)⟩,⟨(R u70 Z1124 70),Z5019,(R Z7825 u123 123),(R u70 Z1124 70)⟩,⟨Z1845,Z5564,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z6368,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z483 u9 9),Z3824,(R Z7368 u123 123),(R Z483 u9 9)⟩,⟨(R u96 Z1247 96),Z5144,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2015,Z5756,Z2015,Z2015⟩,⟨Z2763,Z6574,Z2763,Z2763⟩⟩,⟨⟨Z677,Z4745,(R (R Z7530 u61 61) u125 125),Z677⟩,⟨Z1500,Z5272,Z1500,Z1500⟩,⟨Z2193,(R Z5964 u68 68),Z2193,Z2193⟩,⟨(R u122 (R Z2993 u121 121) 122),(R (R Z6762 u68 68) u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z936,Z4929,Z7653,Z936⟩,⟨(R u96 Z1650 96),Z5389,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z6186,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R (R Z6872 u68 68) u123 123),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u69 69) 70),Z3632,(R (R Z7237 u61 61) u125 125),(R u70 (R Z296 u69 69) 70)⟩,⟨Z1154,Z5053,Z1154,Z1154⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5611,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6404,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z522,Z3866,Z7401,Z522⟩,⟨(R u89 Z1339 89),Z5186,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2038 48),Z5785,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2784,Z6612,Z2784,Z2784⟩⟩,⟨⟨Z737,Z4780,Z7548,Z737⟩,⟨(R u96 Z1546 96),Z5306,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2233,(R Z6006 u68 68),Z2233,Z2233⟩,⟨(R Z3074 u58 58),(R Z6796 u68 68),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R Z983 u81 81),Z4945,(R (R Z7684 u61 61) u125 125),(R Z983 u81 81)⟩,⟨(R Z1734 u33 33),Z5429,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2387 112),Z6236,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3417,(R (R Z7081 u61 61) u125 125),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,(R (R Z7151 u61 61) u125 125),(R u1 Z38 1)⟩,⟨(R Z1036 u68 68),Z4975,(R (R Z7762 u61 61) u125 125),(R Z1036 u68 68)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5505,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2433 112),(R Z6288 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z344,Z3672,Z7295,Z344⟩,⟨Z1191,Z5075,Z1191,Z1191⟩,⟨Z1955,Z5694,Z1955,Z1955⟩,⟨Z2666,Z6458,Z2666,Z2666⟩⟩,⟨⟨Z568,Z4072,(R (R Z7482 u61 61) u125 125),Z568⟩,⟨(R u89 Z1400 89),Z5221,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u57 Z2095 57),Z5826,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2833,(R Z6666 u123 123),Z2833,Z2833⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4862,Z7592,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5346,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z6120,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z6822 u68 68),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3514,Z7188,(R u65 Z130 65)⟩,⟨Z1083,Z5001,Z7803,Z1083⟩,⟨Z1814,Z5546,Z1814,Z1814⟩,⟨(R u112 Z2473 112),(R Z6342 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u70 Z382 70),Z3762,Z7339,(R u70 Z382 70)⟩,⟨(R u32 Z1218 32),Z5111,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1994,Z5724,Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z6538,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4620,Z7505,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1446 96),Z5259,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2166,Z5868,Z2166,Z2166⟩,⟨Z2873,(R Z6734 u68 68),Z2873,Z2873⟩⟩,⟨⟨Z922,Z4911,(R Z7625 u123 123),Z922⟩,⟨(R u32 Z1633 32),Z5372,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2330,(R Z6162 u123 123),Z2330,Z2330⟩,⟨Z3320,(R Z6856 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3579,(R Z7213 u123 123),(R u70 Z284 70)⟩,⟨(R u70 Z1129 70),Z5029,(R (R (R Z7832 u61 61) u123 123) u125 125),(R u70 Z1129 70)⟩,⟨Z1852,Z5576,Z1852,Z1852⟩,⟨(R u113 Z2509 113),Z6374,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z500,Z3828,Z7377,Z500⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5151,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2019,Z5760,Z2019,Z2019⟩,⟨Z2772,Z6582,Z2772,Z2772⟩⟩,⟨⟨Z694,Z4754,Z7534,Z694⟩,⟨(R Z1516 u125 125),Z5284,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2203,(R Z5974 u68 68),Z2203,Z2203⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6772 u68 68),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4933,Z7662,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5396,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6198,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,(R (R (R Z6877 u61 61) u68 68) u125 125),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z300,Z3641,(R Z7255 u123 123),Z300⟩,⟨Z1164,Z5058,Z1164,Z1164⟩,⟨Z1905,Z5649,Z1905,Z1905⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3875,(R (R Z7422 u61 61) u125 125),(R (R Z536 u3 3) u9 9)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5194,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u48 Z2047 48),Z5792,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,(R Z6624 u123 123),Z2795,Z2795⟩⟩,⟨⟨Z741,Z4793,(R Z7555 u123 123),Z741⟩,⟨(R u96 Z1556 96),Z5312,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2239 u123 123),(R Z6014 u68 68),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u122 Z3092 122),(R Z6800 u68 68),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z988 u81 81),Z4949,Z7736,(R Z988 u81 81)⟩,⟨Z1749,Z5453,Z1749,Z1749⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3427,Z7088,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3488,(R (R Z7157 u61 61) u125 125),(R u1 Z45 1)⟩,⟨(R Z1040 u68 68),Z4979,(R (R Z7775 u61 61) u125 125),(R Z1040 u68 68)⟩,⟨Z1796,Z5524,Z1796,Z1796⟩,⟨(R u112 Z2437 112),Z6296,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3697,Z7310,(R Z348 u69 69)⟩,⟨Z1195,Z5080,Z1195,Z1195⟩,⟨(R u70 Z1959 70),Z5701,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2673,Z6466,Z2673,Z2673⟩⟩,⟨⟨Z590,Z4148,Z7489,Z590⟩,⟨(R u32 Z1414 32),Z5229,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2131 u73 73),Z5833,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2837,Z6674,Z2837,Z2837⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4874,(R Z7603 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5353,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6132,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R (R Z6827 u68 68) u123 123),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z154,Z3522,Z7193,Z154⟩,⟨(R (R Z1094 u69 69) u81 81),Z5007,(R Z7810 u123 123),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1819,Z5551,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6350,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z459,Z3794,Z7355,Z459⟩,⟨(R u96 Z1232 96),Z5128,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2002,Z5733,Z2002,Z2002⟩,⟨Z2748,Z6548,Z2748,Z2748⟩⟩,⟨⟨Z654,Z4732,(R (R Z7511 u61 61) u125 125),Z654⟩,⟨(R u96 Z1456 96),Z5264,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2170 122),(R Z5874 u68 68),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2891,(R Z6744 u68 68),Z2891,Z2891⟩⟩,⟨⟨Z926,Z4921,Z7644,Z926⟩,⟨(R u32 Z1642 32),Z5376,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,Z6170,Z2339,Z2339⟩,⟨Z3324,(R (R (R Z6862 u61 61) u68 68) u125 125),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3613,Z7219,(R u70 Z288 70)⟩,⟨Z1134,Z5033,(R Z7838 u123 123),Z1134⟩,⟨(R Z1867 u68 68),Z5582,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6384,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R Z506 u73 73),Z3854,(R Z7386 u123 123),(R Z506 u73 73)⟩,⟨(R Z1328 u25 25),Z5160,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2023,Z5767,Z2023,Z2023⟩,⟨Z2776,(R Z6594 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z703,Z4763,Z7539,Z703⟩,⟨(R u32 Z1522 32),Z5289,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2209,(R Z5982 u68 68),Z2209,Z2209⟩,⟨(R u57 Z3003 57),(R (R Z6777 u68 68) u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z969,Z4937,Z7668,Z969⟩,⟨(R u96 Z1658 96),Z5412,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z6210,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7039,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z320,Z3647,(R Z7270 u123 123),Z320⟩,⟨Z1175,Z5063,Z1175,Z1175⟩,⟨(R Z1920 u69 69),Z5666,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2617 113),Z6424,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z547,Z3879,(R Z7451 u123 123),Z547⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R u112 Z2061 112),Z5803,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6632,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z749,Z4818,(R Z7562 u123 123),Z749⟩,⟨(R u96 Z1560 96),Z5327,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6025 u61 61) u68 68) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3179 u58 58) u61 61),(R (R (R Z6805 u61 61) u68 68) u125 125),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z993,Z4956,Z7743,Z993⟩,⟨Z1753,Z5470,Z1753,Z1753⟩,⟨(R u48 Z2405 48),Z6258,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z7105 u123 123),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3496,(R Z7165 u123 123),(R u65 Z69 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z4991,Z7782,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1800,Z5531,Z1800,Z1800⟩,⟨(R u48 Z2461 48),Z6314,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z353,Z3715,(R (R Z7319 u61 61) u125 125),Z353⟩,⟨Z1199,Z5087,Z1199,Z1199⟩,⟨(R u70 Z1968 70),Z5706,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2677,Z6478,Z2677,Z2677⟩⟩,⟨⟨(R Z616 u68 68),Z4212,Z7495,(R Z616 u68 68)⟩,⟨(R u32 Z1425 32),Z5236,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨Z2841,(R Z6694 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z894,Z4900,(R Z7610 u123 123),Z894⟩,⟨(R u96 Z1606 96),Z5358,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2302,Z6140,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6841 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3528,(R (R Z7201 u61 61) u125 125),Z158⟩,⟨Z1102,Z5015,(R (R (R Z7817 u61 61) u123 123) u125 125),Z1102⟩,⟨Z1834,Z5560,Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6362,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z473,Z3813,(R Z7360 u123 123),Z473⟩,⟨(R u96 Z1241 96),Z5138,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2009,Z5746,Z2009,Z2009⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6566 u61 61) u125 125),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z667 u73 73),Z4737,Z7525,(R Z667 u73 73)⟩,⟨Z1474,Z5268,Z1474,Z1474⟩,⟨(R u122 Z2179 122),(R (R Z5951 u61 61) u125 125),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2985 122),(R Z6752 u68 68),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z931 u81 81),Z4925,Z7648,(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),Z5380,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2345 u125 125),Z6178,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,(R (R Z6867 u68 68) u123 123),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3617,Z7228,(R u70 Z292 70)⟩,⟨(R u70 Z1140 70),Z5042,(R (R (R Z7848 u61 61) u123 123) u125 125),(R u70 Z1140 70)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R u113 Z2552 113),(R Z6396 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z510 u73 73),Z3861,(R Z7393 u123 123),(R Z510 u73 73)⟩,⟨(R u89 Z1335 89),Z5178,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2027,Z5777,Z2027,Z2027⟩,⟨Z2780,Z6602,Z2780,Z2780⟩⟩,⟨⟨(R u70 Z715 70),Z4774,(R Z7544 u123 123),(R u70 Z715 70)⟩,⟨(R u32 Z1532 32),Z5299,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,(R Z5996 u68 68),Z2224,Z2224⟩,⟨(R u57 Z3011 57),(R (R Z6791 u68 68) u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z979,Z4941,(R (R Z7677 u61 61) u125 125),Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6226 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7061,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3658,Z7278,(R (R Z326 u3 3) u5 5)⟩,⟨Z1181,Z5067,Z1181,Z1181⟩,⟨Z1925,Z5671,Z1925,Z1925⟩,⟨Z2646,Z6434,Z2646,Z2646⟩⟩,⟨⟨Z558,Z3883,(R (R Z7460 u61 61) u125 125),Z558⟩,⟨Z1380,Z5202,Z1380,Z1380⟩,⟨(R u112 Z2070 112),Z5812,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2821,(R Z6646 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z767,Z4828,Z7570,Z767⟩,⟨(R u32 Z1574 32),Z5334,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z6102,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3184 u58 58),(R Z6811 u68 68),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z1005,Z4967,(R Z7752 u123 123),Z1005⟩,⟨Z1758,Z5480,Z1758,Z1758⟩,⟨(R u48 Z2409 48),Z6266,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7130,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42376 ok42376)
