import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s19968 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9372080980121890029592) (lf 1138823) (lf 1138823)) (node (lf 135802102669479) (lf 1125991174495322120) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1044943972181000234) (lf 5973401625) (lf 5973401625)) (lf 140204578889951)) (node (node (lf 82209907429036952849055752) (lf 7600959365160463040542) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325179) (lf 1107962482066276364) (lf 17114325179) (lf 17114325179)) (lf 8523604047) (lf 3522881)) (node (node (lf 121506572230797) (lf 8855392018564662329398) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044953874766045382) (lf 891803990382395412) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1117024664621220008) (lf 3473789)) (node (node (lf 1342130966160048171) (lf 1044912086343319560) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027432081) (lf 8560199059796312801302) (lf 14027432081) (lf 14027432081)) (lf 1684412239320891446) (lf 7822347307946563190800))) (node (node (node (lf 565285) (lf 7600842270470639566876) (lf 565285) (lf 565285)) (node (lf 12416639145) (lf 1098986069003108360) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 1108019656671526954) (lf 51133398278219) (lf 51133398278219)) (lf 3252619)) (node (node (lf 3557007381) (lf 7822239234749645635624) (lf 3557007381) (lf 3557007381)) (node (lf 1548465) (lf 1044913185855012878) (lf 1548465) (lf 1548465)) (lf 729169) (lf 3293523)) (node (node (lf 8191210140627843104910) (lf 9371909873022863589454) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928820162635) (lf 137447141097492) (lf 59928820162635) (lf 59928820162635)) (lf 13429788193594314408012) (lf 963877533915988008)) (node (node (lf 1062952877965025420) (lf 1125977980355592200) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8929206032956583854226) (lf 1107970178647670810) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2039929) (lf 8855139800492854706200))) (node (node (node (lf 13624254603) (lf 7822347314543632957468) (lf 13624254603) (lf 13624254603)) (node (lf 16845889723) (lf 1108000964973576200) (lf 16845889723) (lf 16845889723)) (node (lf 138003407855819) (lf 9076861041537218084932) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 7896026205551489900690) (lf 9371900844932887904296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 47834058006599) (lf 107761669537806) (lf 47834058006599) (lf 47834058006599)) (lf 1925351) (lf 3514795)) (node (node (lf 12081004709) (lf 10805673996) (lf 12081004709) (lf 12081004709)) (node (lf 130306960629901) (lf 1107996566926999572) (lf 130306960629901) (lf 130306960629901)) (lf 111225898279994892218925104) (lf 8855121781696298680336)) (node (node (lf 11879702697) (lf 82466190835720) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217476) (lf 7231871364596804927524) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204713140443) (lf 9371702677753190219800))) (node (node (node (lf 1171471) (lf 7379454321087469649950) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 945832893064839180) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 9224471024023693590598) (lf 8389369885) (lf 8389369885)) (lf 3424553)) (node (node (lf 1270064576834289691) (lf 9298086850338686091310) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1646665) (lf 84665214124052) (lf 1646665) (lf 1646665)) (lf 1621361844068098120) (lf 3457393)) (node (node (lf 22542605918217) (lf 14094180434) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378728590) (lf 7305658333195195957270) (lf 999913480378728590) (lf 999913480378728590)) (lf 2007157) (lf 7600815242275805528080)) (node (node (lf 133053390700690) (lf 1098962979258581000) (lf 133053390700690) (lf 133053390700690)) (node (lf 122609976631495) (lf 111061815083046) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672121417788) (lf 7896107267041817853976)))) (node (node (node (node (lf 1597579) (lf 7822131141761518780444) (lf 1597579) (lf 1597579)) (node (lf 12282290327) (lf 115454224187400) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 1126008766681628714) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230)) (node (node (lf 936845490254913678) (lf 7822347315643144585246) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819226783) (lf 7748524300655548481548) (lf 12819226783) (lf 12819226783)) (lf 14967070927) (lf 3293511)) (node (node (lf 990895282853224588) (lf 9372026953419035902006) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486246156383649867) (lf 11140382740) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 7315742763) (lf 3383707)) (node (node (lf 59926672416811) (lf 1107962482066030600) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 115458787917846) (lf 1728595) (lf 1728595)) (lf 140204444672215) (lf 8855391997673941401616))) (node (node (node (lf 11208417415) (lf 9297942725255005323292) (lf 11208417415) (lf 11208417415)) (node (lf 12416622745) (lf 945864778902454280) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 8707773037675025088580) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 30238650343447) (lf 7600959370658021179432) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 1107963581577723918) (lf 1630403) (lf 1630403)) (lf 1827037) (lf 3473749)) (node (node (lf 270361) (lf 9371909876321398472788) (lf 270361) (lf 270361)) (node (lf 130306155323595) (lf 1062957271447273492) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873101) (lf 963882483530252364)) (node (node (lf 25841409253391) (lf 91262015406088) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 107762474844186) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554793) (lf 6420178589958019465240))) (node (node (node (lf 909811796654784651) (lf 7896161312436369653788) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4094124085) (lf 15838576648) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 9076897070334237114436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 13745439023113) (lf 9298239969427482083368) (lf 13745439023113) (lf 13745439023113)) (node (lf 179226167328839) (lf 134149948997646) (lf 179226167328839) (lf 179226167328839)) (lf 1990851) (lf 3228003)) (node (node (lf 161631833489447) (lf 2105364) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535523106831) (lf 1098993765584617492) (lf 44535523106831) (lf 44535523106831)) (lf 1153054011597390000) (lf 6420169578360718196752)) (node (node (lf 16174686381) (lf 1044917583901540360) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269854716100) (lf 8560181053094384680996) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204578791611) (lf 7895990173451506008088))) (node (node (node (lf 43433863667727) (lf 9297915704756752678942) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564735) (lf 1107962482066096140) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 127556905664586) (lf 14832853149) (lf 14832853149)) (lf 3260715)) (node (node (lf 102815008776339) (lf 9298113871936450363438) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729259970569) (lf 10334978068) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803303) (lf 3277173)) (node (node (lf 89464347826477860678582280) (lf 16375513121) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965263) (lf 882787994900447254) (lf 7583965263) (lf 7583965263)) (lf 1675407238955171892) (lf 7379481334988652527632)) (node (node (lf 12685058213) (lf 891802890870751240) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 127554489745446) (lf 118211661586583) (lf 118211661586583)) (lf 139105067245757) (lf 8855364980474223640600)))) (node (node (node (node (lf 172041) (lf 9371657643955939688476) (lf 172041) (lf 172041)) (node (lf 135801968320663) (lf 134148203560968) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 13556596778) (lf 14564368585) (lf 14564368585)) (lf 1056893)) (node (node (lf 14161207443) (lf 9298122870339612098590) (lf 14161207443) (lf 14161207443)) (node (lf 466993) (lf 115458116829196) (lf 466993) (lf 466993)) (lf 17114587351) (lf 3195211)) (node (node (lf 86441664369572614550765582) (lf 8855392028460266979400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129207314784459) (lf 108856349114388) (lf 129207314784459) (lf 129207314784459)) (lf 16846266603) (lf 3539327)) (node (node (lf 97318390243469) (lf 747675606019325960) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823505580115) (lf 137449020801046) (lf 185823505580115) (lf 185823505580115)) (lf 140204310323383) (lf 9298239956233342550032))) (node (node (node (lf 1677860873) (lf 8855256896282189807644) (lf 1677860873) (lf 1677860873)) (node (lf 16711622809) (lf 945866977925742600) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9224281871739832057924) (lf 138003542139091) (lf 138003542139091)) (lf 3440913)) (node (node (lf 1252047979033067543) (lf 7822347321140702724136) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 46734412161093) (lf 82472901722126) (lf 46734412161093) (lf 46734412161093)) (lf 1810649) (lf 3424599)) (node (node (lf 1319065) (lf 9372081013107238862932) (lf 1319065) (lf 1319065)) (node (lf 130306960629963) (lf 1126007667169984532) (lf 130306960629963) (lf 130306960629963)) (lf 1135039063399415980) (lf 5756068777307456864272)) (node (node (lf 104465350049934) (lf 115454224007176) (lf 104465350049934) (lf 104465350049934)) (node (lf 64327135043605) (lf 7453376403172240179226) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812360888) (lf 7895918115857467949080))) (node (node (node (lf 95118293082253) (lf 8855401011470265925660) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107757) (lf 78074720927756) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 9002920943954426413126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440927)) (node (node (lf 101165808427158) (lf 7896161321232462676012) (lf 101165808427158) (lf 101165808427158)) (node (lf 118210990497927) (lf 82466190835732) (lf 118210990497927) (lf 118210990497927)) (lf 15638257831) (lf 3178857)) (node (node (lf 127005338443943) (lf 10335821850) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300559) (lf 16375513108) (lf 114912858300559) (lf 114912858300559)) (lf 16443662547) (lf 8855139796094808195088)) (node (node (lf 12550856885) (lf 747682203089190920) (lf 12550856885) (lf 12550856885)) (node (lf 65427317907539) (lf 945847186716180518) (lf 65427317907539) (lf 65427317907539)) (lf 9372081034555501002938) (lf 7379517368183718068248))) (node (node (node (lf 6420178585566483398790) (lf 7895990176750040891422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228309023) (lf 7231871351402665394188) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 135253487173706) (lf 16980353229) (lf 16980353229)) (lf 3424567)) (node (node (lf 8043492070650799079562) (lf 9298239972726016966702) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595147973) (lf 747687700647411732) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803273) (lf 3187075)) (node (node (lf 128104447402149) (lf 675616911396012040) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416017) (lf 1098960780235456534) (lf 5436416017) (lf 5436416017)) (lf 1135043461982863572) (lf 7379517363785671557136)) (node (node (lf 134702859460773) (lf 1107975676205760520) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191327264458147414166) (lf 945863679390810154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345131196) (lf 9371900836136794882072)))) (node (node (node (node (lf 303117) (lf 7895963154052764991516) (lf 303117) (lf 303117)) (node (lf 3825541145) (lf 945863679390810120) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 1098993765584617514) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 1946361877) (lf 9372080983420424912926) (lf 1946361877) (lf 1946361877)) (node (lf 1564861) (lf 738668406630416398) (lf 1564861) (lf 1564861)) (lf 17114587295) (lf 3359055)) (node (node (lf 122608365592731) (lf 9298239987019668127816) (lf 122608365592731) (lf 122608365592731)) (node (lf 8634004080183119200394) (lf 129749620178964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941613) (lf 963877532842246168)) (node (node (lf 130304812884133) (lf 1044913185854963720) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410953375891) (lf 91269800181786) (lf 120410953375891) (lf 120410953375891)) (lf 9372063017957968232630) (lf 6715317487938654404632))) (node (node (node (lf 40134926016521) (lf 7822320292945868685340) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107355) (lf 1044950569250865160) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 9076743947946906239044) (lf 138003676356819) (lf 138003676356819)) (lf 3211543)) (node (node (lf 100615985488007) (lf 9371873823335123632168) (lf 100615985488007) (lf 100615985488007)) (node (lf 112163609419970) (lf 91268994875406) (lf 112163609419970) (lf 112163609419970)) (lf 2105553) (lf 3408225)) (node (node (lf 99517413531813) (lf 2818842632) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323533) (lf 1107994367903711252) (lf 130306155323533) (lf 130306155323533)) (lf 62129722695761) (lf 7379382255796850196496)) (node (node (lf 3288670225) (lf 134148203380744) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785989) (lf 9224263834251578359834) (lf 121510330785989) (lf 121510330785989)) (lf 2056315) (lf 6715371531134182948888))) (node (node (node (lf 918820095555379338) (lf 9372026939125384740892) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685107357) (lf 76968632680460) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 127556637229126) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 1269787) (lf 7600959373956556062766) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 10066509844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1108013067185733798) (lf 3244397)) (node (node (lf 1035923583082487942) (lf 13288128545) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609439694991) (lf 7453178242589612261398) (lf 122609439694991) (lf 122609439694991)) (lf 2023667) (lf 7379409277394614468624)) (node (node (lf 102266796671122) (lf 909811792090447880) (lf 102266796671122) (lf 102266796671122)) (node (lf 65426780905495) (lf 7748524314949199642662) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 8855256894083166552088))) (node (node (node (lf 7600842271574514024582) (lf 7600878300367170224158) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8523341855) (lf 891789696731267084) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 134154512400466) (lf 6376087631) (lf 6376087631)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 7822347328837284118582) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8560262142083443769540) (lf 909817289648668692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1117024664621465800) (lf 3375485)) (node (node (lf 8560118009301034123428) (lf 76968632614920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16174948559) (lf 107762206408726) (lf 16174948559) (lf 16174948559)) (lf 2023543) (lf 7822320286348798918672)) (node (node (lf 11437260579666835849238) (lf 945847186716147720) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798001593970114710) (lf 1107993268392067114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087) (lf 9371909843336049639448))))) (node (node (node (node (node (lf 1204359) (lf 6420178592157042720796) (lf 1204359) (lf 1204359)) (node (lf 12819292327) (lf 107756703268872) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1062958370958917674) (lf 5973385289) (lf 5973385289)) (lf 140204578889919)) (node (node (lf 97316511015053) (lf 7896107270340352737310) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292335) (lf 1125976880844193804) (lf 12819292335) (lf 12819292335)) (lf 6375989279) (lf 3547567)) (node (node (lf 846764701413228684) (lf 9298113876334496874550) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1044953874766045380) (lf 909818389160312852) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1925227) (lf 3506557)) (node (node (lf 1342130966965354539) (lf 1062926485121237000) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 16174948553) (lf 111060741341206) (lf 16174948553) (lf 16174948553)) (lf 1684415537855774774) (lf 7896134284241535614992))) (node (node (node (lf 10134610055) (lf 7822203199355556839452) (lf 10134610055) (lf 10134610055)) (node (lf 12416639129) (lf 1107993268392067080) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 108864805060676) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 5704491029) (lf 7896026211044618059816) (lf 5704491029) (lf 5704491029)) (node (lf 1515697) (lf 1062927584632930318) (lf 1515697) (lf 1515697)) (lf 1056849) (lf 3375445)) (node (node (lf 8191210140627843072142) (lf 9298239990318203011150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551710789) (lf 909834881834975252) (lf 59928551710789) (lf 59928551710789)) (lf 13429788193594314407980) (lf 963877534318641198)) (node (node (lf 1433647) (lf 82464848642056) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 7453367395972985421850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528440393833) (lf 9297861658262689251352))) (node (node (node (lf 10403045515) (lf 7896134290838605381660) (lf 10403045515) (lf 10403045515)) (node (lf 138001528610971) (lf 1126015363751493640) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 134153572876356) (lf 120410684874907) (lf 120410684874907)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 8855401018067335692328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1468220762757857351) (lf 108861181181966) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1990887) (lf 3539297)) (node (node (lf 1368103) (lf 2818842644) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1126010965704917012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057856721) (lf 9297843639466133225488)) (node (node (lf 16174686383) (lf 882787994900283400) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716114) (lf 91270471270436) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204713140411) (lf 7895981166252251250712))) (node (node (node (lf 25840603766799) (lf 7822176178857304195102) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 1044912086343385100) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 9224480031222948347974) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 120407060603027) (lf 9371873826633658515502) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 882790193923571732) (lf 57729259987013) (lf 57729259987013)) (lf 1621361844068098088) (lf 3506545)) (node (node (lf 57727112241189) (lf 17248698450) (lf 57727112241189) (lf 57727112241189)) (node (lf 999913480378695822) (lf 7748380190965030502422) (lf 999913480378695822) (lf 999913480378695822)) (lf 1675407239156768852) (lf 7895963147455695224848)) (node (node (lf 1482805) (lf 1107970178647539720) (lf 1482805) (lf 1482805)) (node (lf 135804653068499) (lf 9002920926362240368678) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792886373586534460) (lf 8855337958876459368472)))) (node (node (node (node (lf 1597587) (lf 7895918118056491204636) (lf 1597587) (lf 1597587)) (node (lf 16577388711) (lf 127550328487944) (lf 16577388711) (lf 16577388711)) (node (lf 14564384969) (lf 945866977925742634) (lf 14564384969) (lf 14564384969)) (lf 1153061709118423230)) (node (node (lf 936845490254913676) (lf 9371873817837565493278) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 17114325167) (lf 108861046964236) (lf 17114325167) (lf 17114325167)) (lf 17114587355) (lf 3342663)) (node (node (lf 1302559) (lf 7896134315027861192776) (lf 1302559) (lf 1302559)) (node (lf 1486246157188956235) (lf 1098969576328445972) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 8255266891) (lf 3408255)) (node (node (lf 59926403964965) (lf 1125976880843948040) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 127553416003606) (lf 50033618231379) (lf 50033618231379)) (lf 140204444672183) (lf 9298113855443775946768))) (node (node (node (lf 13355901063) (lf 9371729701549977747484) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 13288128520) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 111063828348996) (lf 67626072629275) (lf 67626072629275)) (lf 3383707)) (node (node (lf 47830836387863) (lf 7896107275837910876200) (lf 47830836387863) (lf 47830836387863)) (node (lf 1663171) (lf 1125977980355641358) (lf 1663171) (lf 1663171)) (lf 1827033) (lf 3490133)) (node (node (lf 270353) (lf 9298239993616737894484) (lf 270353) (lf 270353)) (node (lf 121509793849541) (lf 13153894420) (lf 121509793849541) (lf 121509793849541)) (lf 132507057627309) (lf 963886881576763476)) (node (node (lf 104465417232550) (lf 2818736136) (lf 104465417232550) (lf 104465417232550)) (node (lf 64327135158341) (lf 9002893898167406329882) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554777) (lf 7379409281792660979736))) (node (node (node (lf 1155085) (lf 8043735265026314502172) (lf 1155085) (lf 1155085)) (node (lf 4094124061) (lf 16375513096) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 9224480030123436720196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077)) (node (node (lf 84628054252200188107210772) (lf 9372026945722454507560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 135249460641806) (lf 118211393167559) (lf 118211393167559)) (lf 133056612319426) (lf 3260771)) (node (node (lf 161631833538599) (lf 10805755926) (lf 161631833538599) (lf 161631833538599)) (node (lf 52232104534087) (lf 1108000964973576212) (lf 52232104534087) (lf 52232104534087)) (lf 1153054011328954544) (lf 7379400270195359711248)) (node (node (lf 11879653521) (lf 10066509832) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 108862657576996) (lf 1761367) (lf 1761367)) (lf 140204578660539) (lf 8855220865286147522584))) (node (node (node (lf 113809185431687) (lf 9297933719155262193694) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228341807) (lf 1125976880844013580) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 129755928952906) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 120407194820747) (lf 9371900848231422787630) (lf 120407194820747) (lf 120407194820747)) (node (lf 99135754527527676485877768) (lf 1098962979258581012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835915977) (lf 3211639)) (node (node (lf 89464347826477860678565896) (lf 16375881844) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465169) (lf 891795194289405974) (lf 5436465169) (lf 5436465169)) (lf 139104664576213) (lf 7822203192758487072784)) (node (node (lf 16443220149) (lf 909817289648668680) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164759) (lf 129753513033766) (lf 135804116164759) (lf 135804116164759)) (lf 139105067180253) (lf 9298086838244058185752)))) (node (node (node (node (lf 303113) (lf 7379454319987958022172) (lf 303113) (lf 303113)) (node (lf 9076653869361651826838) (lf 135247849406472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1098989367538040874) (lf 16711885013) (lf 16711885013)) (lf 1056889)) (node (node (lf 1269907) (lf 9371909846634584522782) (lf 1269907) (lf 1269907)) (node (lf 1056825) (lf 127552744914956) (lf 1056825) (lf 1056825)) (lf 14967038111) (lf 3244363)) (node (node (lf 87421577519247) (lf 9298113886230101524552) (lf 87421577519247) (lf 87421577519247)) (node (lf 129207314800843) (lf 111055640805396) (lf 129207314800843) (lf 129207314800843)) (lf 15906726091) (lf 878285499884830736)) (node (node (lf 130304007577765) (lf 78068144259080) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505596499) (lf 7231862351899992031258) (lf 185823505596499) (lf 185823505596499)) (lf 140204310192311) (lf 9372080975723843518480))) (node (node (node (lf 2751668233) (lf 9297978754052024352796) (lf 2751668233) (lf 2751668233)) (node (lf 1531963) (lf 1062960569982205960) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 8707809066472044118084) (lf 121510733439131) (lf 121510733439131)) (lf 3457297)) (node (node (lf 1252047979033116695) (lf 7896134297435675148328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1459212463857270853) (lf 84671925010446) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1810641) (lf 3473755)) (node (node (lf 1319057) (lf 9298239994716249522262) (lf 1319057) (lf 1319057)) (node (lf 130305886871693) (lf 909835981346619412) (lf 130305886871693) (lf 130305886871693)) (lf 1080994218401956012) (lf 5829855753602429288464)) (node (node (lf 1450033) (lf 127550328307720) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 7748524308352129875994) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812229816) (lf 8855148807692109463576))) (node (node (node (lf 112711552868493) (lf 9298122869240100470812) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107741) (lf 675616911396077580) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 9224281872839343685702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 118757994471574) (lf 9298122878036193493036) (lf 118757994471574) (lf 118757994471574)) (node (lf 127007083520135) (lf 882787994900283412) (lf 127007083520135) (lf 127007083520135)) (lf 16577781959) (lf 3211625)) (node (node (lf 127005875314855) (lf 13153894433) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858267791) (lf 16509747220) (lf 114912858267791) (lf 114912858267791)) (lf 2007283) (lf 9297861653864642740240)) (node (node (lf 12282405011) (lf 84665214124040) (lf 12282405011) (lf 12282405011)) (node (lf 65426781003847) (lf 7305793449980110340134) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034554964132026) (lf 7600878297068635340824))) (node (node (node (lf 7600842263877932630150) (lf 9297942726354516951070) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341879) (lf 7305658327697637818380) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 137452510462026) (lf 14832738461) (lf 14832738461)) (lf 3522871)) (node (node (lf 8043618172539944263826) (lf 9372026949020989390894) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 128107668906183) (lf 90162772344852) (lf 128107668906183) (lf 128107668906183)) (lf 136905372803241) (lf 3219847)) (node (node (lf 128104984289445) (lf 693631310173929480) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 1107967979624415254) (lf 7583965201) (lf 7583965201)) (lf 1135043461982863540) (lf 7822239221555506102288)) (node (node (lf 1098981675520925860) (lf 882796790993436680) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 1062957271447273514) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513900345000124) (lf 8855401009271242670104)))) (node (node (node (node (lf 565261) (lf 9297915703657241051164) (lf 565261) (lf 565261)) (node (lf 8120639529) (lf 1044942872669356040) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 15838576682) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 46731190542357) (lf 7379481348182792060968) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 747675606019375118) (lf 1564857) (lf 1564857)) (lf 778333) (lf 3195219)) (node (node (lf 7010483411371519295630) (lf 7896161339924160348238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8634058123378647646346) (lf 344084) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 68727060930637) (lf 981891931351760920)) (node (node (lf 130303739076749) (lf 9529573384) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056162730178) (lf 882790193923702810) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9150697582724241866934) (lf 7600761203478323494936))) (node (node (node (lf 40134926082057) (lf 7896107269240841109532) (lf 40134926082057) (lf 40134926082057)) (node (lf 16845873339) (lf 1062964968028782600) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066907) (lf 9224317900536851087428) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 118209782210711) (lf 7896161319033439420456) (lf 118209782210711) (lf 118209782210711)) (node (lf 116561655931074) (lf 9529802766) (lf 116561655931074) (lf 116561655931074)) (lf 1712289) (lf 3440993)) (node (node (lf 98967590600869) (lf 1318920) (lf 98967590600869) (lf 98967590600869)) (node (lf 130306960629957) (lf 1126008766681628692) (lf 130306960629957) (lf 130306960629957)) (lf 62129722695729) (lf 7600743184681767469072)) (node (node (lf 7583703081) (lf 135247849226248) (lf 7583703081) (lf 7583703081)) (node (lf 134704470319301) (lf 127553684439066) (lf 134704470319301) (lf 134704470319301)) (lf 68727731871803) (lf 7895963151853741735960))) (node (node (node (lf 918828891648401546) (lf 9372080982320913285148) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16980091067) (lf 882782497342128140) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 134153707094086) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 50029859676187) (lf 8855337970971087274030) (lf 50029859676187) (lf 50029859676187)) (node (lf 8486430125394151096454) (lf 1125982378402168852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1908841) (lf 3285391)) (node (node (lf 1035927981128999046) (lf 13288874054) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 122609439662223) (lf 84672461881366) (lf 122609439662223) (lf 122609439662223)) (lf 16846315731) (lf 7822131135164449013776)) (node (node (lf 133053390700724) (lf 945840589646282760) (lf 133053390700724) (lf 133053390700724)) (node (lf 103367511432038939215052822) (lf 108862791794726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727732084845) (lf 9297978751853001097240))) (node (node (node (lf 44531361898505) (lf 7822239229252087496734) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325111) (lf 1062926485121482764) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 137453047332946) (lf 6376054863) (lf 6376054863)) (lf 3408193)) (node (node (lf 15944730714125) (lf 9298086854736732602422) (lf 15944730714125) (lf 15944730714125)) (node (lf 972891882211819716) (lf 1044925280483049492) (lf 972891882211819716) (lf 972891882211819716)) (lf 1117024664621465768) (lf 3391869)) (node (node (lf 1044936280432255142) (lf 882782497342062600) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027448465) (lf 9076680872263355498518) (lf 14027448465) (lf 14027448465)) (lf 66528440148023) (lf 7896107262643771342864)) (node (node (lf 93696104730989123407757334) (lf 1044926379994693640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1126007667169984554) (lf 1777753) (lf 1777753)) (lf 115457138711704186634616894) (lf 9298140881439586730008))))) (node (node (node (node (node (lf 1597575) (lf 6715326497336932417564) (lf 1597575) (lf 1597575)) (node (lf 12819292311) (lf 108856349114376) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 1098987168514752554) (lf 5973385241) (lf 5973385241)) (lf 140204578693311)) (node (node (lf 114908697059469) (lf 8855337962174994251806) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292319) (lf 7748515293456293724172) (lf 12819292319) (lf 12819292319)) (lf 8523603999) (lf 3293509)) (node (node (lf 990895282853224602) (lf 9371900852629469298742) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663051) (lf 945847186716147732) (lf 1663051) (lf 1663051)) (lf 8255283307) (lf 3539325)) (node (node (lf 1342130966965370923) (lf 9395339272) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14027399313) (lf 9002920917566147346454) (lf 14027399313) (lf 14027399313)) (lf 140204444672243) (lf 9298086833846011674640))) (node (node (node (lf 11208351879) (lf 7895990175650529263644) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 1126007667169984520) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 7748542345840383574084) (lf 67626072694859) (lf 67626072694859)) (lf 3482023)) (node (node (lf 5704687637) (lf 8855256902879259574312) (lf 5704687637) (lf 5704687637)) (node (lf 9445588753034933305504) (lf 9529622542) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 663585) (lf 3391829)) (node (node (lf 270367) (lf 9372081009808703979598) (lf 270367) (lf 270367)) (node (lf 59928551710733) (lf 945863679390810132) (lf 59928551710733) (lf 59928551710733)) (lf 13429734148749316948012) (lf 963877534855512118)) (node (node (lf 26941189349415) (lf 84664140333064) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 7748515301152875118618) (lf 1744981) (lf 1744981)) (lf 66528440295513) (lf 9371648634557661675544))) (node (node (node (lf 13624270987) (lf 8855364982673246896156) (lf 13624270987) (lf 13624270987)) (node (lf 16845856923) (lf 15570108424) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855771) (lf 135253084520516) (lf 138003407855771) (lf 138003407855771)) (lf 3522841)) (node (node (lf 7896026205551489900678) (lf 9298122875837170237480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 179225630408775) (lf 115458251046926) (lf 179225630408775) (lf 179225630408775)) (lf 1892547) (lf 3162467)) (node (node (lf 30239724216359) (lf 270356) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132620) (lf 1044950569250865172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057856689) (lf 5829873768000938803216)) (node (node (lf 11879686313) (lf 909809593067159560) (lf 11879686313) (lf 11879686313)) (node (lf 1098997070630109380) (lf 8560172045895129923620) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139105067163835) (lf 7600842268271616311320))) (node (node (node (lf 43432789811215) (lf 7895963155152276619294) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 9395404812) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 115462277578826) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 120407060603019) (lf 7896161322331974303790) (lf 120407060603019) (lf 120407060603019)) (node (lf 40136939708425) (lf 909811792090447892) (lf 40136939708425) (lf 40136939708425)) (lf 1621357445551554600) (lf 3539313)) (node (node (lf 57727112241161) (lf 15570575464) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 91269531746326) (lf 1712209) (lf 1712209)) (lf 1675407239156768820) (lf 8855193839290336739344)) (node (node (lf 12416622757) (lf 1125984577425457160) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631447) (lf 115459861659686) (lf 122609976631447) (lf 122609976631447)) (lf 139105067245805) (lf 9298059816646293913624)))) (node (node (node (node (lf 106662426919046) (lf 8855148809891132719132) (lf 106662426919046) (lf 106662426919046)) (node (lf 16577388695) (lf 129749620178952) (lf 16577388695) (lf 16577388695)) (node (lf 16711885015) (lf 1044946171204288554) (lf 16711885015) (lf 16711885015)) (lf 1153061708849987774)) (node (node (lf 10403111059) (lf 7896161313535881281566) (lf 10403111059) (lf 10403111059)) (node (lf 17114325151) (lf 9002902897670079692812) (lf 17114325151) (lf 17114325151)) (lf 14967070879) (lf 3490121)) (node (node (lf 17044242358287) (lf 8855365006862502707272) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486246157188972619) (lf 1125991174495322132) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8255266859) (lf 3441023)) (node (node (lf 59927477723179) (lf 78066667864072) (lf 59927477723179) (lf 59927477723179)) (node (lf 1522266157846528083) (lf 134150485868566) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775440087) (lf 9371900831738748370960))) (node (node (node (lf 13356032135) (lf 7822239228152575868956) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 1107994367903711240) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 9002920942854914785348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 47832447000599) (lf 8855337967672552390696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1728707) (lf 6051207674188580175886) (lf 1728707) (lf 1728707)) (lf 1827025) (lf 3539285)) (node (node (lf 1319071) (lf 9372026969911710318676) (lf 1319071) (lf 1319071)) (node (lf 130305886871749) (lf 1098986069003108372) (lf 130305886871749) (lf 130305886871749)) (lf 139104127393965) (lf 1135024766928781398)) (node (node (lf 96768768655502) (lf 107756703088648) (lf 96768768655502) (lf 96768768655502)) (node (lf 46734814781461) (lf 9076680874462378754074) (lf 46734814781461) (lf 46734814781461)) (lf 136905775456473) (lf 7600770210677578252312))) (node (node (node (lf 24740957921293) (lf 8855392004271011168284) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107771) (lf 16509747208) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 7748542346939895201862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522845)) (node (node (lf 84628054252200188107210760) (lf 9372080988917983051816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 738672804676943892) (lf 127007486189767) (lf 127007486189767)) (lf 16577798375) (lf 3309923)) (node (node (lf 100617059377319) (lf 17248206870) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 15570108436) (lf 43435743043599) (lf 43435743043599)) (lf 16577896691) (lf 7600761199080276983824)) (node (node (lf 16174686377) (lf 1125982378402168840) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254355) (lf 111061680865316) (lf 65426915254355) (lf 65426915254355)) (lf 9372081034555501134042) (lf 9297942723055982067736))) (node (node (node (lf 96217938911371) (lf 7379481342685233922078) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341883) (lf 6051225687487578062860) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 9224434997425697816650) (lf 16980353237) (lf 16980353237)) (lf 3326251)) (node (node (lf 120409073901723) (lf 9298122879135705120814) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912455614661) (lf 1107970178647539732) (lf 114912455614661) (lf 114912455614661)) (lf 136904835915945) (lf 3252619)) (node (node (lf 97318121824421) (lf 17248977012) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448841) (lf 909809593067323414) (lf 5436448841) (lf 5436448841)) (lf 136905641074869) (lf 8855220860888101011472)) (node (node (lf 16443154597) (lf 1044925280483049480) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068487) (lf 134151559610406) (lf 135804653068487) (lf 135804653068487)) (lf 139105067180221) (lf 9371873814539030609944)))) (node (node (node (node (lf 565257) (lf 7600815248872875294748) (lf 565257) (lf 565257)) (node (lf 3825655849) (lf 137447141097480) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 1107996566926999594) (lf 14564368537) (lf 14564368537)) (lf 1056881)) (node (node (lf 14161240211) (lf 9298239963929923944478) (lf 14161240211) (lf 14161240211)) (node (lf 1056817) (lf 134149814779916) (lf 1056817) (lf 1056817)) (lf 17114587343) (lf 3260747)) (node (node (lf 105014032031887) (lf 8855401035659521736776) (lf 105014032031887) (lf 105014032031887)) (node (lf 8634058124478226456770) (lf 115454224187412) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846250187) (lf 878288798956634136)) (node (node (lf 130304007577741) (lf 909805195020582920) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 7231871359099246788634) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957968363734) (lf 5829873772398985314328))) (node (node (node (lf 22541666230281) (lf 9371765730346996776988) (lf 22541666230281) (lf 22541666230281)) (node (lf 67623924883483) (lf 13556596744) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139035) (lf 115461874925636) (lf 138003542139035) (lf 138003542139035)) (lf 3490065)) (node (node (lf 118208171548823) (lf 8855364989270316662824) (lf 118208171548823) (lf 118208171548823)) (node (lf 117111747322053) (lf 90169483231246) (lf 117111747322053) (lf 117111747322053)) (lf 1777873) (lf 3318163)) (node (node (lf 1351717) (lf 9372081014206750490710) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 945864778902454292) (lf 130306155323589) (lf 130306155323589)) (lf 1135037413930401964) (lf 6420151563962208682000)) (node (node (lf 3288719401) (lf 129749619998728) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400518164) (lf 8560181047596826542106) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445854497302006923448) (lf 9297870665461944008728))) (node (node (node (lf 112711552966797) (lf 9371909845535072895004) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107381) (lf 738667307118788620) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 115462009143366) (lf 6241869909) (lf 6241869909)) (lf 3522847)) (node (node (lf 972878685320454294) (lf 7379517380278345973806) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 127008023044231) (lf 909809593067159572) (lf 127008023044231) (lf 127008023044231)) (lf 16577781927) (lf 3309929)) (node (node (lf 819750800968704134) (lf 13154656324) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 122609439695047) (lf 16778215444) (lf 122609439695047) (lf 122609439695047)) (lf 16846348531) (lf 9371648630159615164432)) (node (node (lf 16308953269) (lf 882790193923571720) (lf 16308953269) (lf 16308953269)) (node (lf 47834326425623) (lf 107763280150566) (lf 47834326425623) (lf 47834326425623)) (lf 9298289549712696230074) (lf 7822239225953552613400))) (node (node (node (lf 7600842271574581174410) (lf 9371729702649489375262) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4228243487) (lf 91268860657676) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 127557442535506) (lf 16980353181) (lf 16980353181)) (lf 3359035)) (node (node (lf 8043618172539944263818) (lf 9372080992216517935150) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128107132035269) (lf 882795691481792532) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3244411)) (node (node (lf 128105521160357) (lf 738667307118723080) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448525) (lf 7453367393773962166294) (lf 14027448525) (lf 14027448525)) (lf 1117027414004367540) (lf 9297978747454954586128)) (node (node (lf 1499191) (lf 891803990382395400) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 13153894442) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445872513899808129212) (lf 9150548914451132366872)))) (node (node (node (node (lf 303125) (lf 9371702679952213475356) (lf 303125) (lf 303125)) (node (lf 8120639513) (lf 1062957271447273480) (lf 8120639513) (lf 8120639513)) (node (lf 9150562459341049888920) (lf 16375513130) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105585)) (node (node (lf 3556974613) (lf 7822203205952626606120) (lf 3556974613) (lf 3556974613)) (node (lf 1564849) (lf 78068144308238) (lf 1564849) (lf 1564849)) (lf 778329) (lf 3227987)) (node (node (lf 8191075032088930599054) (lf 8855392031758801862734) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8634058124478159274122) (lf 134148203560980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129722466349) (lf 963877533110681628)) (node (node (lf 130304812884109) (lf 1098956382188716040) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 891797393312661530) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372063017957162926262) (lf 7822122132363240767512))) (node (node (node (lf 9597722763) (lf 8855337961075482624028) (lf 9597722763) (lf 9597722763)) (node (lf 138001394393243) (lf 14093533192) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356811) (lf 127556503011396) (lf 138003676356811) (lf 138003676356811)) (lf 3293463)) (node (node (lf 6715326495144419672198) (lf 8855392010868080934952) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 116561924366530) (lf 1098956382188945422) (lf 116561924366530) (lf 116561924366530)) (lf 9445732885817342951584) (lf 3473761)) (node (node (lf 11544101029) (lf 2105352) (lf 11544101029) (lf 11544101029)) (node (lf 121509793800333) (lf 945866977925742612) (lf 121509793800333) (lf 121509793800333)) (lf 13577380161132188794928) (lf 7822104113566684741648)) (node (node (lf 7583703057) (lf 137447140917256) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 134150754304026) (lf 134704738771141) (lf 134704738771141)) (lf 13946297033705294348346) (lf 8855193843688383250456))) (node (node (node (lf 918828892453707914) (lf 6420223629252828135454) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058221) (lf 891789696731086860) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 135253218738246) (lf 8389369941) (lf 8389369941)) (lf 3309863)) (node (node (lf 50031738724379) (lf 9298059828740921819182) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 738675003700232212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642313) (lf 3375473)) (node (node (lf 1035927981531652230) (lf 13288611910) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999913480378728646) (lf 7305649325995941199894) (lf 999913480378728646) (lf 999913480378728646)) (lf 2056435) (lf 6420223621556246741008)) (node (node (lf 133053122248850) (lf 1044919782924828680) (lf 133053122248850) (lf 133053122248850)) (node (lf 119311441748167) (lf 9076689888258703278118) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658419804) (lf 9371765728147973521432))) (node (node (node (lf 82209907429036952849072140) (lf 9297978755151535980574) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325103) (lf 9395585036) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 137454792163436) (lf 8523604055) (lf 8523604055)) (lf 3440961)) (node (node (lf 85837127663781805736280084) (lf 9371873831031705026614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044949476249747652) (lf 11006148628) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 1044936280432255140) (lf 909804095508938760) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14027432137) (lf 108861718052886) (lf 14027432137) (lf 14027432137)) (lf 69826975031351) (lf 8855337954478412857360)) (node (node (lf 12416639143) (lf 11140382728) (lf 12416639143) (lf 12416639143)) (node (lf 5973401685) (lf 909835981346619434) (lf 5973401685) (lf 5973401685)) (lf 14093889002893577273406) (lf 9298239960631389061144))))) (node (node (node (node (node (lf 1204363) (lf 7600770212876601507868) (lf 1204363) (lf 1204363)) (node (lf 16577454263) (lf 111055640805384) (lf 16577454263) (lf 16577454263)) (node (lf 5973286937) (lf 1107994367903711274) (lf 5973286937) (lf 5973286937)) (lf 1153061709118619838)) (node (node (lf 114910844559501) (lf 9298059819944828796958) (lf 114910844559501) (lf 114910844559501)) (node (lf 17114325175) (lf 107761535320076) (lf 17114325175) (lf 17114325175)) (lf 14967070935) (lf 3211591)) (node (node (lf 8117414157133615939724) (lf 9298239977124063477814) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081294923) (lf 1044926379994693652) (lf 50033081294923) (lf 50033081294923)) (lf 7315742795) (lf 3359103)) (node (node (lf 1417261) (lf 1098955282677071880) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 9224281846451064619030) (lf 16174948497) (lf 16174948497)) (lf 140204444672231) (lf 7896161305839299887120))) (node (node (node (lf 13355835527) (lf 8855220867485170778140) (lf 13355835527) (lf 13355835527)) (node (lf 12416622761) (lf 909835981346619400) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 8560199085085080240196) (lf 50033349713947) (lf 50033349713947)) (lf 3514795)) (node (node (lf 1237015) (lf 9297978760649094119464) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1098956382188765198) (lf 1614019) (lf 1614019)) (lf 106390194915959185433296928) (lf 3424597)) (node (node (lf 270365) (lf 9298122900026426048596) (lf 270365) (lf 270365)) (node (lf 114912724082885) (lf 1044942872669356052) (lf 114912724082885) (lf 114912724082885)) (lf 13429788191944845393964) (lf 963880284506996808)) (node (node (lf 34637770743847) (lf 90162369560584) (lf 34637770743847) (lf 34637770743847)) (node (lf 48933972369429) (lf 8560172040397571784730) (lf 48933972369429) (lf 48933972369429)) (lf 66528440295481) (lf 6198817661073102192664))) (node (node (node (lf 13624369291) (lf 9298086840443081441308) (lf 13624369291) (lf 13624369291)) (node (lf 1126004373065261210) (lf 1099005860212703240) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 137452107808836) (lf 138003407790235) (lf 138003407790235)) (lf 3293467)) (node (node (lf 7896026205551422750854) (lf 9371909852132142661672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 179226167279687) (lf 127552879132686) (lf 179226167279687) (lf 179226167279687)) (lf 1990891) (lf 3195235)) (node (node (lf 161631296618535) (lf 1318932) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 14093533204) (lf 1695823) (lf 1695823)) (lf 1153054011597586608) (lf 6198808649475800924176)) (node (node (lf 11879686289) (lf 945838390622994440) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 107763145932836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204578791643) (lf 7822203197156533583896))) (node (node (node (lf 43433863553039) (lf 8855193846986918133790) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091037) (lf 1098955282677137420) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 9224317903835385970762) (lf 16980353243) (lf 16980353243)) (lf 3244331)) (node (node (lf 120409073885339) (lf 8855392014166615818286) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259986953) (lf 1044919782924828692) (lf 57729259986953) (lf 57729259986953)) (lf 1621361843598065704) (lf 3178869)) (node (node (lf 57727112224777) (lf 17248878696) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 9076545764274534137878) (lf 5436465225) (lf 5436465225)) (lf 1675405039931916340) (lf 9297915697060171284496)) (node (node (lf 16443187381) (lf 882795691481792520) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164807) (lf 9076743931454231822374) (lf 135804116164807) (lf 135804116164807)) (lf 139105067245789) (lf 7896134288639582126104)))) (node (node (node (node (lf 106505) (lf 9297870667660967264284) (lf 106505) (lf 106505)) (node (lf 105015642742935) (lf 344072) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 1062960569982205994) (lf 14564384921) (lf 14564384921)) (lf 1056895)) (node (node (lf 1237139) (lf 8855392005370522796062) (lf 1237139) (lf 1237139)) (node (lf 9371806279240076607646) (lf 111060070252556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14967038159) (lf 3539273)) (node (node (lf 86441664369572614550798350) (lf 9298086864632337252424) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410416455883) (lf 107756703268884) (lf 120410416455883) (lf 120410416455883)) (lf 7181262891) (lf 3506559)) (node (node (lf 59926403964941) (lf 738668406630367240) (lf 59926403964941) (lf 59926403964941)) (node (lf 185823237144659) (lf 135249997512726) (lf 185823237144659) (lf 185823237144659)) (lf 136905775440055) (lf 9298122862643030704144))) (node (node (node (lf 891803995751956615) (lf 7896026204447548293148) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16711622825) (lf 1126008766681628680) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 9076707919149887209540) (lf 121510733439179) (lf 121510733439179)) (lf 3293453)) (node (node (lf 47832447049751) (lf 9298059825442386935848) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 7231799294908138962958) (lf 1613893) (lf 1613893)) (lf 1826977) (lf 3359063)) (node (node (lf 1319069) (lf 9372062998708729348180) (lf 1319069) (lf 1319069)) (node (lf 112713566560397) (lf 1107993268392067092) (lf 112713566560397) (lf 112713566560397)) (lf 1135039063399416012) (lf 1144031966183538774)) (node (node (lf 104465417232526) (lf 111055640625160) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135158293) (lf 9224254827052323602458) (lf 64327135158293) (lf 64327135158293)) (lf 136905641238745) (lf 7822131139562495524888))) (node (node (node (lf 9887797121271134814221) (lf 9371900838335818137628) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 4094009373) (lf 16778215432) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 111063962566726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 84628054252200188107194376) (lf 9297978762848117375020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127008023060679) (lf 747680004065902612) (lf 127008023060679) (lf 127008023060679)) (lf 15638257863) (lf 3342691)) (node (node (lf 96218610196615) (lf 10335035418) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322848423588720623630) (lf 15838576660) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 16846332147) (lf 7822122127965194256400)) (node (node (lf 16174686353) (lf 738675003700232200) (lf 16174686353) (lf 16174686353)) (node (lf 48934106587159) (lf 127554355527716) (lf 48934106587159) (lf 48934106587159)) (lf 9372081034555501134010) (lf 8043591147639215128600))) (node (node (node (lf 113810124955783) (lf 7822203200455068467230) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228309039) (lf 84671790792716) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 134153975529546) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 6862900449933387776138) (lf 9371909855430677545006) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119310502125765) (lf 1125984577425457172) (lf 119310502125765) (lf 119310502125765)) (lf 128108608430249) (lf 3449251)) (node (node (lf 101716168335525) (lf 76967156219912) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 10066673686) (lf 7583965257) (lf 7583965257)) (lf 139104664330421) (lf 9297942718657935556624)) (node (node (lf 134702591025317) (lf 11006148616) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 909834881834975274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131228) (lf 7896161310237346398232)))) (node (node (node (node (lf 172045) (lf 7822176177757792567324) (lf 172045) (lf 172045)) (node (lf 3825655833) (lf 909834881834975240) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1126010965704917034) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 1728659) (lf 9372026940224896368670) (lf 1728659) (lf 1728659)) (node (lf 96718788214909369626001440) (lf 135249326424076) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14966972575) (lf 3293515)) (node (node (lf 122606218076303) (lf 9298122893429356281928) (lf 122606218076303) (lf 122606218076303)) (node (lf 8043708269824413548682) (lf 127550328487956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 137454793089226) (lf 900827138058944536)) (node (node (lf 103915460010125) (lf 945833992576417800) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211795902611) (lf 8707610884998695272474) (lf 118211795902611) (lf 118211795902611)) (lf 9372063017957968363702) (lf 6420169582758764707864))) (node (node (node (lf 40133852274697) (lf 7600959364060951412764) (lf 40133852274697) (lf 40133852274697)) (node (lf 11585104751533025091610) (lf 1107996566926999560) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066955) (lf 9002956971651933814852) (lf 122610245066955) (lf 122610245066955)) (lf 3522833)) (node (node (lf 118207768879239) (lf 9298086847040151207976) (lf 118207768879239) (lf 118207768879239)) (node (lf 954875284611965122) (lf 7748380186566983991310) (lf 954875284611965122) (lf 954875284611965122)) (lf 1777825) (lf 3375457)) (node (node (lf 1315079681447624741) (lf 9372081028500401651824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912724033677) (lf 13288128532) (lf 114912724033677) (lf 114912724033677)) (lf 1135039063399170220) (lf 6715299469142098378768)) (node (node (lf 7583703087) (lf 163848) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 108861986488346) (lf 119311307530437) (lf 119311307530437)) (lf 9445854496202495295672) (lf 9371657641756916432920))) (node (node (node (lf 774704907479523466) (lf 9298239962830412316700) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685107373) (lf 747674506507747340) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 9224317901636362715206) (lf 8389369947) (lf 8389369947)) (lf 3178789)) (node (node (lf 118759605141657) (lf 7822239238048180518958) (lf 118759605141657) (lf 118759605141657)) (node (lf 8486466157489772093634) (lf 1044917583901540372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15503777959) (lf 3178861)) (node (node (lf 1035927981531660455) (lf 17248583748) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813078204559) (lf 693636808805924886) (lf 113813078204559) (lf 113813078204559)) (lf 16577880275) (lf 6198817656675055681552)) (node (node (lf 12550840467) (lf 891797393312530440) (lf 12550840467) (lf 12550840467)) (node (lf 65426781003799) (lf 9224254833649393369126) (lf 65426781003799) (lf 65426781003799)) (lf 9372076526007534436538) (lf 7896026202248525037592))) (node (node (node (lf 7600842271574581174406) (lf 7379517371482252951582) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8523341871) (lf 882782497342308364) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 129756465823826) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 7896107283534492270646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107668906181) (lf 891802890870751252) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185) (lf 3277179)) (node (node (lf 828759099802173604) (lf 747674506507681800) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027448521) (lf 8707745990788493377558) (lf 14027448521) (lf 14027448521)) (lf 1135041812513849524) (lf 7600959357463881646096)) (node (node (lf 65424633159703) (lf 909818389160312840) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1098986069003108394) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445872510601273245884) (lf 9298122867041077215256)))) (node (node (node (node (lf 565269) (lf 7895981168451274506268) (lf 565269) (lf 565269)) (node (lf 12416639157) (lf 13153894408) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 16778215466) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 5704458261) (lf 9297942731852075089960) (lf 5704458261) (lf 5704458261)) (node (lf 1548473) (lf 909805195020632078) (lf 1548473) (lf 1548473)) (lf 778273) (lf 3277139)) (node (node (lf 8191210140627843104918) (lf 9298122896727891165262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679437) (lf 135247849406484) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 963877533244899358)) (node (node (lf 846773498580074636) (lf 1107963581577674760) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8929188018558074372242) (lf 1098962979258712090) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372058511608756486326) (lf 7895909108658213191704))) (node (node (node (lf 10403029131) (lf 9298059818845317169180) (lf 10403029131) (lf 10403029131)) (node (lf 12819325083) (lf 1098993765584617480) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356763) (lf 129755526299716) (lf 138003676356763) (lf 138003676356763)) (lf 3375385)) (node (node (lf 7895918115861830975622) (lf 9298113868637915480104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1630279) (lf 1125977980355821582) (lf 1630279) (lf 1630279)) (lf 2900074) (lf 3490145)) (node (node (lf 12080971941) (lf 9395511308) (lf 12080971941) (lf 12080971941)) (node (lf 130305886822541) (lf 13556596756) (lf 130305886822541) (lf 130305886822541)) (lf 13577380161131920359472) (lf 7895891089861657165840)) (node (node (lf 11879702701) (lf 747680004065902600) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206597) (lf 135250265948186) (lf 134705007206597) (lf 134705007206597)) (lf 13946306040904549089338) (lf 9297915701458217795608))) (node (node (node (lf 918828892453732493) (lf 6715371534432717832222) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058205) (lf 909804095509004300) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 137452242026566) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 1270064576834273307) (lf 7822347324439237607470) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8486466157489704943750) (lf 747682203089190932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129453998121) (lf 3408241)) (node (node (lf 1384489) (lf 17248600134) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 7231871356900223533078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1990867) (lf 7379454313390888255504)) (node (node (lf 133053390684306) (lf 10334978056) (lf 133053390684306) (lf 133053390684306)) (node (lf 135804250415303) (lf 8560199068592405823526) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672658288700) (lf 7822320290746845429784))) (node (node (node (lf 82209907429036952849072136) (lf 9371765731446508404766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 1098955282677317644) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 137455329034356) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 85837127663781805736230924) (lf 7896161326730020814902) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044953874296258756) (lf 882796790993436692) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1117020816129196200) (lf 3441021)) (node (node (lf 32438747504683) (lf 945832893064773640) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948557) (lf 9002902903167637831702) (lf 16174948557) (lf 16174948557)) (lf 1684415537923154006) (lf 9298059812248247402512)) (node (node (lf 16577405111) (lf 1098969576328445960) (lf 16577405111) (lf 16577405111)) (node (lf 5973401673) (lf 945864778902454314) (lf 5973401673) (lf 5973401673)) (lf 14093889002893308837950) (lf 9372026936926361485336))))))
set_option maxRecDepth 524288 in
private def p19968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4cc04442b9854e0ae2081c12f020504b61558318824704b4091411f825a047a2a5c61d0a95152630e85488a8f18742a342bd854e0af21cfc2ad073d0e76156839c87370ab41cd43a38a1e0c2a15bc2a7056d0b7615482dc85b30aa416c42db85520b6a1d0c2ad07410c7615683a2862b0aac18a413185560c7206bc13101ad034e09880d2862f0aac18b431b85560c6a2fbc6190bed16de30d85b68c1b185c30645b58c3616d22d9c61b0b6516c630d85b0823b04b408e4121825a0482305c6170c15182630b86088c0f185c30345f58c3217d22f9c6190be517c630c85f08bdf18642f742ff82660bfa384c4691a39041e13181068cc31bbc33046c38bb21752340c297094e1b0c34047078bf2107c21185d70bfa08cc38381830e12063433cc679052d360e14b86830d01360601382de9aff02340898d289adb142c2868505181d06c60218d6c835b06b414e81b099370f5464d4d7d8052031a6bdc3d9059135e612285ce9aef168c2c046f78db61bda363c15f0d8d323e20f83928b7f16fc37acc8f0de935d60d18c929ae71a241644c9f811a327a6b8c6cb072535be65c81489adb008c08980788d9f1b3c25f4d6b898a0ae26b4c31f190d359e215850b1955326625f8c9905893596093809b0432033a2b5c56b0995358e30a81bb09be15026b0c48b0c19357e24883ee85ff0e1c0e7808885fb0bf425a82fe9abb0df423284bc8a7f185429f4d5b8ade11b42f94109825e04226acc0c10452035a6abc559012e0e8a2f0c2530bc1355624c828d0c1a182c2aa84cd19dd354e25484ad06891ade205848f06ee12f2125c4a70d6e044207ec1270496037407e40ff824e093c02680fe8c67129c31980ca9aa3010418b465f8cbe0522347c32f0082016231bc6370d061a3a6a7c03f1a99350e04a8d429a7f1b8c31ac6c10c69192e2308d3f0c96178a6a6c0930019352e23082530bc603f4325c7030d82192a6a4c4cf0605195630c86170a9e1742314c6290ca9351e11a81828c9304a43244d45811a350e01f800c8c871bbc321467d8cfa0a5a355c6430dde18c2313c6270d5519ce31486728cdf1c243374d41836e150269fc25301fd1ade32786b68c67190c37786ba8c4b18943194d3d8dba193e384864e9a6734cc3534649819e192407f46eb8de61baa69dc6290c6d34e664c84be992b12fc1198c948af715ec1c746c58d8a12fa643c4bf190e0c22324c6490dfa1902370c6250dc1198e31486629a6f011c0064d35837a0dcc2a046fb8dfa1bea342c6b50d0934ce37786fe8c8b18a43224d31827205e2697c4a70d7a1894370853c9a5b1574122809303c134a602180f88d17324434e465f8cbe1a2c16346c987d20b7a333c02b05bd18860c086670c421b246944d2b812a010c0064d298a1e12fa693c18711b1349630b849509790b7e15482de9a270df46894d23807e016a082c12f020934862ac81e09a13129c68483b49a3f129c2fd8d050d6d347612f812f01c6041268dc12f04b209ec15248819102112a68cc06700ca1ea268bc54f099534560df81a09a270ad417d40f588220f0a079c0f5000e03ca688c2a706ee1224687835f097a0c3c20882bc9a1f118c23282bc99131eb403187c48cf719ec14b48d9897e32240c041478352051a1afc37706be12f2440c39d073e156c227486d9102019c032886c9103220403188d89a1b0a9c15d4d079a0e0a5a2cec13902f90d7e177835e8b331664261859c9a1700fc02b46c38c521b0a083c12f08e601540834d098d721a9637e86a48d7f189c35f84a68c57129c35b862b0e0e3362683c6791a0b1c243834d03861e112a31cc6f30c71340620b85b499ff09042ae820303b533f6288853499f709041018cf98aba078267bc5110a6533d60e2825d0272067a679c555099533c612e81c50549034609880d099df14442654ced88e217da675c01100262bf2674c50f0a0e2c62657ccaf0305339e26b84ca99cb080c15240d582620352671c27d048d046e096827f0235338615384ca998b00bc0064659998a196266fc6930d393376008800f14b117fe307847d0bfd336e0088b1a8ceb1c2433a42d785520b5a66cc60f0bfd335e37e86488a47184430a852299ab1bb437a4cd3854e0bc416b4cd18ab2132a357c7090d5d1a6638486988daf1bc436b4ccf83da076a30fc1a90c3e0602666c1ed02811b1e65c81468cb71b1c25f463b8cb61b6c31d4ccb812e0032344c6b50d1132563648621192919b60d481848c47188c3364cc98c46197a345c6230d15331e1f4802b018d330e1a68cc28d0f1a1c662c6f30d35330e2838ca68d271bb43494cc18aba132a65fc2ab065e0af2350c6b50d411b2e36584be997b12fc1c886cb8d961a7e36d869e99770bc427c4cb9897e196437986c6996f1b2c25f46578de2195a643cc870d2532d66458182996700f40394cb1863e32aa654c03d1951329e653830c995f19ac34bc6b50d2d32b6191830a9957329c185461f8cca187c32c81469953009c0064ca7991e1a4a348c2c9192e1a42652c1f51293025c0f0493d9292004449e4ca383ee0522650c03d011e327e011800c993b00f40064c9b897e0b2464cc6c7192f1bcc3434c958cce060a649c4bf19120612648c6ed0ccd323e3108c8d8d9212fa645c4bf1913199c643c6ed0d9132163328c838de61962640c4d50b2d) (ReplayFast.packedGroup 6 0x1b44648865b0d9a14946c984dd09be0f4225bcc8d0da206241538c91097e1a8432d86cd0b72153c0f78d87098224f43618187031a050409e81f102be05b41c783a5057a0aec1be82e10602139427384b707f6102c20c86150a72169c152823d04d2175c340828d024a04a43d846c38306149c11986c287a30a9c25f86a10cb61b3427383cd85c227bc15d40fd87a60f341eb83d101fa2df249fc6a10d2e109c1d184af87220c7c1d282bc81fb25644ae8d45193e2a2c561818f064a06040c1852506160c2403385390842005c027867f19ae03f2136c4bf0d421a5c26b84af0dde1bcc13684bb975212e600f8ae884db12fc34b84d7095e1bbc64686d11922196c37586cd1b160c2c184842308420d1c16d82e104da364c24f85a31886007c5a8426d89ae12fc34b85b90cb61bac35084af0dde362c184834705b60b7c18584210846323436881890de61b341c4857904da061c0c7818d093e184c2d285a705c2102c0f78141027a07c40af816d09ca0c0c29c84b9095a12ec1f982a50de209a449f86809b170aa419283231a9e2a1a377c3cb07ae0b7c1a3830d0612109c192832317522a1c3788b78895f135c6468c91097e1a8434b865b0dd61b3425786f31b161bbc5de85a30b02127c0fa8d8f03011bbe25784d7191a1b4464884bf0d421a5c32d86eb0d9a19541858309084610841a382db05c2364c0c3849f027a168c0b6896d12d61bba6c9c1890a4606040c185250a4e068c1358539049a05640af84e712d3168c2d285a712d21a026c5c4bf0d4212bc2dc8655097e1a8437984d71b0f09b46bdc187199909b664686d10312324432d86eb0302060c0d1815d03ea149c126826c8cab0c7c4f782bc895f135c36286bd191a324425f86970cb61b341e583d705be0d1c184832509c214740c18655095e2a543788b8c895f0f5c26b83cb05be0d1c184851d0306060416e81a302b219540b6831f057a0bbc17683bf095d1956119830d084e36245ad451d830e14740af813c895f0d1c186841f05520c140c182330caa12bc1b084bd193e252a257c347061a107c1198655095e1bba28ec31f0a3a0ae417084e489c30c7c15e82b9074a0b8427049d785d2275a6aac5a30acd2bae0088aea9a97352c25f4691869a1a441844bcf85060a925e5c687071d2d7661e801f16992ad65228011169927be1d2838e8dd308ec0ef423d847a1ba20f7c1ef02de04fa377cd2d1aa207f410181e905491ba612182a48cf3078c0a046758466060a19ec33d0579195e142812289c726040088a62826f04dc012802d0052196c64b865700262ad45e584e30ddd195e4cd89cb14560d346bd4137826e19d229dc2e1058d027e04f80b0826f04dc124cafd002227ba09bc6c50cae32343688c91097e1a8434b865b0dd61b342dc818b0a46060c0c08233034609ac124853b0cf2130426186e903ea05540af813703c6076a33cc15d03ea160c2c085a30b4a008400e838f0cf20e4a29dc1a304660f4c1eb8b7d1b16130c6c3424989ae05740ac81f502be04dc010801d049214ec2c18581071e0e4c2d185a50cf3108c21083b50bfa3414351453b87960f341e882dd05be0b841a384e709ca0c342d3853b0a7210844a286808ceb364c5e744e387a60f5c5ae449f8b0207d40ad815f09ce138c170851d1aaa0b6a136c5830b02183c13685a7046e19d433b86790e16127c2fe4d95861a337c3794d93803a2d326c8c4270de6337c1d1467d836e19f26c7c1a302b936362a785e70ba9362e104815c9b1315746c3c08f041207826c2c2091a591b9e3738bea96cb168c32d86eb0b011b9e5f484bf0d2e1a843738b651732109c1858391063e0c8c1d282bd17a9322612b81a0831314ec0c4852496cb196c37580d916ca32246a881f503da16042d18bec9acb29d400b8b089ac707d42c04d61836235fc0d182330309356e0f68d5096cb32343688c91097e1a5c1e583d307ae2f6c5b2802b0de229d40c783251786060c1d183090bb208cc20f834705be130426185d49aaf061c0a04bc3831e0c94293451b960200444fa44e18b46158c28d84e08dcf1b9c5e14d55868e0c226a8c55d048a024c0ef4d4b8d420e3a64fc043193d0b0e1618d4186120b8468cc31f057133c666f830a8de30aa43784c899a5a2e6237ec55d011e0782379c42707251bc60158d448ddf0d3416446ed8dc2129a374c583072617e420f85d68dcf0074584464b824e192a30bc6171aa91b6e0938d4a8db3346464446c1880a35922f0c6110bc11ad630a8d408d07089c67845fb8c1e17ea2fec60f0bf90206095808080fb04ac03e45418c2a1502067c129019d032e09480ca819b04a406645df8c22177a2f1c6110bc5177630885dc8a7b185429e464d8d061932346c6c10d19194e36086528c8f1ad4323463d8d6a18f2317c6b50c5d1ac637786b08d4f1bbc35346718dde19c233bc6fd0ced1b4e36d86e88da31bb436c462d8dda18b2366c6f30da51af637886e68d771bc436844bf8d9a12fa253c6bd094d1ae635d84a68cff1ae425342978cfe0a5a69ac2a71939043e092810e80ff04ac03f4111824a044268ec36f1ac5340630b8d608c3318646ad461b8c36340268ac2ad1aad344e1558d5088b3095c68a40fd88b203f2687c6151a691b2601586c899db0a9c687461d8822344a18cc61919d9022e099808a8113)) (q (ReplayFast.packedGroup 6 0x1a2435081b107a61bcc5dd83d1175106c65db8695184503f604f81a30a3212fc344863d01fa04bc37381a9060e0b1c1648347079a010c0d88079021619dc5bc82e317150f3656382e315810c1e25f863d18462b0c2d28043068e06c403c8b7d021619da097c4bf0d421a2464686931b2a2ad418383a3083e108c210812e81fb0b0c04fc519026e1b9c0d4809f097e1a2449f8bb717760f4c16382e713bd027e28c81370dce0a9c64684bf0d121a8407e83cd0d4218f45618c9f16fa2cdc1c781f7013d03f63688693192218b41e980fd18b11b0e17289dc8d2b109c656453b9b221bcc18f869b0572325c29d43cd879a0b1a33bc3d70165184e1e982c681d3068c6ca80e9099e15ec309896112c62f940d48ac50972174c10e82f106a60d6c29046139b2a068c07484cf0af6184c33a81a90c26133c2bc8c8d097e324434986a10dde1bcc33b830907460d1c20f82db05be0bcc6d48ac11752010c6b08daa8cef1bcc1918d8b175119d65ea801513f9184e26782a9043a19dc17883cb0d2a184c15d457b82e2056225ccc35002a28f2074c0e9147a09b60088b468267341c2fe40e98552068c28c810f0dce06a425c84c1098603a4099826d191a1a4c1d18427097509b6192832315822a1c5d4803d097e003435086f307ae023c5bc41338a32043c3738d951b5a15ec099418d8282077c0c386748267323425f8c910d261b4449f83a3061208dc20f834714de1b0c6598083030e04f40a08117844e05ea087cd9504da2ad2074c4c3098206940d481a70552068c0998d8b021e010c0d18579191a1a4c1d18309083e0d1c03c8117022a18342eb80e9001904ce26184c1055215e45de810f02660aec1d28c8d097e1a4c3508309071e0d1c1e582d8821f323464886930da20e8c11b841f1b4a1b0c1eb81f7031a043a5dec579063e0ae40998655933600445524133859a13041548043026600340748078897319545de8db10646323434983a3084e12e26d8cba9191a12fc34986a10dde1bca5decd950af6323425f865b0d2624fc64186cd06122eec1a382db05c2277c0b2814909ce07d40fb85a316b62ef42ae808f1b5f07b40ee457b863e0af415c83a505c212fc32d86a1127e320c3668bbb13be05940a4857b09cd36b65598da7927e12fa32ac1a90caa369c6d4c01f002a26da6d3c1a30af22b040218c8d097e324434986a10dde362c1c98309083e0d1c6b082db05be01e42058da88cab06a40d18655055215e4646865b0d26320c184834705b60b7c1778da70086327c6d5c0791b53124c1f94da7958e266c0b28149129b07d46964655863e0af41d281a9055212fc32d86c50d421b3435e86551296327c1c783d7171a13845c5494b958e13845644655863e0ae417682ef057a0c941548655077e0f2c1eb82df1b4a327c1ad894d129612f26d2ca511a8a2ac26d1c2e107960b72652c0971a692a6e6528582932326440088a9a9b4311b42fb4af59b4200540088af49b43279c00f89a69b3f156c1d0839f07ba34e26cec4910c19366e2ea85cf050e34026ccc2610bed365e04b81de9a830d34162cd41058936566b182489b270eec6864d8f82ca05226c3c3b905790cf61dc833c99870d3466182c9083e35ee1e58c869ac7004c6b14d73845e16ca6b1c01d136d263600e898c9a7310c421c84bc9a330bc415c4d0b88da175266bc3bb0579321e2ad831c93df020c02b495d869a35ca4a9c37f0a9125461bc8548893f00b426b85a3093d0c36186894f99be0e424a2c013143d25065d583af15c51c1e1d7838e8d03109c6ca40b383ee02ca33cc2ed05b5174e26782f105b517462e984c70ba119de17882db068e34641844613874a1a7c1c7429786ea0ae210ec4cf0c2504ce021893d09860bb417782cd00e601e40998117022a12f430684350bad052e0fb814a821f196c25f86390dd61a8405880b30b0616043798129043a1214087860f0ca60a5a317c1a90295184e17882dc8b4f34e429d8d0d074a352a2d2c323190d148668682b9081211ac25e44e585c20e9468644dd972612de00f8adc846f063c19286c3083e0c2a0f8c1a9030104be06c86c50d7a32343688c910cb61bac3668c970b7204bc25b85a30afe17e40f884c10986173436185d9030e19e42b241f1846e07c225bcc5b18860f4617182c6846f06342c0857f03ea09cc2fe815d0e16068c33b8237030907c60c085251b26068c26e8d6302b904be64686d10312036464884bf0d42196c37585b90a9e07bc6c384c1127a1b0c0c3818f031a050409e81f102da0e3c1e8812f054a08f413485d70baa17e42ec857f0a42184c2d285a70a721a02097c12f0266342c4a043d1928a0eb44a943078646308c1c9830705910b0e1e98c23003e2cda09bc137156a09b464686d1192212fc35086970cb61bac3668c970b7224fc25b894f176e25441e982c3069618bc1858189083e10844ae8bbd07a2168c26084c30b0215fc36182730e0e061c10a84e5028125765db83d3191a1b4464885b90a9e361c2608d7b0d8518be18f8307057a0e941c644b7826e2ad425f893f054e09b464686d119221a8434b862f01fa1954185841f0846108425b83d10982130c3618187027a054c69644e58afe139c2fc82e10b9a0ae418cc26106310f4632d8c9709ca061c09e815f07a2168c62d8a4b12b30b9c16344e5991a) (q (ReplayFast.packedGroup 6 0x4b229cc5130259149e11285b48a4b04ac25386b90c4a190c03f8291019d148e231844e8a3b098c0d04501805a0572270c289024111e611680d6868b104420482d6861302441cf42b38ab6111404a83a0846f074c09d41a7811e077a0c2c01f159d05fe20780d6826f1bec33d412f87ae0e3a059cb45002228e204fcad700222722027cd95013e02cc02784cf191a3244260855b0d261b4411b84d1030a12fc34482ad02fe04da027c04f025e32346488183031e06166ca80dd013e0ab404b800d056600f432a412f809e02cc04f82ad1b2a04bc09b8c8d097e32443448183030a063c0d182c502ff29d404b800d198600f455c412f8a320c140bf812e809f013c0c6cda90d2a287a097cda9025d03760d481a6809f02cc26d809f0a320c140bf8c8d097e18b464886930da206341a2818f064a06042928309061606dc1b4853f01ba1b8c0278635001e0e5e033807e868b0c140bf868904d6350432a8ca5056726140088a6484d72cdc0088a2a831b12fc3448c8d0d260e242dc818d04d62edc53780971a8234d4559426b812a03f4087826a831b1b443498c91031e0c94184818d061509ae5288cc31515063623c81810a4e149422b81b706d210b429f86e10d6504be4ab8bd502e204f4097813e82ff0ab42e9821d05e2123c15d82b9072e0ee41ba83451a6a0d82059c17f0af2365404f818d191a3244260855b0d26196c37585190566060c0c3814103c61384185841f012e05ac059826b190e14041208d9c89c31b1435e865b0d9a323464883230a3a147c05982c918850ace0bf8d95013e323464884c10cb61bac28c823304d7156c2bc80970166365c0f082c303ea366c2fc85c11af6160a0c6c4c1031a13042ad82ad191a12fc64886930da21a2411b8a93012e003401e8ac70cda330c5f484d718b10636119855b0a323234648809702d602cc6cb81e1058606266cd82870c4217da0bfc18d02fe323434983230616107c2d28347097e1a1404f855b03120e94126c09707410626159801f05c20b8c16d8b3682ff3234648809f055a36540bf81850306068c0c3818f031225544ab8a87012e16840068bd5007a06a456041898346063436286bd0cb61bac6468693013e156c6ca851909c2050418581e3083e09340ae809703a20622126c09707420e941dd8d5517da2a540d48d35159105fe0c686c50d7a196c3758c8d1922027c2ad8d95046605fc04b80b31b2e078462181e303ea168c2c0856707960e941cf417f831a138464686930616107c6ca82330cb61bac648809f0a3205fc0c081870282025c0c4c55b0742321c1dc83bb079636642e885f9153505fe646869306120c2c23c841f0da20624119865b0dd6027c0bf826b0a46149c29285d908ae093429c85d10bf2025c2ad83a1190e0eec1e589690afd13860c686c50d7a196c3668c8d1922027c6ca831f064a147427082bd03020eec0d18a9512da25ac04b85a11a6a2fb40d4894a831b06345ae45a182b205740b785a08c4312a4306418d831a322c6ca896512ce027c2ad8181030a061c119813d0282089c04b81e10b42069c5f4418d9b2a25944b3809f03463234648818d0306061c0c7813d02822a4c11380971a6a2b1c0d48be90c4205720c6c1a3191a32446ca896512ce027c2ad82ad0466025c0c681e1001a07945a6862117d206a4563803d002e2a4a310c1590b4305b404b816b19c915962228095190d14062ad85cd1b420e8225dcd57030502ce04b80b2869707140d0410f855a350a07ec2ad1a55027e6ca809f021e0d2c63a80fd034e2f9224fc25d037e0a9207ec17101fa18821a5c10f013e36546468c910302061c24f834b17c9127e6ca810f013e323464881810972063c54884bf0d1232343498a3d093e31546a082e7058e2b141ec8d35011e2e2224fcc8d0d26196c366851d06120d1c0c381410dd6135c16f83cb093e07b463c42c38bae173c2338d9884370044582410f813e086c6ca82c3021d04be12e895517aa0b140ad81bf025d0b0e6468c910302061c09e8171079904de4ad895f17b613440b882c5027a04fc0ad81bf04ba04be10f8bce821f14643738da90a3204dc08784bf05861a84379812f175110862d184e686971b1c09e42c98b4615920d3c6c7034d086e3638d95034f349c09e416b8aba07a4374409f82d6027c25c40e9882a035204fcd9502d603a404f81a3058a2f940d48ac518aa146425f865b0d12320c37581a717120f640fb82c70b02052417085a102be0ae4280813d06fe06c60e48548834f023c21041a5991a12fc34986891a8105ae6ca81a3013e0b1407481b107a618f40d381a50b4e05ac25f86a10de612ea0b5c4db1b2a18f42d383d3026a16e425f865b0d12320c37582c705920d2c4a681490b06160410d85fd0e1a19840b582e50d2b004459545a787a6169a31ec2c5079b2c24183c01113f906c60d18bdb03520f3464683070d2606c21e6c2a7079a2b0c2bdc0431a990f366d38bb6858b13442bd40b383da063204fc0e9013e12e4074809f034631d462a8c8d097e1a4c344863d1a822b141e68be5058a0d1c2108007011e01e45c4810b07b202ca210cd3507a32a4400b8b46879b323434980e918aa12fc3448d41158a32441e6808f1a6a2a440c78183046636221e6cb8907b20b1c1738a3c81fb061c09e409f813e323425f80fd0d26) (ReplayFast.packedGroup 6 0x4c270cc505097d385e00989d493db0b8c4f6417d82b20574110817c9c2b007400989ae9c27004c0108e1298ef141463b4e13803a26b2708c20b0b35383e1d78d4a9c1b0f541634e0b88120f02239c4a909620fc202bc05700b611cc0824341868212f2704c4890a45381e54f80111329381617083cb0c41380e1f482dc9c0308ac2db4dcb8bb614146e54dff8416055a6fec283129137ee1068d2c8e131c2402e4df984f60a92280c27b04fa14026fbc27d02b90f2625484ab079137d625984b5079137ce11180d49be30e7c18e8463079137be0d181569bdb119c2f74deb895a113a0cec19d032a0a926f4c0971bd10c2e213830a9bd3082c0ee44538412114a6f3c09703b93796231846b0635323e0fa8452878f0d1c6478130878b0f1c25883c49bbf10942858cbc889b12ac2264ddd8a1e037228fc5090a3d190620286408ddb18543764d2f825634ba459c125116536f60208dbc99170a9c6454ac185da2b0263acc7502592f0e2838bc28c97094c325453f86ea34fa03ec1bd00f906de0db853e8d5708843554d91865a364236dc6110db514f61b9853c9b57144c6d545c18abe17026cec2f71b391b9e04886e69b13154c6c4431780820c5a661c041198536662ab8d98872b121c1ca4ccf8aa6333a2f0c4610bc136c60148dde9a83023c6ee46a585021a92131c2631b6115b6209856c96fb135c5be4609851a182264fc28d1a81188626b862095230a9c64f4231812e2a42062c231018932961408ca49293157c4a44d978abe365a5e5c61307a62f2a6f1c41f07960c7225dc55303da333c11984ba9bc307a40ed45f584ca11b42fa4ce78552339a69fc3770571114e04781dc80fb0dcc03e8d3f0a79114622984a908a1377e26a821102b937762ac820d03b9376e2a985749bb3119c2f94dd7833604f26eac145019a07ec337863e9ba7130419382b906ee04b2352c5cb0916182a320c09b019e0ed4352864089e713cc2a54dd18b0e132a6e7c55519dd178e23085e288af115c2ee46ed86e61bb46874dcd86c60c526e5c6c51b931af42b44dc780820c6a6e2c4d50995370e2ab83e7063914f60de853c9a5f06f41b98d2e9b83144c020833306352b0e561830a9b7f162c3064d158ab2025c0f085931a2936f6197863d06360b2c4aa82b89b77087c1094db987a61c1a6c6c4651b192b362348104821b0434566496988d225a211cc0930472077a6dbc48707e136d61148db3882a035a6d8c055184515b6115856d0b6d022e0e3808a9b5b0ef41df84bc9b570cb418d4da785ba0ddc16f4da58aaa14442eb4da38a22153c2f285d48c1312643044da183da154c2bb4d9f898e0c7218bc32f062d352625584ad05be352416c4ab984f6050455c813e9b3b0edc6864d998482081c4a44d918a72122418d4d8b899a33826c4c1ff03ce076a6bfc4cf05e213f26bdc1ed027d32be2d4857287470e8c2878cae9ac3088c0ad4d5d844e087c0ad40778336050203ac075000201da6abc043022635fc0468d4d81de11a4084410d9532043456e46ab843e04fa1fcc6ab00fd0fd61fc84ab07e9102e20583ee9a87018c13a81109a8312640914d39812e157c6a081e10237046c13f812107ca34e26a0c55f012e0a1405d81211a73123418e4d2b88520e42693c32f1ad5347e208840905b9346e25484b306c1345e0cc8193054906460c88197054931e614384910b26183230cc2610c310b2e022835702590aee15482cb18f20ae423582ba9a2300a4107815c9a0f0f541c74ce5838e04f266fc37b09120d8a66ac4d102b5330e199819b00b532ce0ad8283043e127a656c171045604fa652c48b0b96182264fc41708260aea645c487097a102c20482ba98f31adc24782bb081212f263ac2bd06360ae4208848908c60ddc25e4ac5890e2b1262ac3810115138624984e0861b10941864c2388e604225f6c46f02112fa60a0822702792f3e20483f694df00b45374bbd8706152a5ddc13d04ba04fa5d4c17102792df601682de960b0dd41b046d5892a182a280c4d70a01139e2d186d509cd11e620c847895af09941524acf8882321a562c40b12ad2b0e66f839284b30964073810495830cac17784bc9573088455a40bb850a02ec2498122956b071412b82a4953705c426884fe9523157c1cf46d58d121b52537c4d705b5272626085350a620dfc2a5496d8aba077a4b5c27f091a03b408f496984c604121f9c40d0b690e56204839507e5259e04883eb0aae0e7a29cc32d0a71259620d823101ad258e2a981eb03b5031620d80d48183030400180c492c30cfc15c493d80ba01640e38088893f24f424f4521927a14824afc93d1b3d256e49e8d38847b24f411e4957927a357235bc93d0d6d255649e8d108d0724f4341494d927a346a1afc93d06bd12f649e84bc854b24f4152494b875e32f2459c48504f2347a402c80b01521e7a3ccc80501561e62027c507009d1bd61eb8d4a8a3f335464881830a3e16f232fc3d903ee197a377c865116601943b146e98bb61bd42de46e787d20c72368c10500bd1b1e21383908d7300b40ad46958216068c03c4685808e110c18d467b8082003231ec041065e04b2316c3d31a95188601682dc8bf31af436245c1812e0c7207ec02701f9169637d867e8b43368c2734583884a0e4a2c0c65b0d9a139a2bfc5111a2d159e28980410666)))) (q (q (ReplayFast.packedGroup 6 0x3b221f5c96707d6022c07685c088eb00ac7014267891a124c2e0410588ea099c0824ed186ea3b3e17a82b89c130e7c704831c9d3f15441dd8ac49c930ae419b85209adb10241f74c6d98da35b47248507182d2b16562839e95730954152493b92762ae273bc93b1ced2b1649d8ac49c6724ec7194ad792762b5a749c93b1d2539d649d8e749cdb24ec7364df9927637e26ffc93b1bfd397e49d8e9e9c4b24ec72f434192760d02162c93b058904b649d812c9b7b24ec712419d927606726d6c93b1b59356649d8dbc832324ec0c84d179276345a15dc93b05752ad649d8ab4991724ec6454ac192762b0263ac93b18e9127e49d849e8a4324ec290495f9276257a4adc93b12b508f649d823c92af24ec4ab46b792761ada692c93b1ab1255649d89549a4324ec692468392761a0a1afc93b06bd12f649d84bc854b24ec152469585da0c9c15c4677865a0af2106c50b084a2b0a0a5c6770d2a052a045c20d1a41014e029808a9d9b064c0e6813c9b2301146c84e4b80ee375c0cd86191c953b2e05f8ec98446035a669c4cf19a53b1e16682b89d8b0f9c2b24c6b900a20ba36ac6d518d53b0e19685130a5d3b061d286869d7f109c1c64ebd82be187a75dc5130a693ae61238d969d6f227c45b806910d1251e4a3866c9d6b0cb415c4eb38602343247bc2f11a19220e44188f7015621da441c0ad0152220a758c17109a2055a0f8c1f1128f3214317493b928e004449d4eaf80761cf2756c55903b93aae0e2817a9d530a041234daf8aa636ba753c2f102f53a9623583c29d4705bc0f2813e95af04fc0a0816d15ad3a8654885b49d3f3a740ae82890549376e0f68dda80e7157c04b827f00e533960b98ce49c03380406a4dff827e2ad40a045f189aa37fa236c5f10bee10c4236824c9d3b056c0e0815c9d3700b417e4e998c1a340424885c09cfb08a46f34e01881e10541cf4c818ab2320473e840d1c01114e01484529d2f04e42bb4e9589e22ef2749c40908da12f208ec2850186047273dce7b1d23047c09080230185396e11d896c97632ee45d88e5b18992ee65dc8c5708562eca5dcc427084a2ee269bc2ab1a6d0bae16082ea9d1f130429740e5838e067a071c0e501c6003255cc55303da2ae228ec1c50a393a3623783c29d17097c5f6465f82ca0b9c32f4df9843e37e2744c5e50a22368c2e7848b08c6112a743c2110052056a229c4530412130c0ad4baf899e132a5d1cba3175e109c2148c30975f30ec2158c2497472ebc5d2842517453a1601480bc9d07080c0aa424d8abe0932740c1ed0275259e4b383eb041a350473fcdb5018139f62ac820b09aa167a6ddc9491b76365a226c463089a0f0a73dc093011e047a683c09301de01ce14281e080e301c468380729bcf157c6f347118ab2157430346738ce61c4273cc46f020939de001855303da077455ccab903bd39d62a88003158a0e7a739c54f0aee15c420b822b0b6939c602c837b00d624f2737c5330a5e099613285f388da17ca736c4630812121c25e4e6b99ea13f2562cac51a1939a61c1852e958b0af456283a087630cbc15c41a983522f921d5c3ab0761388e00d8015003e25ba6e4c5db1b9101be03780f88c83117c32046ed82561bb2697c6151a5d22ce30788b298d7388c6354cb3855632ca71bc4d11c6d192e308864a9a8f14346a34c6d8a1231b263ec50918f9388e2838e229bd3155c6f441b786d206da6c8c5131b21386e0238e1a99530aa46544a338a1228ca733c1c504ca0682732c4ab0895398e2f285cc9cc30e0c0d84d8186ae3602657c54d195d33f62f28cfc8e13001c38443c18a2a153c1e04e1b8a2a386a679c4cd19e533560b88cd49cbf04fc0a0816f032139761708e0c89ff13fc0e68548871f0f4c1c742c589a20b122d4c54d0b5215c26e2c54d1b89314e72e8c530a1e302272ec50d0a162ff272dc42918a51c266e0833303361c2403b4e598396022272bc4c30bca368c2e789c91cab0a746804e5383da01da1e0c5e507813946146860c878315dc2b98de5078138be2f28e2f1b45393e2f285769c9b03240584e4b89ea14da633c50d0a1e319a63ec50d18f93926635850b18f931b6286850f18d9253e213894f0615391e2868b548783104c1e04b8f811e2e3a722c4910c1538f60478e3c8b37166c2ca4e27811e389a576c09315d938fe237893c99b3153471f462999b2044431487109c87023c5684e4181262ba271fc5a90ae938f60498b5696b3023c5ac4e3b811e2b5271cc09315c138de001817102b6074c09f4e358b5233060a085f58aea17d42b94cb38a2a3302162c2c502e204fc659813c9c67357424f4e31802a26c2717c5cd1c5b0a043064e2b8aee15c4714c22b07e517662ec8da09c4f024c5ad4b5981262d621a0c33906810ec61d88b148dab141c36a4e2586b60d4c25e4af38a1e2bca711c50f183533c62148cbc973b024c5ce4b7d8cba052236ac50918210c3e2848b1a825b04c4187812c8b37166c14386d4861f0c3c5378ac516f91b1e1ef82dc8647141c1914391875e0e42191c3230d8d089611285b69443004451046c7884e33c41d586c69c43007c5304d07892e047a343ce0d0d0e341a70fc01b002e2c3a374c5050dd10eb61d68e1e8c8b191438246e5875e341a331c1690cc61b9270fc3ab1639385e70b8b929c3b05ec09d4e1b888e) (ReplayFast.packedGroup 6 0x153c2b88d910456146472b8465010237cc4ad84bd0916123424385cf04b215fc27485b50af237142a584f30b1e06cc0e181cf00ea16e40eb8d2501aa04dc5a3824f013621544128843105e202c13b88050c51093e3e487d70f7606a60a281a8810336442a785e50ae214442988e570996153c2f285710b56103420b841b0b5e0fec67e84650a2214c41bf85190ac216e465285cf04b2152c0d981cd0386073c09b8e4b0102245c46987f7118a1e3c429821900760134127809b0c91020630885dd0dfe1c0438286a70c4a0ecc040879f103e2064412812904a208646c1827710a9020604d87e10f861cfc3dd804d06e2020209bc9270fbe24a446888bb11ca1fbc424861104a2086413b81370bc1395e11585110a9e35746d1828104aa0a942a284cb0b0e16d42558e2e89e308ac48b842309e104ce10a81329c97117c22e8852994b14446528e569c8b134c1f382d69bef25a468ac43b0979113e24383f70962113a688c02b1b4d079e0f381eb054915be22282b31aa20914696856f0ba20a1c68a8e989833123473d4bc98a2a110418a4bc5865a3ad420882bc9783000c68882dc81bf351c11a80de830b0a9c0c28b5e960f104c73a4af1870a0ae2560c029058927b66eb833f12c2066c27a82bd0a66144472549e9899e0bc427c841311ed1f7656082bc8f6f0bc47224167800e3a7a0b0c16102ce2c1a2ffc7dd015e1eda0fdc57d04e6085c05685ff0ce607ea2ffc57d0bfd279e05580ad10f520b641688490afa213a3efc12b024e1d3a3c6c005098a09ec6fb4713854e0aa4172871302c6286a389c03900761c4a3b9c60115e216d2315c58b0b86078222dc60f0c550ba613a862885cb116c4f482e905ca2f221cbc1b5006a0e5a22dc9e7178a05945e0436d936627b44d342b186da116c15841338c1e04ca3adc75b1d5e1de23adc039006a1f7a1d6c78d0eb61cf43b98277015218a21d5c3ab075a3062065c09b019517fe13985fe84f309e42fd4e9d81260a5229cc0910052157c104853903b90fc625684b507e1398e35b82b89c9f145418a4dad86a6009c17682d8864f0c9c25e4d918a9e393a352c9490d4a16626aec54f0a22398a29ccd5512910d466c880451b5a0d4429c4d559d3a05746ae8bf699e7025c1f4802b1c0608c24b4c31d074217e61f08575877212f22aac5f91aa9016602c896900b511f626185748847155467984cb09a60c021c9c42308fa0e4a768c1f71add391616e82db1da234424a1c37f0a41008e0118d34927324e40088942946739145198a069c8b143c2838a0c840313540b7820102ad388e0c882a502da04f2082c05f0a6a348c08242ff85fe0224708c3810a6527be01e89ee999b025c14a4bbb854a064450cc17302791c4671186078c0e26b40078a5a8c0f005c008897a88b3084c0b682a4846f0a74101817a82a328640088b24829b11640a681510279053622c828b0e223a8c0a6860b1c8a181c2558e11175233342db414d829a0a2c76a8459046d05361458ea30e2211640a681e9054a08de0e0813c829b076c0ef814d046d11661458ea3037e0a9468b819108b2127c38881db029a2eea76ac23b054a3a8c0d54e8583ca127a6b4c34d1ad20af25b3c2df0cf22d9a73ec4d307ce380618e8df1873e0b7c6d3848908c6347c25e44198aae0f9c6f844158832105425a84b11a6734341a140cb842e02b406545df8bbe34cc1d94df984aa37e26f9c48906ea12f268ec4170b653446247852098ef0bc426783e70aae0b7416b800311ee0a5c18e4baf85522eba5dac27b028204fc1108ab494df325c72e49d79c0210546f98e7c8d8713ac30d45819b82159c24483331d6a14fc15e841119da12f215dc5a30b0107560e881d51b350a26537862106ea0aea107cd11041e0a2474242e393ae0b8c36149d793ae2ed2432c0f110ca03da4facc7718f5259e0428058927711041d043eb811e0fac69c89668cc7073411082a489e707342794633842a05140fd46318252117c04d863289bf347401c84df0cc518a624280690c5106de0db806904ea27d2292c2410bae0a1c0f0427184e2120c0884407806e085c20380cc835f0a6415081ae889312241b043f98916112214ac93b1b5d0a4e2928293052a033e1fc80ce894f18c43128643094e0a4c0664ed3845e0a922f1c2530bc5342624083670d7d169609384610b4a178227ac1cd09ea2ef2158c40305623422278c4f10c3539d617b8d0c9a9316bc25e435b85f60d6c6a44e6d891a04820d3c1a7042538ce092836b00ca228a69ec0d7097a088c24780c69147120c125486584fe048a42fc46b06fa12f23dcc38100a51e9e3d3885f0f7602bc3dc485f815202ac45147a790ca1e9c056885e8cfb185433e4bd184e617ea5dfc55707c60c7255bcbbf16b607dc5cc41a9956e06a45e84bf784aa09f41524bc39bee2ad2141c02d09ae056435c813f027a0a0c71945bb8a7236ac4aa8eb4831f0edc25e4183831e2f0c2dd818296cf32fc736831696c70cbc63a4afb877639d21bbc37709792bc6151854a93eb34f408849f395e2059457d416382c627cc17189f493db058c4d449e993d227b44f34b6196c22d9c1e98b62823b047409043ab87562fc41d78b0e875b0eb45fb40df8cd6191c06f408180720202764c22901a10a5e2448463076e36f425e8955052d380e05f80c7082a)) (q (ReplayFast.packedGroup 6 0x36442a785e50ae208ac28885cf17ee013412e82a504fe090c0838d5d083e37e418f8075018208cc0c3819d039a2a7c1d18a9c85630ca419884bd087a18046ae40818a9e17942b885ab001214442978081066a33442698eb2839b01d41588ab1026e0eb419c809b039a0bea158c07501fe0ac407dcab301f6294219cc137075a026c031c8070e9a018c41042fb900601943a442b1826e026c1d641cd826e0eb4034806701361d120b0c36d02c227ca040c54f0bca15c428880090102173c2c3857e83530ff40864081801215fc2a785e50ae21444297858d048a02020bbc45d0bb90436308845d05f5020602681950012153c2f285710a2208c466882f90b0e3572004cd91009a09742a785e50ae2144426282ab05520a9c156800902ee03940868081079606140ca8710830b08ac2a782a51bf20a046ae859f0b6a12c4732410d8a2217542e7848b089612cc232852f020707242a540e5830a0df473440818a9e17946c885710456013400482ad05520aac12e8511010209fc15281c903a214bc4b281cf093239ec20681cc810305dc2a785e51b2215c4115804d00120974288819d0102040c29781c9054a37e41408965000a002c2a785e50ae2158405e81a905621cac38e809b0e310206115819d19ea0ab4002800b054e0aac262825d020e0be46ae828d0502056468b81d101ca259405e81a9021a020217cc465089612b41a1419d848206720bbc54f0bca36442b8822b009a09740bb81c9054a090417c42fb8cfe1bec2ee42b18e3e1ca4396872b0e4e1cbc092848505610be62a785e50b52002c2888d9b03c10ac630882b081970ff406541778a9e17946c885710456013415382ab098a144429781771d2e345c6eb84fd06fa0d0c2328d8d050235720bbc5e50a9e15c42d7804d1b2208ac0bb41eb8952119471741778a2214bc26281eb09fa1a0c0e28cf502ee0d043c686050b9d07ae15382a906fa0bea0f3c215028a09bc0fc40099b22013412e854f0bca15c4115851103ce14bc0f582f900120974341813906710a36145849e8013153c2f285711b2208ac026825d0a22079c29781eb05f2002415382ab067206741a182451b19002600580091a2e375c6118281051a03ba19cc00b00120a74140828d033e015407742f9854e0aac28885e50a9e173c6ae824308ca06741a141eb8bca14442a785711b2208ac026825d03ce35e4288852f06fa0ce425a84c5045607ac34184fd0b6a162c69642e3842a051426f41eb8456180c73585b483cf14442f2854f039208f415285d50b9e1814301843503ce12d42a185b483cf35242a541cf8a2217942a785cf1aba119424680ed089501362a785e50ae214446c8804d03a217542e7848b050e36fa0e6c5891abd070e2328487097906a615682a907ea10346db85891ab9061620b82f8809b013400582a7001214442f285311b22153c0f58d2d03c209040f381cf00ae1c42086c7230e4a0514390408185520a9c17e81850f4e03fc04087170e2a1c6c38980db05c5020615482a705fa220c01d82e502c627ea03dcd5d1b46181455c404d8a221794298854f0ae20134274857e809b33f40d48d5d08ca36442f285110a9e173c040853106fe15c411585190ac216e42bf81cd0b6a37cc25e85791b8a152c27984d30b1e163423b843f091a10f40d981c3039e01d46d081d704b22594692804d021a2ac409b83ad02520e9c1d4809b04ee18442ee86f90dfe1c0c68286430d7e01ec3a282790ea901ee03d836b019a086440a43ad849e0eb4444806311bd0eb6032806710dd093e3c083ad0ed504de36c873b0e6601a439a410d826e0e9c1d480ff0136093c3fc87f70fce1cfc307810c849f17fc307824f015e22cc39b836b0fa5093e39987b50f5a04361b585a481ff31ac3cc80af015a1e52026c07506fe12f423b822b0b6a15e42dc8ad9026e013463583d5079e2bdc01080fe809b08ac2da857906fe16e408683fd0806101427887c30e7e0134325410d897a11dc08682af01fd04de09b89e70f5e02bc3ea410d8f4e0be41a1824f00960db43258161021a224213bc84710b6203c414883304e618a207fc0ff1c96117c22e880f015e20ca07fc3b50d461ab43138d050c9a1c0c2ee827707f6106c07f885b17a220ca20dc79317a21dd21fdc8cf015e21aa13bc8d30f1e03fc42941cd8a9e17942558cfd0352357423285110b9e02041c4824508960ccc1968710835333f428885e50a620dfc2a785711b220734232848b097a16bc2d581a8839b33f428885e50a620dfc115854f1b46095414082a50a8a07346e88e2e810314442a78081099507362558772835339542a540818a221794298854f0ae213a404085d50b9e161c65240819b2209542a785e50ae2144429884e901020f2c67e837f045614642dc8e5708ca172c12c823103a2091412082a5039a070c0e789651832030420d807504ee2e241e587a707f602bc05685b50f5237140d4427787963064118854f0bca15c428c85b904ee1e641fd84bd08ee2d1c23f85ff0faa1cdc3e987db0c1e0dac1fe85a488ff026c4f343fb87f6105c127441b88ca12246814277846230640608b88849f093c05780ad0f5a1eac3ca80d50f69093e3cc824f08fe02ac2ff87d10fa61f6c307825186ce1692127c87910ee21f406ac47b06ce18442d2408199fa14442f2853106fe) (q (ReplayFast.packedGroup 6 0x4361ba8df31a42357206ac54f0bca15c402985af0b52136c288852f00123644026825d045614642b085b901aa132c5d784eb03aa073409285cf1aba071c06681c3090e0d941c083f7014e043405a827f054a06cc0988193117e233445788a710361efc3078403042e22dc2408630832705dc2f1881682631bfc38086430dc2150445687bd0eca101c452412589b614642dc8617051a12446af84bd07ee0acc1b28381014e041c086c10d0936049436f86fb0bba22dc2418868824b049424187611a1e22d2092c8670d6a2172086c10d102a22a43b088b5116222dc23084030dd90436092810d1192227c0db8868824b218c44e81b7117904360928177021a1be4201864f10c2226c6a1875e81ab014c004854f0bca15c428880d509d6132a06ac54f0bca15c402985af0b52144429780091b2207540e680d50652064c25e843d1aba04c430b8001000e031c0624125824a04ac3ab40d5837a153c2f28d910a2215c402985a903aa14bc02687b912ca1e9c06a41cd8a22153c0f541bd80a61794288852f0012153c30b85cf1aba073c184896a81ab1794288852f009a153c2b88d91045614642dc80c1037a173c6ae80cd038e035403a8ab0838f09f424f40d58ac20352025c04b068506f66c8854f0bca15c4115804d051a01d406085110a5e14642b085b904c60354558419380a6153c2f285710b5e16a4288852f00123644026822b0a3215842dc8ec306520cc470d84bd020e10f46ae807b0262185c1468193038e00040038045017e07543d380d5155a008455740d5826e1bbc20080d4833f07142ce40ab908a02ac49140cf825211ec086885711e2117c04d8067052502ae36086450bc100d622f809b006a1df448a8919121a236c442861104ea02ac71940358c2a00d43b487770eb20da413a80690ef604a423d80ab049500d60dd8219006a21b41b980ce81031d2c41e8837107620fc0de883880a736442a785e50ae208ac04080530b6a12ac716819e837b0dcc23d81a8833f1794288852f1b22153c2b880531c5208ac2da84ab096217540de83330195039e3f2809b122503560e680d50ebe22bc45588ad1152118407340d581aa067c1b886110bc6169438086e10a7a230c23d88b481ab1d8c3b080d50ecd073640a88130e8e205c40c881b08f60d9c095810c837b08c4288844b03aa34b20cfc8bf118a22dc464845f01cd061604d87870f021e2c3bc847b04a104ce3a8809b0f1104462f0809b1255039e23d8d2e81cb1cfc398873b0e7203543a140cd81ce041a040c5e50a22153c6ae85711b2208ac02985b5095612d42588e731c5214bc0268081032a03342238d32819b08c422580cb9d861c42040c5e50a22153c2e78d910ae208ac026825d04820a92029c5e50a2214bc6c8804d04ba153c2b8822b0b560ac404082a50c06357402989570682343438840539b22153c2f285710456013400485111b8a14bc2d582b1010234c412e82a50c06173c12181071aba11946f9827f17ee37e413485790a3215842dc8477090e014c0668133030a032c07283fd04ee049c22f819f0222226447a893700d218541b488a28223183c2fd870d0e1e1ac432986bf07b60d241b481111129067e47d892511c217ec339863281970ff40bb86f91a0a193c33786af0bf6067c0658125015e044408683db0c660d2447140cb8c22204444b80cb1115067e30888fd106a032c484418584ba08ac15282690ac20314053818502ee1be4682864f0bf6248444988ef00d204420c2c8ed112224d4174891e82f306f4171413384ba08ac152826901ca04cc10a81790bf6213c4758931125a094c3198671024e19f20bcc70b0e1a1bec3388633104617844744133920a21ec46b82e911f1039605380c4819b033445d88a110c602bc07240cd819a17ec385870f0df6194c0bb88c5114e21a475b88b7015e09c2066c8c7119a22e4465881d07fa1844065c3690b49014e6c8854f0bca15c4026825d0456144429785ab0562020415286031aba173c121848708ee12b40048dc51a62041c2328df304fe2fdc6fc82690af214642b085b900a6033407280cb0bf6231c3e088cd1172232c200812902f1032e385870d0df6190c0bb88c504ee1efc06588a681cb2304431889d05d222c2066c5790b72039409480cd007600d421187b90ef61ddc3bf877d033e093a066c21902660614066863f1a0a17ec43f8dd510e906162008405111904ce10c8133030a09e43868643019a1004202891a830b086449088e311fa10046ea4133843204cc0c28069022219443218671019a18cc200840511fd061641588f511d623cc308840506d218c2099c27905d21c3432180cd0802101447240e581ca1e543cb879b05d21e92072c13301ca1f1c3f882e90f5d0396093845f01ca07340c283fd0ff20ba43e44133824e1fac3f687c50fa6094c0da8132839b0da43ff82e90f95061608688b3100103960e687b080a736442a785e50ae2013412e822b0a2214bc2d582b101020a943018d5d0872173c1218487030a134c25680091b8a15e402980e4839b1ed43d987ad033f0da40d4417986d204320b1c2190c82279c44680a911fd03960268d9104ba153c2f2857104560a9428885cf04fe37e46ae84651be62fdc0e6813701ca3a5c6eb8eb3068503960cf8179067e1e9c072888305ca00ec0b18a44839b) (ReplayFast.packedGroup 6 0x19c0f58243013600d403e803b0f22033c49940af8c22094c2f087010e0a1b846c180cb036a06e43b6408181fe01ea030c13700c20202055c0e3020d018603081b900721c040bb85e30f39020603387b50ffa1f6c3fb87cd015e01fe24181b680c3039439f83fd0e79012e2a785e51b2214442b8822b00a616a400484cb09a207542758baf0a5e16bc0e6810d009a049406a84db04ba14642b085b9038e1ee40258263016a018430b82810b96183415284770366075c69280c5010202ac09b807f0dc200e4065874080ff1c0435982170ff607ac3d187b50fee11541c580db085900e631286e100fe032c01c87e28157020409480c901ce02dc03382170e021b8406580ab123902de4fe80ed019602dc0a2811a81db1b8c36f86350df601fc1cb821700ca21ca073c13301961b7c37d8217039e019a040c4a50946128407380e5030a0324040874e81cf0dc41b9836b1219018605a8d910a9e17942b8822b009a012c0ce85110a5e014c2d780090b52073408687b909960754275812501aa136c2b08d5d12ca01841b284bd087a34ca040c4a5013602041b78367015503263ad803b01360202030cd2d0b72146411581c704c604440dd80e700c203b409b819d03ae04ac256843d068603ec15780ff0192058a095c4bd06522202088c111037206d4099873481db123413f80ed0241044605b8111023705e44134111842a0514088885110b207ec3d0411182221bfc33081690eb6026c3f987fd0fd211ec0d440b78fb2240404d8830816b36442a785e50ae208ac026804b033a1444297826304ba014c2d780090b52073408681c70f72132c0ea84eb175e049406a84db0a3215842dc80cd1aba070c243836506520fbc1fb82b30732029c05b82a5036603ec05a811b00c2039c09581110df219bc0bc81310fb2026c4804131842a04c40a281f882f3239c04d87ca826309bc13988f28257211442b8859107a1d4442688270f4211742408403025600e42538396822304442f187fc81cf185411e80cb024e1b8c36f86fb0bc6019c0f580e70486026c22f8d09100103ee03a807b00c6026c07d8965026d02de05381c70b7209fc03a8049001a02dc03d813100c707ac2f086f90e02193c37080cb00c501ee03d8195107e1d4c42b882902f220ca098c075013604dc07d40cd892238b2025c54f00a617942d48511009603346ae84911c5d0336025854f0bca15c46c8822b009a0974288852f00a616bc00485a9039a04340e387b9099607542758baf024a035426d85190ac216e40e184870b9603341b283ef07ee0e241598399014e06f40f3806703d6117c09880b504860ecc35686a91a761b84065879111e20e5c3fe4243880a100c3f2413180ea04c20f5c9131256240c3c5817911d104c6093856108be090c0dd81310dc6189c1d9840311ba07ac3bf4243912a24643c888f1126e09d403284030c1e228a0f3c0a70a3211842f086f90dfe1c04327866f0d4e1b840f380cb00c60ecc24e84030efa236c6a1888480c72474447890100c61e220f3c0a70a3202d413f82a50366150412188e703ce2402121c3b3080a100c3f141bd814e15840de80b504fe046c1528061036608f4422885710b220f43a8884d0f421204201803908ba0a4a11ec5410dba1b8c36f8d050c6a1bec1218177047a019a121c74f0eb601fa11ec85b106609cc24085fc837b158403a807b032a019c3a981eb105106562ee8177093621344208823036e202203dc6f90e02193c370807b019706ec2a0407b908a20c4406875100c70194138404b8a9e17942b88d9104560134288852f00a600242d481cd038e1ee40ea84db0a3215842dc804b00f60d9425683291c5e06f42e580cd00c6032c41681770e021b840ca823d0366150442c88310afa21420cac44b1102024406280ff15b1032e2f285110a5e153c02985a9039a01343dc807b065212b4717804b0a32158406540638bca1444297854f0ae2014c2d785a9039a043402687b9037a38bc5d785190ac2018c065c6db01b208c4225406398ba01d46388acb069a018a03dc04d0bca1444297807b0012014c2d481cd0a9e15c42d784bd087a10fc4ad8d910456132c275819d1a1a0be203dc5e50a2214bc2a7857100a616bc00485a9039a3644115804d097a132c275807b032a34cc2f280ca842f115c0bb85e3109506a609386110b4a06a41ff8910809736442a785e50ae208ac02681c70a22014c2d4800909960754275852f0b5e0734086812501aa14640338217097a11dc02542178a321794288852f0a9e15c402985af001216a40e6810d1b22013409280d5099613ac11584d103aa071c0338baf09b60d9425683291c5e06f42e5807500fa24cc4788907112a24dc057857d05d101f60dd81cf0a821b8c346807c80cf243c47d88e10f0a05e4491404b80a6153c2f285710012144426584eb0a5e16bc2d481cd021a049406a84db009624643c88933125623c42018367007206e403382eb0c6e01fa025c54f0bca3644288857100a616a400484cb09a207542758baf0a5e16bc0e6810d024a035426d8519039e3434025407d80fa07ae0338aa4839f1dfc3c787750ede0b040a28bda809706ec09886e30d1a1b7434c8369009601f647488ed11ba0ff401c82ea80970da4033834f00fa0c1402541938baa122c2e7413186d21502092c4ed0afd))))) (q (q (q (ReplayFast.packedGroup 6 0x4456f439b884a377c1ccc3a519620af21cbcae90022277a1c4c2c707ce155c6e1839f076e0e24291438b83ea35ba1c4c48b04490e1e013806684b30f9c2ab8dc31c120e7c12c85228043008470b417d82fa004c00e89a485df338403d82f10a52150c17782f9056d0e166bf8cbb13d235ca0bec17d15b90e0e148895e858f0b1c05742dd854e33ba12ac255048e0a6c0f942db804e0b6c16e438180560fa437380911be10df605e84e101850a2614482b886ef3a8c68b8e8081f7134c00182dd01f60fb4290437587a60b9c273895886e71394309437187ae07dc726863b1945030674880c0838f3ac40e38ba886870ab466542f38b2e17247544167855a059c57d8cca815f2bec1798cd7033a02bc16f42c787ce0f841ee83bb058e0a4425e42db86860b6a1b7c3c90a450db64ec801115c90dae6f38bb51b2d096e0f685531b5e0494065820901ca096c0ef436992b625a21b3c507196d0d9600b8adc86b72b7400b8a6c86b333442e3822486a327740088ae6869f124c74943499a9a03e21a1c3dd1b7902fe69e80be823b047405f43398bde37b41dc824c844b1654112859e864f37f47424263805602441f486c905b2098c26182ed091a15d41cf422387d20244015830c81a7035c0698223064d0cce04a8d9f0d090cc61c18eb485f701041dc833306620bec578805886630ee4198433388860cc62e08e63062d0cae2898e6e835306a469a43299d6a151a12cc4ad04b10c9e0488cc6863712a425583c2824f0ee409384bd063609d4003831c862702440158e03092e123413142f9877217e40258df71c120b5a177c3b705de0ada165c2f905950c3676580c686130254184837d056a0bbc68a839c831f11ac0c7430988ca11ac1ce43038b8208c421d818e85f70edc09342f989823602179c3bb0aa20e6a175cb07051909de1f083dd04ee0bac17682b885d70f841ee82770bf20af2174c041036a003416883b085cb071464442e38d6e0ec2163c5511c5611c466b42c1867a12f2158c33705710a4e15081c50da1062e0c5861e85230bb4686428d899e0bc4094427f84ee0ee45e48377057109e61788d9284ef0cac1934275890e123c18a42738aaa139415d4271866a3b3a137c55b097a256c1f2831c84c71b9c1f484c30ccd08f62678da7047a0b72130c9790022296212ec0170032003c4d3425583c209540ee42598956121c18182d684a700445a24127886e049a128c331065212f2127c0111481006e127801700362c92127ce211509092e52c801f14ed090e50c82a4847b0bcc25e423782da05bc152422b808a0cb45e28dab057a33b41a883c2844f0aec7028b6484330cdc69142178a9e17a42b942159a1a3a9415c41fb838a3b4a0fccde5082212f20f5c1df03c236ec10f829903e5079e21b842f031e08c20e7c0270af507362ae81e118f217420e1c09708da098472d41bd849a02546cb8e8b01ed06ee19b82b6822304440ee41b98a5a399a0dbc2ab0cf503be30480ef01f211a41fc41b58006001c1978cbf076206d46898ec71a3e0bb41ab83551c7e12f20dac0031ab213041898b66836700444ba41a9800e32fc1d8863d033f379420883590979067617783dd05b9065611a86e8832700444f541859972363a0bec011139d05e617786c682ef08b46b04169835e05f20b1c50d0a1e30c2099c01714e104c621383908257023c5b4412989fe13e2093c42f097904962b985770826149a08dc5a30b4235da088cd5503c103b62348258815702ac15a861d004e03b2086c2111af9041e0b886b881ff077c5da8eac81f714fc33c40ed895a0d6a004ce890011039e2c2862a81cb088422c40e38abe275a06dc20b190103560008e70819f142c186407d80fa0502065c29b046d03262ae8524816f08fc68340b5844e067a058c55b127502be2328df28157104442f408b811e022a04dc4991ca1023604680be8103258419f819b1bae01dc27a8cf700f901fe1c28e5880fb04f415e82b90c3213d429b407b8006019e26787b68077325c1638c830c7202c401d814880cb0044720869b192e0f544ac801100260194007869d0d261a6c64b8afd169a29944f682c7169e0b8415c83b1063e2cfc283830a80cb36a45954063891e12f41ef835c80c30e1c708405396c2014c5ee83d517cd014e1eb83d917b1013619a82b88097256c6434035887e12f2004c009009a153c2f28571006a072474a4039851609f42e74009809a00d429582b71b2209742a785e50ae208ac0e482a50012144426584e90a9612d42da86030b9e0674388403580123644026854f0bca15c411585110a3215842dc852f00a6136c2d485af039a043409280d509962ebc27581d5009617542e781930c2e0a3468084bd0f7209a41b280351abe0fdc1c482b3014e041c03d8063024e018404d8965026e019405785e10522085438080390e6d019603387b50ffa01fc3e6406188be0184033807d07661a8c354864f0dc2032c44a890704e201943c8407d893a100c4438919036e2372030c45f024e02bc12985e1042a177c37c849d0806193c3b888771a86235201ac54f0bca364428885710456014c2d48009099613440ea852f039a16bc0258193097a17541b285cf1a0209a4026810d051a1ee430b84eb175e049406a84db0a3216e44b280750ac2030401780ab00c204a410c8081015e) (ReplayFast.packedGroup 6 0xce019801104c500ce4cf899d0aaa2662018c305012e157c70481ad1a720dac0f481e5158a038c01981d1048e0a740bd8089027a04dc0c3803113fa06ec4e587a7015a02a40a28870806706b469c80970abe07846dd81f5053a032c044813d026e061c0dd8031806200cc3ab876100d21d720ddc30518da27f40f88a0e81db0ff416783371ad501be0b483050abe06340b38059012a04741bc81bb021e00fc378836103d608cc03785c1060603b4176833701aa35ac16b406f99d61bc408782d112c2272c67581fd024227f40fb8a1300de27c20fecceb024227f44a38a0e83770c140c681690abe059c02c8095012e09640f581bb04f6084c14f824683d7025c2af81ea837709540ee4169860a157c0c6816700b2025408e84d7005a043c0b48081061105a62af8097022207f4101816903e63ae202cc18d012e06ec1f383f91b863b14118800100b106ee0c682f9012e157c0dd85c1046210e421883b7056212f20ddc3dd037625a4158c2ed056106ee1ca895b05da06ea1bdc42b03290dbe2e0836f0461016621c8431076e12f417683371c8a0dec02c438194ca0b4e00789b684bb0b4c52b41b3836609741fb42df8bee1742113c01716550896283850f17e5041e4ea801115c502be6d48403140502562ab83e709a631dc0578095044e000c0838da707be0b7a04ac4d307ce02bc63b8557070202541fc8dc3073e000421d83b7073a08941768e450c16166c14d85b68713384c57a437986f226344c743798026004454c435986b2004400b897086b3268c0078a528687003c0088a6a863b28040088b0c85df004450a42d585aa262400b89ba85ab003c0088a6885a7003c4d442979b520e22131caa71552155455041a987ce134c2ad82a9012e170411882950352077c1db83588353025c14a81a8809b144414b82a90ab633bc04b8081158a01241db834305aa0b4c026804a833b04fc755814081a72e342aa8b8a817f00ac04883e9017e130c18e8263158902fe015809107d2344436480d3033a346c24b80be854704fc28e81408447143c2858bfa8243143c2858c1e823b0e1417782a281a71b2423a802b01220fa40ce8223023a034c09080d685470a8c1c282eb19a60de4146423d896212ac1ee823c880b284c0088b1e871328940088b308627375c03b81e9046d0c36525801116a105a615081688353025c269855f03510a5e2af84450aca09146968c790bad070e04b81c306c909661f482310abe1b9c1898522844f0e2412c4159805a135c0ae815903ea057c1134263852e0edc131830c85f30fa4048856505f1070e2b28d5b088a09140e181cc8807004458742f3898e0bca177c4cf05dd096e0b8825a824f0edc09344018a9a38d2151c27705450d8625483608527072c14942eb896a0baa1ffc32d06550c4e1f4831281ff156407f41df80f6077a19cc1c306710c9e1938d96870b133c1c243fd876e17e2194cbbd065102ae20880aa87f71a942e040e3812e038a1fcc5571cf90d9604983648667110c19942e9865a3aea0bcc2a905d1041e2698178817313440834045808a02e21f0c4d51d0d060e285818286bf02541af42a398ee133c148838507c20a8a148cafb05210a8e17889431a310a362678385051a254415185b286c3025c219836104990eee50d8011164d0d7e6fb843312d10c2628b8ce6844700ac1f4819d0612088c24b835e873b12f404a8433073a0d86237886486bf361c1af4291843a174c1dd83e105220d82010c55d0041064e0c98af886a70d4c33c435b8ab61b9c21883e91b5a0d6a1f7c3d7194619643794399884e0e621f6c50f17e9052e1eb86f30d021a6c1a386391906052a066c5cd019a17521c7cb77009e2dea1c1c3d307aa2dea1bfc50f14690d962b284450ade35446968245039a087c0f985ed0385019e0018b2b00ce2cda1adc3b704dd0be62ad802b0dce0fa421c839f023a380c6d9829b1cd9077e267855b18ee0bc41c183bb076e0e1417c837f1a3106a61f38dc308320e7c25a84490689062e4ad8bbe82c3141c1cc40d98b9e119c2fb406f802600740a189b502c2062a010c2c303bd00262a780088033006402280b90033006406c8515004201bc1ad81a917250d6e06c8021096d01be00c851507da036426e80218032145401081a900320e3c010c0d90041006600c804500dd006600c80d906b602e4536435b8172006406c836480df006406c835a808b024c2238e1b008a0aac122806f0af502e602384471c36145404980b90126157412283ef092a175a1f7cd2d048a195c07c40b9888e0aac6968245001a02e407c438f8a2a0fb206cc0d907f60fe41f7851503520e3c5e343f9855e0fe21fdc3ef0a2a0fb41fcc38f15e90fbe1c781b384ba06cc52a4121853604820d4c041065e18f429f8dc707de06a21c7c0190082145406c8e13065e18f429f8dc700b20e3c03581a8871f006428a83ed1c250dce34486a106e60e3a1fbc01d002625ba00cc013003a00644b743ef80d601621f6c32f0c7a371c4aa82b884ff0b84210419f833e349c197863d12aa371a0cfc0411a4e32fc31e8dd3033d09d622085c1049a102428a832d04ea09fa1f5c3eb180d09be048826e87bf089468d8d2087b7009469a43cf92ba12fa1dac01113c50ece1eb8582858f2bac4f0427984f20b1a1d6c55d19dd0e661cc8cbc8747)) (q (ReplayFast.packedGroup 6 0x25c0f281e30abe2b141db83a5067a0a940c8813d02be0a4c19b895b00960b040e68bbf04661b5402c805595921b545638555159500be013810f043200bc16083e506050146013810f047e0e2c017403d86d607940f4855f012e2b141db833d007a01441528191010604f402b821903820b041818267091e01d2028c08106d607a42af8097158a0edc01382ad053a045c09e80511cf20c6416085170996136410383e3024d0146039803d0abe025c56283b7016e08fc1ca805100aa0c9c1608d3f00e90e560398097047e10ec694439180e60edc1028e7f07ca0b0417a8e48861b3334186855f012e2b140408c6d06d6078c1d2839500221b1435e83910ad10e5636286bd0ad2293c2ed8a4887232d542ed8b4e85a7145c169438b840a25221c4ca89002e2cd2125ce1f04950e066d48b6886f300440078a6086d308ac1968bc5057a0f0c18d84b319da0d8c7274361884a0e42089cc0b16262db40898c0c86bf175c04d80f286b7144c1968c7486af25fc00b89b085432c540088a0884470a8412b8e1c82c7088c0b18bee822b04540c8433b86761c240db856700d6330a1aac1c50342399c14f8caf02f50d4e0c8813c867f345c09e433b8ace330c66f8dc081b303642eb4333867e066c6eb8be919ee3b340bd433180820ca2195ca79001e2812194c51516c50c6601e833712cd090e68b8242861f07ac4e6430b825e318a184c1eb16d90bee0d28abe85f31a4455d42f79506003c50a42f397fe2ecc5d880de85db0f4c29d42e987160762171c141027e061c75e42d981260b620a3c4cd028d0b7e26082f2824f049c6f340d3804e034a16dc3af1bbd0b66122802085af19dc19683ff1a320ca408182a10be5033e28580ce85a715646c540a58b460b24052856285a310944a5423185ba0b7a093c2310ada0fea037c06f0a260cb415e832b0662049a167ca050597004458842b7804e0fac5b542b587362cea081cec30662040a067c34d019d0ac6547850f14f90a466748b3e844b08945f7850918510a361a683cf1bc6329a13fc50d149d067e260819e84f70cbc2218333067a0b8c18b4279805235120fcc15f04fd04b626b80070a2a1a540968355178207e43ee42779b3a0b02131c0111691096659a8255802228a211ec42702c108761858427095d07ae1ea84bf1a961a240f542119462004459e410385d2040c76141fd861e2d3a0f5c3a51cba34320f3c68716b5077e695868b1a8d06ce0af8452835300445164195802228ba0c9c3d5196e326c34f83c682ef31f40bb8c1a8113022427e417798fa141460f4147896a16b4094c2f70251048668b853281e303e44a680f0823b39e4126411382ca0dc2086c0931a6d03f607a82bc8187084406140ed8d3e0d9a071c3371d9d030e26a8029021a030c0bb8e5e807700ec32d40cf819e0e946b440d3849a2f3c2e040cd89a20eb205fc3d51c1d02ae68686c308f902561d88cbf05c23b02048c007045616ea037c32d19ad01663368c85028d013619782fb197d00c615484d31b9d009e0188027009a0fa4118805906ae0b2c05582d880b30134018806f009a016412c406f822633ca02cc031009a02441f4855b073e0d6c01380e2809b00c4013804d012e0fe2026c11d012e00c40138d3505aa0474076855f012e02540c98ac501a60334037836b0c3207a402c81e3074a059c0268b810aaa2e12026cac5074a013403781e7006203f41db83b91b7a009c69a81f7017e25a41fe841f032a0b6205fcdad079602fa069c11d012e00c40138d3505aa157c08e8095032603340908097158a0dac0f183a502ce06a406940cd8abe025c08e8ac5009a13041db836b02ce00c41b482ed1b5a0ae41ca8335063203320d4c55f012e0474076809503262b14026836b03d201641db8031077236f40f183a5004e059c07e8d35035225a41fe841f12b60b6430c8121032b0ad40d98195002e003c4dc8555136506560ca801114c615545334195931625e44b98983032a261a0d9ce8f020601f20d4c2ed1b5a0ae41e583350daa35940fb80bf817e005c169404d8062009c02683fd1c01064e04b8031004e047469a81b2817f02fc0088a6316ca299a08ec031004e025c071c2a9193a1c4205fc98716ca260205dc9f700222c0a04ac4cf04f200c4013823d099e0134178821d0ba60ff415b809505b502b61d189d0812b0cec146404d804e0d4a018c03101da0632018c0311c0e00c40c980bf1706064c018804d017602b40d48094809b064c2bc804d0abe038a026c04d015a064c04b855f06d607a402c803102ce025c2af8ac5074a0dac0f1806f023901360568193012e157c562836b03d201641d281e302ce00c40ef804d0daa04763678cc903ce07dc08e41e797c615545ef41bb940e00445894193806205a66d48145942e0044591411d8c5e3042037c06f18e502b61c48031015a03b40c940ad871202b4076c69504ee079c2e040e38522047205dca3700222d02056c0311c2902a66ba81588113347427d406f8a1a3042018c03100d30e0400880171309016626b802d02220a0c10182368067078405d80f28063063404b855f060a0aa402c806f01022b141db803106be145c17683371ad6132a018c18d02ce0c1402c80950abe0474037808118da025c56283a506d6078c019833d017e05a41548517099603b42e08deb0061) (q (ReplayFast.packedGroup 6 0x12e2023c01b019e011c01084b90133010465f869502f2067c19783b101ea360471f4047819e006c010833b13ea02fc0108cbf076203d41708ced062e0d1c010804719322cd2023c02119320952011c0470a260cb4138822b057a0c6c2268dcc803736a4010801b1272008c5f88bfb161e058c5f784250132154c0f6824b1ca60a546bd8e9d02822fcc2fa812b02be2e6c0cb83ef03f62fe41348207199e08cc6ef8d67097e16fc1d483a706421a841c9845a813300845f883ab1bbe2fba00dc02301a6006c6d481ed004230945918c311d3a05045d1836d030e028a00dc0d30046006c6d4850f03da00845928b31084a3a740a08ae3030e08d46a381df0cd20e9437b80988037007c06980230042006c74e8ba303da05040c38e9d188e004405189d4813317642de401b8046008461d80d303da154c00d8e53052a3a740a0808f08a22e945d181870bea037c062809881a736a406980230289034e6d480d300462cac51082db052d034e01180d3004238c4011801f01a700840a840bf804212e200dc0230042006a02bc1e502ea04fa011c021028602fc02b80231d3a034c5ff8bfd17720cac04081611805034e06e82948047015c0dd81bd032a008402b8023010231b406981c3163a2c844d58b17163210942ed8367030a1ba41cc86d303ea08cc71c81e103b215640f182c9163d070e0e182ee8047065402b802305ee070e2858425002207064a58a10837b065402b80bf18a62c4460482d11809065602b80211412015c0e140a383be028c06f40dd80f601660f68e9d00b2067202bc0570141034e17882eb0429028659f80111469015e05080dd00ae034c0408c7d054e06546ee83991556073c577419580ae020405080dd01a631f41538ddd073200444f281cf1341034e0408c7d0735015e02b80d281f7133c07d405780ae028207dc38705e223dc68c821506362c141a24057832a03ec02b8a6a832b00bc07dc50f0735037605080bf18a6037451380111665037615a839b0329028605f80210286037414a85531af63a740f6808f0282061c0e281bd010217d406280fb0142313207dc22f00f63a9c07d8ea08143114459a8c5717720bcc04cc09901421f3a0decd7b03da05040e282951d3a00840a1838900f605ec02cc29b0d56016466740dd80420844067802118ce02fc04082a70042037412c826d037a073c4cb40cf819e00841ab40cf80420de205fc069010231b40e081cd017e0a5404783091af607b42a98081028217d4117815f052a023c74e8143033a033c2008e431c720fbc58f40cf845e057c0a1819d080213dc68682b9074a0c7c4a789d316ae0dc45d040bf839a0704034808118da02fc60b8b131826303c1d78e0f1296372c31683d50852078c60a8b5901fd02fe0e08b1b03820734034808118da0a9c05f8ca105f61094067894b157902fe0e681c100d202046368011142202fc4e041cd8382072e0108a09038700840088b148383063c034808118da07040e182a701ba07ac54f8ca115a9070e15381c31942004406e8994838707ac5c141c1854e0e6c0e08ddd03d62aac6508ada83830e6c6ee8011054e2684650830e837b276c5218a3f06f628ea0c7c021168e00440108a3c8317098400b80228307005c53f412787322ba2069c0d312fa004452f4123802e003c4da411782820b9409f410f8546097c04340d3802e003c4d740a78ab2024c0f080f701e6081c0218122814b0c6c6a982bc810f2fb461182bc80af003c4de4033812e157c12282b3088a15940de8bed006500f602b8a7e8067010c019403b8076005c01e403b8076299a041c3250d8a323465586d71922060a039c5db0149017e0f4823880af2a0c6e58a7a80a3009c545804b802e2cda01ec00f137100860108068807700444c3402f802e0d0c4c5402399ba26aa010c143004201cc1b581e503d2157c04b8ac5076e0cf40118051054a064409e81cb005d008e04081c306d607940f4827b007a2eec071839504ed0086039836b03d2015c0f281e30abe025c56283b7009a0cf40108ccd010200ec053802301a6012c041826f054a064419b808700bd012e2af8097158a0e940138c6d0096301415b85551801034e1b581e503d2157c04b8ac507222eea025cc6d158a0e940698011022d00ee0878027012e01cc1b581e30abe2b141d2804d0042333401d804b023a0b2c0088b17163e197c568411d9422284c5058a330aa900ee6368117059631b408b8011163e2b440fb83d90075045e5088a15141a3724362410f8042009c1678073022e02040108143021d045e1b581e503d2157c04b8ac5076e0cf46cc82a5032204f414983370316063a087c55f012e0134636810f01a6004450381a51325043e02682d30079034e589828d1539020e04b855f040a09040f04073815e0086010804d03190166123829f048e07a411140218042063202bcacd0239015602a8027089e0dba02ac24d0792034a010c30d0042012e1b581e503d2157c04b8ac5076e33345dd808101c60904236895b039a012a010c30d06d607940f4855f012e2b141db8ccd02860ccc23681c31cf2008418c895b0096073412082a5032227ba010c30d02860ccc04b836b03c6333402b829d1b32090408b8949027a07d414381870042140c0f8855f012e2b141d2805480af0c340a18333038633341b581e908da) (ReplayFast.packedGroup 6 0x65c1528241199e07d40c681490cba1a5c3508397043a0282011c16b1a5a3544122834903ca0a1410940218092006c031802100ae008c047806b02d60a940b98071027e04f426084cf03220264388806b011e15740528047005e183416181d10181008e050818d00c6012400d86d5031e00840a1805900ae008c2678d19070a01c44a940238042008c02b806919720e5c02f82af00ba019c1768b5280bb0174008869f06ce292202fc01b0aba05ac5dd829d048215244b68cf903ea0a1c0a482c302be1304044405980ae157402f8d2d048a026410982850982016408780a500fa03ca02cc29d1a5a0a1404980570aba00fc05b80f1020210fc03c40498036018c02b8049011e01ac0b582a502e604f40c880688093018c024818d00ae006c010807b028e01a402c81d3040e06440a040598aba016411d8de080b313342ae8bbb0482180c2cf84731b6e08c2024c08500c6015c00d8021028605ac07f8065054a05cc672813d093e064438882a701f6029408f805900ea012466240858036018c69681ff0aba017c0498065054a05cc010813d010a064438840859a5a07fc04980650aba017c1528173027a06446fd8245099a021c05280a700fb10d403c400b83da32bc66c84cd001601f42f4856b0b8a36241528173027d01e601184bd152204a2038c173027a072404440658482081c67c40638daa006c032807103da1574010806300f230546068a070226323c0c2407980c61b540328071010a006c6ad81ed02860a546bd819d011e057c11780bf1bb60e940088b1f0dea390a031c07103761b540328071003607b403e800b1a82356c73b855d0042050c14a8d7b0282067400381c5053e36240ff822f0356376c2b982df0bce170c2b5859909a60f2c1f88e0b00c610241a7842300f20ae418f82f9059d02fe50989d307de2702042c1cb00e336a403280bf00e208940a28e7700360214597804f165102166bd815f03da39dc00d8143052a06740478221071e12ec3328c830022328c5114071817e01940f6813f052a057c067829100e22d047688e3a80e301940f680cf05220b8c0c780bf0036356c73b814301a60a54047800703da050409f81c51cee067414d829f045e08840d580710342376c66784bb0f7202141df83bd046619ac15c8647060236f403c810b15d2109c07040d39552013c55140cf80ca02fc06786d5052a023c0f6813f02be050c0ce8221097619946418c7119462e0a067c065031e02fc0f6850f05c60a540478007027e057c00d8d5b1cee050c0ce822109761994641850f028605240088ab7149a266c0a589ca817f02840c7806503da1b5409f80bf052a006c0f6855d028606746c481ff045e12ec6ed85730cd60e942e186a10b320f2c75f8e40817f019436a81ed027e006c6ad855d028606746c481ff045e12ec6ed85730cd60e942e186a10b320f2c1c68011084e277a04cc55d1a5a09140c482d880cb02fc00d80651aa200841508b1b0132304205fc0a10a1e006c03280be818b0d2c1728299034e076a05fc55d0286050409f819d030e088464a81da81331b5400881c1084e274a02ec011145601744e5407d8aba090410381da8017002c07f406b8482081437e406580d62cfc035829100ca063c093818c80cb019400d8d2d03ea01ac1488d6f02ca2d32035c01100cb063c519806500d626bc4da89b9134a0c8c1cc89ac80d70194519818f146a12fc350806b142204c44e9406b831a24fc4ef4065936e063c00d8d2d146601a40f2806b00ca28d2035c1f5146607940f18a11075e35bc08e815f040e0d4a032c01b1a5a07d41228093149600fc4a58ddd1ade107c0af80f91336045409e405d8dca292a02cc53f06b9011e6da80d7082a0af2017c40b1ada3432011c4b505ea085200dc02303da017400d8021005e01dc125803d81220a52017c02303da39dc2a9805d003600840a1802f036e35ec0a0808f02be17d4117819d080213dc1d883811b522fc45878a0306e22fe2017c023028607b42a9813f022e050402c835502ea333c1a58299034d008e02e80af00420174011801b0b0201041978c75017e0c5c1a38cbf076203d425984111d1a0b841d28177008e026449e80d51a6a32646048cf11739008e010805d003600bc12582d7004500be02e824b00ba2c6c032803d005d019602e8182807b011c01e817700ba050c1d7806b1296372c70c80650852078c3508093173a38f4067812f174101ae0918a7a80cb372c0f180c4807b01740328183007a005c541403d80ba05dc03284bf0d42011c0f583af1a5638f401e406580ba2c6a01ec06503c6005c01e4065857e04fc08b80ff02be07640fa806516f90186384833b1986375c0cd851319520182011c35b004601f2032c06506e60caa032c0171501017600d805d0aa607b40348e53028217d46bd822f028207140a1817b09ee0ec40c6405d8036011c034805d031901860308e5880bb008404c8041065e008465f83b108223a3402e818718ea02fc18b868f01ea12cc170831b074a0aac1b18ca100d634d408680d316aa317c63f8a4f1722019437240d383be079c5db407d865a040c15e826500f9033e0a0813f01fe07141a5807b053e05ea062c13f02be045c17440bf862233b4051c0fd0571011e00d8047019e00846bd81ed0aa6050472985f5045e050c0ce84f70762)))) (q (q (ReplayFast.packedGroup 6 0x36541628075180230340da818a80eb01d400180591b2a021c1628ea31d42019c04a8c0716220f5c00d80f1180a0e946ed4095800601646ca808705060a240af82e1012a040c202409580e201646ca8003010e0b147518ea100ce30841eb809480e301640388d94812b365403380f1074a376c60e4075811e2dba038c0b7011901660498049173201d4024851b00920164584406b80922c2202cc049011e0164035801700e101ae0358067012a019c1ea806b009202ec21380ff0de60c7c34d8a6f057101c60248a7480d701d40338da90092023c0498b9515fe2d7c5e983d500e201ac099407580ea01246b24075809219d403a8049012606d405d809902fa02045cb4099821e019a03ac0490cea01d402481b5017608f403340758092024c05640678092025c03389f9012e086a033c097000636540438067049e2d2a033c06700e902366ca8d7b02da07b40a085530006021c75182c51c4a02341528ab51cce04944b1406780ce025c25c408b830e026a033c0971b2a000c1628067011602740af8098813b3654001813d027e061c0e9809b8086055204cc0991472040c51f4099812e098c08182528117000c04b8d95010e0b147518ea1011e019c1708d0d05120e94074831b1ada025c059808f012e09641738a3f138e26c42d1810b07b202743fa4087818e082c0604075812e0a82038c0bb084e033a035c04100d6044c28a8bd680d70f5402fc429019d0176005867480a705040c3811e808b18646ec824c8087037c0d18c9101b900de5108b2c806b002c02e403380ea1aec04c403198e2319403c8c4e805717ac29680a28047024c2ae802b054e0b740118cfb00f63652015cd95012605ac6a88d2d043e00ac67d8d1700e100ae6ad800b0a2200ac01880db083e2c2407d8be4806314440158d511a5a087c2ae82450126368c2eb85d501920f142f585ed03e600cc084803f1bae03e41218663093204841a0809b0116039c2c980311d920bf420e4033848a024c07b80f30086126464f808b0c1900ae2ae8245012615bc222806b0ba9008e049802306ca05ac040803280473544696821f0a2209142ae82dd027617942f6814301d617ac022809303e60204095808700460cd4296835f035a112401a813d1916105401b84cf0056032c07240379322020426c80cd09de05cc121805f18aa08141428053026e1e0c01b890a8287002c0f940eb8092157416e82451a5a16446d2841f008a02ec2f2851101d604aa09dc1d50b22173a095c0a3057a118c685412987aa03c2093c299053e07a46ff4123995a13ea075c31f01d5036613a80d8806b33b401a4009801209ca08fc0091969020e0048082823b00240d2411780120f3a08ac0090519044e0048192821f00241cc40a9801202a2086c00902b1042e00485548207002415d41018012324a07fc009158503f600484ba81f700244a540f5801232f2078c0091a9503ae0048caa81c3002465b40df8012323206ec0090301036e585801113fd03662af806e81af00240f540d580121b3a00dc01b0e0d034e00486f4819f00246b840cd97b60d345f040c79d4613542ac820b1d5a04fc0ed800317860502050c0bd0aa63a8c7508cc10ae633fc56b401583d207b42ac80a101b600540f040c5896a16cc54d40c199aa07b426a80db029a057205fc3f30c36188205ece37052902de28080b18406333a053cdaf04b6080c1bb40a580122362050cea31c6e082c2ac8ead038e078204cc28903f20a0a042c0090cb501e600485a680eb00243624065801212fa00dc0090d9500661048dae802b053414082370be1004e145827d01b1002600c80150032003c0098009060a01d4158808107d9004e00c801100262bcc004cd95001201e4042400980ea0264281855d003601d404c80611966002438880750a060cb45e282b9057a0da4166806480f73a8c066807b067d006e13a8097088202c456780c9052a006c6fa83c908123a4c68b82510a69026603c8b3e811b04fc0a08199046d01f603e80d6810b391c58d402f817a031c0bf8229005d01fe030871080fb08a4116813e80f3004400c4075803200440fe4071846e04f2035c55b00d637d41d0406b8ab60e8464383c91d2500660358075001600646b18071179901ae0358a0f0a122922035cd9500d601d613f8a0e80d701ac15589fd1d4601840668cb300f201d403dc16d1a2e08dc2f689c880f327f40358ea300c20cfc03589fd00eb33ec04b80910e2101ae03580718a1e283a035c37f140d019e0f7829503da35ec71b806719fe08dc6ff8217199e082c750406783da050414a8e370aa63a740f780671d42330404083d080cf39dc10584d5199e057412b8ce280cb0f0c7528ced0629018e53980171601017602e808100bf25dc00b89a880bb0204008825c80b7050409f82411569016600889be8093358c0058248808f010419783b100fe016a01ec00f136500be116813a801307b4004803d0782001c14a40098aba07b42f285731ab60024120813f045e37fa005c00b0319008e0498022805733b40b582a70a2201ac01582a5001a3b340758121011a0cd4645400b801602040344023848a05ac6ab80430045006e0f286ab03b9002e0c6800b00360cc4034400b8016008666d8a0e8017006c03180210daa07b46ad800b031e15740a18d7b00ae05040af8173018a) (ReplayFast.packedGroup 6 0x2cbc1ba82350071010e4a08ba702162eb201cc0a904d5008e388830500450036154802d0019008e0048dd702da066c5f48ba9007e008c02d8015062600141e285b1040600e411f8053001a09e42638067005a053c74d83f501a20bfc147841d020a04641a0402b80ba2bd2002c4c509920014013820300e1009e7518e2503d2388a00fc081003b016c00a8092802f08cc08f40159b2a082c00a80c68013005c00489491bce007402483cc80133654013800900163592004c0170016009c015836b03d207440f1855f00b20e9402b816701b6367400f80091776038c1438043063a372c5f5404392b61742015c05d004f01f46ca8017003e05c405e802b027900766ca81e5038d005e01380170092146c00b804302ce009c022801d18b50116013801718b100760218d95004e005c1b581e300fa157c02c83a50216317200bc017003a092400583cc803b005c00e806a802f010c6ca8167008a157c03e836b00b2078c1d28017169a2d440858b52808b010c6ca855f06d601640f183a5008a2a4c043804d158e0474634404580fa059c0228087009a195408e8c6f021631c2022ca9702162a52021cda9187a010c4a282488087010c03e8c45003e30fc07086d3044e2a1c02d80351886311c0398b2a808701245ea40359d46010c0258e22803f01a400f80811b29007e6d4804917aa36a401a801f0caa0ab4029401f803e157c0468c2a806b36a401a804501b22a1a01acda9002e157c01a806f165501160308d94803f01246ca801f00a20184031401f803e014403e855f006a0c146ca808f062602040cd8077053200e45d4804500aa024429c4055806a0152048c4c113923b342984039847e00e203ec20b1bd200546ca4063804e313a00fcd95004e2c040318081003e024203dc40f00f900d66ca8095006a156c04a82dd055a01ea04ac0950a2236542ad82ad099601ee021807a812b01746ca403d89c6005c01e409380562ea2031c02700c5014e01280528123009c0248bd28073080c01c4089804e0f42017c2a7001900ae015817109a2022473080c5036100ae0158cad1cc22a6a001c003005d00660018018802b000c00a408f8006029a046c0030229022e00180c2810f000c1ed407580060df2038c0030221019e00180ee80bf000c107405b80060a5202cc0031589014e0018c9c8097000c0b54043800633ea006c003001900e600181e0805705bc26881228027000c0db400982ce0ce2003c1d90007024c00180591b2a0b1400383510026019c01583d71b2a002409f815f000e36a404980390086012c1d28d0d05c2040c163404b80ce004c069802a808725040784039800e36a404981070006016404682031b2a3a8c14c800919fe024c0588ce302ba01c42a9802b027e05040098087058a019c7508095015615cc72983a5037204bc15c869d05c232445e580fd065500ae0038e26801301646ca800700060b1404983511b2a07b40f18013000e019c6d48093005600245d58941021500ae5cf8ae1075e042a004c0591b2a074c0018009011604f2004cd9503da078c00980070126057c00482c68027001c00180591b2a021c04983b515d9001e00180591b2a021c0038b8f00b2365475180130056074c0f48090805700ac0d180751b2a05040c380a48057004c00380591b2a023c01581d31c4a0d62015cd951d46000c048815d03d2049c26181da8027001c0c680590006023c101802b002605740cf83588027001c047801300ea068c0808235172100ae003808f0026019c0c680750056068c0878101046a2e1a015c03903c6001c0478059000600ac033818d1d0602640878b84807300e402c820300ea000c6ca814103b6061c261804302b900e603a8d950466075c029402b800e063400180591b2a021c04780951ca60d62009c0591b2a016c00980b10119004e025808f000e0634033801300f22dfa009c55d031a025c02c8d951d46000c02f81e303a607a40488099027a056c0aa84c1002600ac01c4099800e063402c8d9500060b14047815f0012027a048c003046e0a9409e81bf02a9017e02c818d00b636542ae8067027e076c0a9810f00bd016e6ca8ea303ae016a02fc007011e32cc4e280111c75012e02c8d9500060b14047800700ce0634141828900e204b40af82e1010a043c3668b8508422e02003c04b00b20634003828905c23654141815f0132040c02f80110122292a04cc0591b2a017c008806700960f5c0488003058a291c00d806680bf012c02c818d000e0a241708d950506057c0488003058a2d340818b508097001c02580591b2a0634001808700ce043c5a081b505a9012e00180591b2a021c0088a4c800f0214048818d00ce325c04c83d700be01e4033818d000e012c04e4007800e0ca4070810f0d3e31443838b3280bf019c04c83d70122026c050805f00363182050c05f16750276546801b14b9026e03380790319026600180591b2a021c04c81a9167102660c680671c1a0b8468683a50251024600180591b2a021c1628ea3031a3a8403a80670aa602340f68d7b00e202546ed8573040633fc0408141074a06e407e818703be0ae4332866b05c2325c3508e0d061501d6057809700ce023c04c80750136024406b8b6c813701646ca8003010e019c047809501ae2b445b98b7107a6006a04ac1ed014101d604c800300b2)) (q (ReplayFast.packedGroup 4 0x1a007c29900be01ec04540059b522bd401580230042004c00a8019003600940028a1d1446270c02783d7144a10941d9820d0d3a147c192823512f600744ea40058042009400d8019002a004c0088b29165e2b4c02783d7166210941d9800f041a1a7452d851f000a353c11a8ae2804b006c00c8015002600b4012826b0caa0e0c08b401b801212e200cc0210012005400980290032006c6198c371872013c61d837b01062e9400e8a8480372b041dd80150032004c00d8c4118922cbc076801506c204c46258d851759006e00c80370042038434f82090052004c00d8b29009e2cc41bd808315c6296c00ec0051a9d006e0108db9075e09ac08580a903c608cc00340138012007400a8013184a30bc070869f1646006c00c8c2d008636e4135401b80122c8c6128b7507ae006c02d8c2c8027007450f8013001e09ac0428c970071004e01680130c0d00e60048a87186a30f400982e7005238345bc402395ea008c01c404380120f1400a8ea3017e00b426b8c2f185a309c59183af021a168c04280f10216053449786cd0dd60f5c0f1857d023606cc5ba403980fe05a2011c023001230d2011caf50056008c5d4819b0e21008e57a802b002a016c01b8711006a0024011871100ee078c0218dd702be0c145d18b5d004203d41d789ad1662) (q (ReplayFast.packedGroup 3 0xd4010800900ca0404350801b003a00444e5802313ca278c1d989da804700840048235127e31ea00ec00900422ba449f8b468037008451a836d002208d45a1401988f236cc68640178012135426b8003010e005c135400f80123654043801302de0a0c135800f02ae080400bc19f0caa0474018400f9b2a2fa40c381a3014a0082001c0131b2a000c13580b9002a022401d803d00320b52001c009002e002401080131b2a0d641e88029158200bc01e803b00320b5426a83e11b62003c0d1823701aa188c06e8187000601b40d740199b2a01e4019826a802f035c1e840139b2a080c0138068800f00840c38139002e) (ReplayFast.packedGroup 2 0x1b2a04d412480050002002c183800100162c22000cd9500b600246ca8001001a09ac00b8003010e004c06a8623002a195400f811d000e003c09e80470061003e0108187016a37bc06e40078026365409f800702810006001803f0026005c000815d010e3654007815b003201d40d18041002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19968 : (runProg 6 (evenMask 217) (s19968,get4 s19968 0) p19968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h74 h85 h89 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s19968 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1395,(R Z6817 u68 68),Z1395,Z1395⟩,⟨(R u48 Z2249 48),(R Z7654 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3249⟩,⟨⟨Z379,Z5269,Z379,Z379⟩,⟨(R u96 Z1602 96),(R Z6980 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2409 48),Z3619⟩,⟨⟨Z706,Z5689,Z706,Z706⟩,⟨(R Z1869 u68 68),(R Z7218 u74 74),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R Z2680 u114 114),Z3877⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6725 u68 68),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),Z7371,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3023 u51 51) u57 57),Z4876⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5107,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1444 96),(R Z6845 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2300,(R Z7685 u85 85),Z2300,Z2300⟩,Z3322⟩,⟨⟨(R u2 Z476 2),Z5356,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1649 96),(R Z7047 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2465 48),Z3704⟩,⟨⟨Z774,Z5827,Z774,Z774⟩,⟨Z1927,(R (R Z7237 u74 74) u85 85),Z1927,Z1927⟩,(R Z2755 u50 50),Z4292⟩,⟨⟨(R Z1145 u85 85),(R Z6747 u68 68),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2134,(R Z7432 u85 85),Z2134,Z2134⟩,Z3052,Z4917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5165,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1505 89),(R Z6867 u68 68),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2338,Z7761,Z2338,Z2338⟩,Z3433⟩,⟨⟨Z561,Z5402,Z561,Z561⟩,⟨Z1770,(R (R Z7133 u55 55) u119 119),Z1770,Z1770⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6086 u55 55) u119 119),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1970,(R Z7270 u74 74),Z1970,Z1970⟩,Z2866,Z4747⟩,⟨⟨(R u96 Z1232 96),(R (R Z6767 u68 68) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2184 u74 74),Z7491,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3134,Z4951⟩⟩,⟨⟨⟨Z300,Z5198,Z300,Z300⟩,⟨(R u96 Z1558 96),(R Z6910 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z7795,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3510⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5564,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1818,(R (R Z7190 u74 74) u85 85),Z1818,Z1818⟩,(R (R Z2649 u50 50) u51 51),Z3829⟩,⟨⟨Z992,(R (R Z6638 u55 55) u119 119),Z992,Z992⟩,⟨(R Z2027 u119 119),Z7323,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2946,Z4791⟩,⟨⟨(R u89 (R Z1306 u81 81) 89),(R Z6790 u68 68),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2226,(R (R Z7608 u55 55) u119 119),Z2226,Z2226⟩,Z3182,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1400 89),(R (R Z6822 u68 68) u85 85),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2269 112),(R Z7659 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260⟩,⟨⟨(R Z404 u68 68),Z5285,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1606 96),Z7002,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2429 112),Z3649⟩,⟨⟨(R Z723 u74 74),Z5704,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7223 u55 55) u74 74) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u49 Z2688 49),Z3881⟩,⟨⟨Z1099,(R Z6729 u68 68),Z1099,Z1099⟩,⟨Z2083,(R (R Z7379 u55 55) u119 119),Z2083,Z2083⟩,Z3031,Z4885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5113,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1451 96),(R Z6849 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,Z7743,Z2314,Z2314⟩,Z3339⟩,⟨⟨Z518,Z5374,Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7051 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2472 112),Z3712⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5842,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1953,(R Z7252 u74 74),Z1953,Z1953⟩,Z2763,Z4600⟩,⟨⟨Z1160,(R (R Z6751 u68 68) u74 74),Z1160,Z1160⟩,⟨Z2143,(R (R Z7449 u55 55) u119 119),Z2143,Z2143⟩,Z3080,Z4923⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5172,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1520 32),(R (R (R Z6874 u55 55) u68 68) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,Z7766,Z2342,Z2342⟩,Z3452⟩,⟨⟨Z567,Z5413,Z567,Z567⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7167 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2518 113),Z3769⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z6220 u55 55) u74 74) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1984,(R Z7275 u74 74),Z1984,Z1984⟩,(R Z2890 u119 119),Z4754⟩,⟨⟨(R u96 Z1242 96),(R Z6773 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2188 u74 74),Z7533,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3146,Z4973⟩⟩,⟨⟨⟨Z320,Z5206,Z320,Z320⟩,⟨Z1572,(R Z6915 u74 74),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R (R Z7804 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3522⟩,⟨⟨Z656,Z5570,Z656,Z656⟩,⟨Z1834,(R (R (R Z7198 u55 55) u74 74) u119 119),Z1834,Z1834⟩,Z2659,Z3847⟩,⟨⟨Z1014,(R (R Z6689 u55 55) u119 119),Z1014,Z1014⟩,⟨(R u48 Z2038 48),(R Z7333 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z2971 u50 50) u57 57),Z4816⟩,⟨⟨(R u89 Z1338 89),(R Z6797 u68 68),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2230,(R (R Z7619 u55 55) u119 119),Z2230,Z2230⟩,Z3191,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5072,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1406,(R (R Z6826 u68 68) u85 85),Z1406,Z1406⟩,⟨(R u112 Z2279 112),(R (R (R Z7663 u55 55) u85 85) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u65 Z447 65),Z5301,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1636 32),(R (R Z7018 u55 55) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2433 112),Z3663⟩,⟨⟨Z749,Z5770,Z749,Z749⟩,⟨Z1905,(R (R Z7229 u74 74) u85 85),Z1905,Z1905⟩,(R u113 Z2712 113),Z3886⟩,⟨⟨Z1133,(R Z6735 u68 68),Z1133,Z1133⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7394 u55 55) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3043,Z4899⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5134,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1458 96),(R Z6856 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,Z7747,Z2327,Z2327⟩,Z3394⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5390,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1723,(R (R Z7064 u55 55) u119 119),Z1723,Z1723⟩,(R u112 Z2477 112),Z3719⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5852,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1958,(R Z7256 u74 74),Z1958,Z1958⟩,(R Z2782 u114 114),Z4733⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z6757 u68 68) u74 74),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2156,Z7453,Z2156,Z2156⟩,Z3100,Z4931⟩⟩,⟨⟨⟨Z287,Z5179,Z287,Z287⟩,⟨(R u32 Z1534 32),(R (R Z6897 u55 55) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z7773,Z2346,Z2346⟩,Z3463⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5488,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1800,(R (R Z7176 u74 74) u85 85),Z1800,Z1800⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨Z969,(R (R Z6335 u55 55) u119 119),Z969,Z969⟩,⟨Z2007,(R (R (R Z7287 u55 55) u74 74) u119 119),Z2007,Z2007⟩,(R u113 Z2927 113),Z4764⟩,⟨⟨(R u89 Z1281 89),(R Z6780 u68 68),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2201,(R Z7571 u85 85),Z2201,Z2201⟩,Z3154,Z4992⟩⟩,⟨⟨⟨Z347,Z5229,Z347,Z347⟩,⟨(R u32 Z1578 32),Z6961,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3575⟩,⟨⟨Z666,Z5582,Z666,Z666⟩,⟨Z1847,(R Z7202 u74 74),Z1847,Z1847⟩,Z2671,Z3866⟩,⟨⟨Z1019,(R Z6715 u68 68),Z1019,Z1019⟩,⟨(R u48 Z2048 48),(R Z7340 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2993 u114 114),Z4839⟩,⟨⟨Z1351,(R Z6804 u68 68),Z1351,Z1351⟩,⟨Z2237,(R Z7645 u85 85),Z2237,Z2237⟩,Z3206,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5082,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1430 32),(R Z6841 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R Z7670 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u2 Z470 2),Z5312,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1643 96),(R Z7039 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2437 112),Z3680⟩,⟨⟨Z766,Z5784,Z766,Z766⟩,⟨Z1920,(R (R Z7233 u74 74) u85 85),Z1920,Z1920⟩,Z2734,Z4100⟩,⟨⟨Z1139,(R Z6742 u68 68),Z1139,Z1139⟩,⟨Z2122,(R (R Z7419 u55 55) u119 119),Z2122,Z2122⟩,Z3048,Z4909⟩⟩,⟨⟨⟨Z160,Z5150,Z160,Z160⟩,⟨(R u89 Z1498 89),(R Z6863 u68 68),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2333,Z7752,Z2333,Z2333⟩,Z3424⟩,⟨⟨Z555,Z5396,Z555,Z555⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z7103 u55 55) u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u112 Z2484 112),Z3759⟩,⟨⟨Z920,(R (R Z5981 u68 68) u85 85),Z920,Z920⟩,⟨Z1966,(R Z7263 u74 74),Z1966,Z1966⟩,Z2852,Z4741⟩,⟨⟨(R u32 Z1218 32),(R (R Z6761 u68 68) u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2167,Z7460,Z2167,Z2167⟩,Z3105,Z4940⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5189,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1548 96),(R (R Z6905 u74 74) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R (R Z7783 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3500⟩,⟨⟨Z618,Z5543,Z618,Z618⟩,⟨Z1813,(R (R (R Z7184 u55 55) u74 74) u119 119),Z1813,Z1813⟩,(R Z2626 u119 119),Z3813⟩,⟨⟨(R Z985 u81 81),(R (R Z6585 u55 55) u119 119),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2018,Z7299,Z2018,Z2018⟩,(R u113 (R u89 Z2934 89) 113),Z4774⟩,⟨⟨(R u89 (R Z1301 u81 81) 89),(R Z6785 u68 68),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2209,Z7598,Z2209,Z2209⟩,Z3158,Z4998⟩⟩,⟨⟨⟨Z352,Z5250,Z352,Z352⟩,⟨(R u32 Z1582 32),(R Z6973 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R (R Z7827 u55 55) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3614⟩,⟨⟨Z670,Z5680,Z670,Z670⟩,⟨Z1865,(R Z7207 u74 74),Z1865,Z1865⟩,(R Z2675 u114 114),Z3873⟩,⟨⟨Z1037,(R (R Z6719 u68 68) u85 85),Z1037,Z1037⟩,⟨(R u112 Z2064 112),(R (R Z7358 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2999,Z4861⟩,⟨⟨(R Z1381 u25 25),(R Z6811 u68 68),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2241,(R Z7650 u85 85),Z2241,Z2241⟩,Z3211,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5059,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u89 Z1397 89),(R (R Z6819 u68 68) u85 85),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2253 48),(R Z7655 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3250⟩,⟨⟨Z382,Z5271,Z382,Z382⟩,⟨(R u96 Z1603 96),(R Z6981 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2410 48),Z3620⟩,⟨⟨(R Z718 u74 74),Z5691,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1870 u68 68),(R Z7219 u74 74),(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2681,Z3878⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6726 u68 68),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2073 112),(R (R Z7373 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3025 u51 51) u57 57),Z4877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5108,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1445 96),(R Z6846 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2306,(R (R Z7737 u55 55) u119 119),Z2306,Z2306⟩,Z3328⟩,⟨⟨(R u2 Z477 2),Z5357,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1652 96),(R Z7048 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2468 48),Z3707⟩,⟨⟨Z775,Z5833,Z775,Z775⟩,⟨Z1930,(R Z7249 u74 74),Z1930,Z1930⟩,(R Z2756 u50 50),Z4400⟩,⟨⟨Z1148,(R (R Z6748 u68 68) u74 74),Z1148,Z1148⟩,⟨Z2135,Z7445,Z2135,Z2135⟩,Z3054,Z4919⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5166,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1508,(R Z6868 u68 68),Z1508,Z1508⟩,⟨Z2339,(R (R Z7763 u55 55) u119 119),Z2339,Z2339⟩,Z3434⟩,⟨⟨Z562,Z5404,Z562,Z562⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7141 u55 55) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨Z936,(R (R Z6185 u74 74) u85 85),Z936,Z936⟩,⟨Z1972,(R Z7271 u74 74),Z1972,Z1972⟩,Z2878,Z4749⟩,⟨⟨(R u96 Z1236 96),(R Z6769 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u74 74),(R (R Z7497 u55 55) u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3135,Z4960⟩⟩,⟨⟨⟨Z308,Z5201,Z308,Z308⟩,⟨(R u96 Z1559 96),(R Z6911 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z7796,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3515⟩,⟨⟨Z651,Z5565,Z651,Z651⟩,⟨Z1821,(R Z7192 u74 74),Z1821,Z1821⟩,(R (R Z2650 u50 50) u51 51),Z3831⟩,⟨⟨Z993,(R (R Z6640 u55 55) u119 119),Z993,Z993⟩,⟨(R Z2028 u119 119),Z7325,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R Z2967 u50 50) u57 57),Z4793⟩,⟨⟨Z1307,(R Z6791 u68 68),Z1307,Z1307⟩,⟨Z2227,Z7609,Z2227,Z2227⟩,Z3184,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u89 Z1401 89),(R (R Z6823 u68 68) u85 85),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2273 112),(R Z7660 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z405 u68 68),Z5291,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1607 96),(R (R Z7005 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2430 112),Z3651⟩,⟨⟨Z724,Z5762,Z724,Z724⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7224 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2698 49),Z3882⟩,⟨⟨Z1102,(R Z6730 u68 68),Z1102,Z1102⟩,⟨Z2084,(R (R Z7384 u55 55) u119 119),Z2084,Z2084⟩,Z3032,Z4887⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5114,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1452 96),(R (R (R Z6852 u55 55) u68 68) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R (R Z7744 u55 55) u119 119),Z2315,Z2315⟩,Z3341⟩,⟨⟨Z519,Z5376,Z519,Z519⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7052 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2473 112),Z3713⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5848,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1955,(R (R (R Z7253 u55 55) u74 74) u119 119),Z1955,Z1955⟩,Z2776,Z4652⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z6752 u68 68) u74 74) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2144,Z7450,Z2144,Z2144⟩,Z3081,Z4927⟩⟩,⟨⟨⟨Z247,Z5173,Z247,Z247⟩,⟨(R u32 Z1522 32),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z7768,Z2343,Z2343⟩,Z3456⟩,⟨⟨Z588,Z5414,Z588,Z588⟩,⟨Z1796,(R (R Z7168 u55 55) u119 119),Z1796,Z1796⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3771⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6278 u55 55) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1988,(R Z7276 u74 74),Z1988,Z1988⟩,(R Z2891 u119 119),Z4758⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6775 u55 55) u68 68) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R (R Z7535 u55 55) u119 119),Z2189,Z2189⟩,Z3147,Z4975⟩⟩,⟨⟨⟨Z333,Z5220,Z333,Z333⟩,⟨(R u32 Z1574 32),(R Z6916 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R (R Z7808 u55 55) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3524⟩,⟨⟨Z659,Z5571,Z659,Z659⟩,⟨Z1843,(R Z7199 u74 74),Z1843,Z1843⟩,Z2662,Z3852⟩,⟨⟨Z1015,(R (R Z6690 u55 55) u119 119),Z1015,Z1015⟩,⟨(R u48 Z2039 48),(R Z7334 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2978,Z4819⟩,⟨⟨(R u89 Z1340 89),(R Z6798 u68 68),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2231,(R (R Z7623 u55 55) u119 119),Z2231,Z2231⟩,Z3192,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5078,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1411,(R (R Z6827 u68 68) u85 85),Z1411,Z1411⟩,⟨(R u112 Z2280 112),(R Z7664 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5302,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1638 32),(R (R Z7023 u55 55) u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2434 112),Z3665⟩,⟨⟨Z761,Z5772,Z761,Z761⟩,⟨Z1911,(R (R Z7230 u74 74) u85 85),Z1911,Z1911⟩,(R u113 Z2713 113),Z3976⟩,⟨⟨Z1134,(R (R Z6736 u68 68) u85 85),Z1134,Z1134⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7401,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3044,Z4903⟩⟩,⟨⟨⟨(R u2 Z155 2),Z5136,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨Z1466,(R Z6858 u68 68),Z1466,Z1466⟩,⟨Z2328,Z7749,Z2328,Z2328⟩,Z3395⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5391,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7078 u55 55) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2478 112),Z3738⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5858,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1960,(R Z7257 u74 74),Z1960,Z1960⟩,(R Z2783 u114 114),Z4734⟩,⟨⟨Z1201,(R (R Z6758 u68 68) u74 74),Z1201,Z1201⟩,⟨Z2159,Z7454,Z2159,Z2159⟩,Z3101,Z4933⟩⟩,⟨⟨⟨Z289,Z5181,Z289,Z289⟩,⟨(R u32 Z1535 32),(R Z6901 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z7775,Z2347,Z2347⟩,Z3465⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5497,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1801,(R Z7178 u74 74),Z1801,Z1801⟩,(R u113 Z2615 113),Z3794⟩,⟨⟨Z971,(R (R Z6553 u55 55) u119 119),Z971,Z971⟩,⟨Z2010,(R (R (R Z7288 u55 55) u74 74) u119 119),Z2010,Z2010⟩,(R u113 (R u89 Z2928 89) 113),Z4766⟩,⟨⟨(R u89 Z1283 89),(R (R Z6781 u68 68) u85 85),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2203,Z7588,Z2203,Z2203⟩,Z3155,Z4994⟩⟩,⟨⟨⟨Z349,Z5233,Z349,Z349⟩,⟨(R u32 Z1579 32),Z6962,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R (R Z7814 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3579⟩,⟨⟨Z667,Z5583,Z667,Z667⟩,⟨Z1852,(R (R Z7203 u74 74) u85 85),Z1852,Z1852⟩,Z2672,Z3868⟩,⟨⟨Z1028,(R Z6716 u68 68),Z1028,Z1028⟩,⟨(R u48 Z2050 48),(R Z7341 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2994 u114 114),Z4842⟩,⟨⟨(R Z1359 u74 74),(R Z6808 u68 68),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2238,(R Z7647 u85 85),Z2238,Z2238⟩,Z3207,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5086,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1431 32),(R Z6842 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z7678 u55 55) u85 85) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z472,Z5330,Z472,Z472⟩,⟨(R u96 Z1644 96),(R Z7040 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2456 48),Z3699⟩,⟨⟨Z771,Z5817,Z771,Z771⟩,⟨Z1922,(R (R (R (R Z7234 u55 55) u74 74) u85 85) u119 119),Z1922,Z1922⟩,Z2748,Z4104⟩,⟨⟨Z1140,(R (R (R Z6744 u55 55) u68 68) u119 119),Z1140,Z1140⟩,⟨Z2130,(R Z7424 u85 85),Z2130,Z2130⟩,Z3049,Z4913⟩⟩,⟨⟨⟨Z161,Z5151,Z161,Z161⟩,⟨(R u89 Z1499 89),(R Z6864 u68 68),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2334,Z7753,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z557,Z5397,Z557,Z557⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R (R Z7114 u55 55) u85 85) u119 119),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u112 Z2485 112),Z3760⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z6014 u55 55) u68 68) u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1967,(R Z7264 u74 74),Z1967,Z1967⟩,Z2853,Z4743⟩,⟨⟨(R u32 Z1219 32),(R (R Z6762 u68 68) u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2170,(R (R Z7475 u55 55) u119 119),Z2170,Z2170⟩,Z3115,Z4946⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5192,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1549 96),(R Z6907 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R (R Z7791 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3503⟩,⟨⟨Z622,Z5547,Z622,Z622⟩,⟨Z1814,(R Z7187 u74 74),Z1814,Z1814⟩,Z2628,Z3823⟩,⟨⟨(R Z986 u81 81),(R (R Z6586 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2021,(R (R Z7303 u55 55) u119 119),Z2021,Z2021⟩,(R u113 Z2936 113),Z4777⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R Z6786 u68 68),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2214,(R (R Z7601 u55 55) u119 119),Z2214,Z2214⟩,Z3163,Z5000⟩⟩,⟨⟨⟨Z360,Z5251,Z360,Z360⟩,⟨(R u96 Z1599 96),(R Z6977 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R (R Z7829 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3615⟩,⟨⟨Z676,Z5685,Z676,Z676⟩,⟨(R Z1866 u68 68),(R Z7209 u74 74),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R Z2676 u114 114),Z3874⟩,⟨⟨(R Z1040 u68 68),(R Z6721 u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u112 Z2065 112),Z7360,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3009,Z4862⟩,⟨⟨Z1385,(R Z6812 u68 68),Z1385,Z1385⟩,⟨Z2242,(R Z7651 u85 85),Z2242,Z2242⟩,Z3234,Z5049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5061,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u89 Z1398 89),(R (R Z6820 u68 68) u85 85),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2255 48),(R Z7657 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3253⟩,⟨⟨Z383,Z5273,Z383,Z383⟩,⟨(R u96 Z1604 96),Z6994,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2411 48),Z3639⟩,⟨⟨(R Z720 u74 74),Z5692,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1871,(R Z7220 u74 74),Z1871,Z1871⟩,(R u49 Z2686 49),Z3879⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z6727 u55 55) u68 68) u119 119),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2074 112),Z7374,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3026,Z4881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5109,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1446 96),(R Z6847 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z7741,Z2312,Z2312⟩,Z3335⟩,⟨⟨(R u2 Z479 2),Z5359,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1658 96),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u48 Z2469 48),Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5837,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1934,(R Z7250 u74 74),Z1934,Z1934⟩,(R Z2757 u50 50),Z4492⟩,⟨⟨Z1149,(R (R Z6749 u68 68) u74 74),Z1149,Z1149⟩,⟨Z2136,Z7446,Z2136,Z2136⟩,Z3060,Z4920⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1511 89),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2340,(R (R Z7764 u55 55) u119 119),Z2340,Z2340⟩,Z3439⟩,⟨⟨Z563,Z5406,Z563,Z563⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7154 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2513 113),Z3765⟩,⟨⟨Z941,(R (R (R Z6217 u55 55) u74 74) u119 119),Z941,Z941⟩,⟨Z1974,(R Z7272 u74 74),Z1974,Z1974⟩,Z2879,Z4751⟩,⟨⟨(R u96 Z1238 96),(R Z6771 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2186 u74 74),Z7525,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3140,Z4971⟩⟩,⟨⟨⟨Z309,Z5202,Z309,Z309⟩,⟨(R u96 Z1560 96),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R (R Z7799 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3519⟩,⟨⟨Z653,Z5566,Z653,Z653⟩,⟨Z1822,(R Z7194 u74 74),Z1822,Z1822⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩,⟨⟨Z999,(R (R Z6658 u55 55) u119 119),Z999,Z999⟩,⟨Z2030,(R (R Z7328 u55 55) u119 119),Z2030,Z2030⟩,(R (R Z2968 u50 50) u57 57),Z4795⟩,⟨⟨(R u89 Z1335 89),(R Z6792 u68 68),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2228,(R (R Z7614 u55 55) u119 119),Z2228,Z2228⟩,Z3189,Z5019⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z5069,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u89 Z1402 89),(R (R Z6824 u68 68) u85 85),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2274 112),(R Z7661 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u65 Z443 65),Z5292,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1608 96),Z7006,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2431 112),Z3658⟩,⟨⟨Z735,Z5764,Z735,Z735⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7226 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2699 49),Z3883⟩,⟨⟨Z1104,(R (R Z6731 u68 68) u74 74),Z1104,Z1104⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7392 u55 55) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3033,Z4888⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5131,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1456 96),(R Z6854 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,Z7745,Z2318,Z2318⟩,Z3375⟩,⟨⟨Z522,Z5378,Z522,Z522⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2474 112),Z3715⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5849,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1956,(R Z7254 u74 74),Z1956,Z1956⟩,Z2780,Z4688⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6754 u68 68) u74 74),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2145,Z7451,Z2145,Z2145⟩,Z3086,Z4929⟩⟩,⟨⟨⟨Z261,Z5174,Z261,Z261⟩,⟨(R u32 Z1523 32),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2344,Z7769,Z2344,Z2344⟩,Z3458⟩,⟨⟨Z590,Z5417,Z590,Z590⟩,⟨Z1797,(R Z7174 u74 74),Z1797,Z1797⟩,(R u113 Z2603 113),Z3773⟩,⟨⟨Z967,(R (R Z6280 u55 55) u119 119),Z967,Z967⟩,⟨Z1990,(R (R (R Z7279 u55 55) u74 74) u119 119),Z1990,Z1990⟩,(R u113 Z2921 113),Z4760⟩,⟨⟨(R u96 Z1245 96),(R Z6778 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2192,(R (R Z7542 u55 55) u119 119),Z2192,Z2192⟩,Z3152,Z4977⟩⟩,⟨⟨⟨Z340,Z5225,Z340,Z340⟩,⟨(R u32 Z1576 32),Z6932,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),Z7811,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3525⟩,⟨⟨Z660,Z5575,Z660,Z660⟩,⟨Z1845,(R Z7200 u74 74),Z1845,Z1845⟩,Z2663,Z3854⟩,⟨⟨Z1016,(R (R Z6692 u55 55) u119 119),Z1016,Z1016⟩,⟨(R u48 Z2041 48),(R Z7335 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2988,Z4822⟩,⟨⟨(R u89 Z1342 89),(R Z6800 u68 68),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2232,(R (R Z7627 u55 55) u119 119),Z2232,Z2232⟩,Z3193,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5080,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1418 32),(R (R Z6828 u68 68) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R Z7665 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u65 Z450 65),Z5308,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1640 32),(R (R Z7031 u55 55) u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2435 112),Z3666⟩,⟨⟨Z764,Z5775,Z764,Z764⟩,⟨Z1918,(R (R Z7231 u74 74) u85 85),Z1918,Z1918⟩,(R u113 Z2724 113),Z4056⟩,⟨⟨Z1137,(R Z6740 u68 68),Z1137,Z1137⟩,⟨Z2110,Z7413,Z2110,Z2110⟩,Z3046,Z4904⟩⟩,⟨⟨⟨Z158,Z5137,Z158,Z158⟩,⟨Z1486,(R (R (R Z6859 u55 55) u68 68) u119 119),Z1486,Z1486⟩,⟨Z2331,(R (R Z7750 u55 55) u119 119),Z2331,Z2331⟩,Z3397⟩,⟨⟨Z545,Z5393,Z545,Z545⟩,⟨Z1749,(R (R Z7091 u55 55) u119 119),Z1749,Z1749⟩,(R u112 Z2481 112),Z3756⟩,⟨⟨Z883,Z5862,Z883,Z883⟩,⟨Z1962,(R Z7258 u74 74),Z1962,Z1962⟩,(R Z2785 u114 114),Z4737⟩,⟨⟨(R u32 Z1206 32),(R (R Z6759 u68 68) u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2162,Z7455,Z2162,Z2162⟩,Z3103,Z4935⟩⟩,⟨⟨⟨Z293,Z5182,Z293,Z293⟩,⟨(R u96 Z1546 96),(R Z6903 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R (R Z7778 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3467⟩,⟨⟨(R Z616 u68 68),Z5522,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1811,(R Z7180 u74 74),Z1811,Z1811⟩,(R u113 Z2616 113),Z3799⟩,⟨⟨(R Z983 u81 81),(R (R Z6554 u55 55) u119 119),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z2014,(R (R (R Z7289 u55 55) u74 74) u119 119),Z2014,Z2014⟩,(R u113 Z2930 113),Z4767⟩,⟨⟨(R u89 Z1284 89),(R Z6783 u68 68),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2204,(R (R Z7593 u55 55) u119 119),Z2204,Z2204⟩,Z3156,Z4995⟩⟩,⟨⟨⟨Z350,Z5234,Z350,Z350⟩,⟨(R u32 Z1580 32),(R (R Z6967 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R (R Z7819 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3589⟩,⟨⟨Z668,Z5586,Z668,Z668⟩,⟨Z1856,(R Z7205 u74 74),Z1856,Z1856⟩,Z2673,Z3869⟩,⟨⟨Z1030,(R Z6717 u68 68),Z1030,Z1030⟩,⟨(R u112 Z2058 112),Z7354,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2996 u114 114),Z4847⟩,⟨⟨Z1360,(R Z6809 u68 68),Z1360,Z1360⟩,⟨Z2239,(R (R (R Z7648 u55 55) u85 85) u119 119),Z2239,Z2239⟩,Z3208,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5087,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1432 32),(R Z6843 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2292,(R (R (R Z7682 u55 55) u85 85) u119 119),Z2292,Z2292⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u2 Z473 2),Z5333,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1645 96),(R (R Z7041 u74 74) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2457 48),Z3701⟩,⟨⟨Z772,Z5819,Z772,Z772⟩,⟨Z1923,(R (R Z7235 u74 74) u85 85),Z1923,Z1923⟩,Z2750,Z4168⟩,⟨⟨Z1141,(R Z6745 u68 68),Z1141,Z1141⟩,⟨Z2131,(R Z7425 u85 85),Z2131,Z2131⟩,Z3050,Z4914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5153,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1502,(R (R (R Z6865 u55 55) u68 68) u119 119),Z1502,Z1502⟩,⟨Z2335,(R (R Z7755 u55 55) u119 119),Z2335,Z2335⟩,Z3428⟩,⟨⟨Z559,Z5399,Z559,Z559⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7115 u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u112 Z2487 112),Z3761⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z6016 u55 55) u68 68) u119 119),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1968,(R Z7265 u74 74),Z1968,Z1968⟩,(R Z2864 u55 55),Z4744⟩,⟨⟨(R u32 Z1221 32),(R (R Z6763 u68 68) u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2176,(R (R Z7483 u55 55) u119 119),Z2176,Z2176⟩,(R Z3130 u57 57),Z4948⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5194,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1556 96),(R Z6908 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7792 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3505⟩,⟨⟨Z628,Z5549,Z628,Z628⟩,⟨Z1815,(R Z7188 u74 74),Z1815,Z1815⟩,Z2645,Z3826⟩,⟨⟨(R Z988 u81 81),(R (R Z6587 u55 55) u119 119),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2024 u119 119),Z7311,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 (R u89 Z2937 89) 113),Z4785⟩,⟨⟨(R u89 (R Z1304 u81 81) 89),(R Z6787 u68 68),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2217,Z7603,Z2217,Z2217⟩,Z3179,Z5001⟩⟩,⟨⟨⟨Z377,Z5256,Z377,Z377⟩,⟨(R u96 Z1600 96),(R (R (R Z6978 u55 55) u85 85) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z7845 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3616⟩,⟨⟨Z694,Z5686,Z694,Z694⟩,⟨(R Z1867 u68 68),(R (R (R Z7211 u55 55) u74 74) u119 119),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2677 u114 114),Z3875⟩,⟨⟨(R Z1041 u68 68),(R Z6723 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u112 Z2067 112),(R (R Z7366 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3018,Z4864⟩,⟨⟨(R u89 Z1388 89),(R (R (R Z6814 u55 55) u68 68) u119 119),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2243 48),(R Z7652 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3235 u55 55),Z5052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5065,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u89 Z1399 89),(R (R Z6821 u68 68) u85 85),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2260 48),(R Z7658 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3259 u119 119)⟩,⟨⟨Z395,Z5275,Z395,Z395⟩,⟨(R u96 Z1605 96),(R (R Z6997 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2428 112),Z3644⟩,⟨⟨Z721,Z5703,Z721,Z721⟩,⟨Z1873,(R Z7221 u74 74),Z1873,Z1873⟩,(R u49 Z2687 49),Z3880⟩,⟨⟨Z1095,(R Z6728 u68 68),Z1095,Z1095⟩,⟨(R u112 Z2076 112),Z7376,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3030,Z4883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5111,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1450 96),(R Z6848 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,Z7742,Z2313,Z2313⟩,Z3337⟩,⟨⟨Z512,Z5361,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7050 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2471 48),Z3710⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5841,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1951,(R Z7251 u74 74),Z1951,Z1951⟩,(R Z2759 u50 50),Z4568⟩,⟨⟨Z1159,(R (R Z6750 u68 68) u74 74),Z1159,Z1159⟩,⟨Z2140,Z7447,Z2140,Z2140⟩,Z3061,Z4921⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5170,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1516 u85 85),(R Z6871 u68 68),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2341,(R (R Z7765 u55 55) u119 119),Z2341,Z2341⟩,Z3447⟩,⟨⟨Z564,Z5407,Z564,Z564⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7159 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2515 113),Z3767⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z6218 u55 55) u74 74) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R (R (R Z7274 u55 55) u74 74) u119 119),Z1977,Z1977⟩,(R Z2888 u119 119),Z4752⟩,⟨⟨(R u96 Z1241 96),(R Z6772 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2187 u74 74),(R (R Z7527 u55 55) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3145,Z4972⟩⟩,⟨⟨⟨Z310,Z5204,Z310,Z310⟩,⟨(R u96 Z1561 96),(R Z6914 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),Z7802,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3521⟩,⟨⟨Z654,Z5568,Z654,Z654⟩,⟨Z1828,(R Z7196 u74 74),Z1828,Z1828⟩,(R (R Z2652 u50 50) u51 51),Z3842⟩,⟨⟨Z1005,(R (R Z6660 u55 55) u119 119),Z1005,Z1005⟩,⟨(R u48 Z2035 48),Z7330,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2970 u50 50) u57 57),Z4797⟩,⟨⟨(R u89 Z1337 89),(R Z6796 u68 68),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2229,Z7616,Z2229,Z2229⟩,Z3190,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5071,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1403,(R (R (R (R Z6825 u55 55) u68 68) u85 85) u119 119),Z1403,Z1403⟩,⟨(R u112 Z2275 112),(R Z7662 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5294,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1624,(R (R Z7012 u55 55) u119 119),Z1624,Z1624⟩,(R u112 Z2432 112),Z3660⟩,⟨⟨Z748,Z5766,Z748,Z748⟩,⟨Z1899,(R (R Z7228 u74 74) u85 85),Z1899,Z1899⟩,(R u49 Z2700 49),Z3885⟩,⟨⟨Z1105,(R Z6734 u68 68),Z1105,Z1105⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7393 u55 55) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3034,Z4892⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5132,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u96 Z1457 96),(R Z6855 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,Z7746,Z2326,Z2326⟩,Z3378⟩,⟨⟨Z531,Z5380,Z531,Z531⟩,⟨Z1712,Z7058,Z1712,Z1712⟩,(R u112 Z2476 112),Z3716⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5851,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1957,(R Z7255 u74 74),Z1957,Z1957⟩,(R Z2781 u114 114),Z4692⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6756 u68 68) u74 74),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2146,Z7452,Z2146,Z2146⟩,Z3092,Z4930⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5177,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u32 Z1533 32),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,(R (R Z7772 u55 55) u119 119),Z2345,Z2345⟩,Z3460⟩,⟨⟨Z591,Z5452,Z591,Z591⟩,⟨Z1799,(R Z7175 u74 74),Z1799,Z1799⟩,(R u113 Z2604 113),Z3774⟩,⟨⟨Z968,(R (R Z6333 u55 55) u119 119),Z968,Z968⟩,⟨(R Z2001 u55 55),(R (R (R Z7283 u55 55) u74 74) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u113 Z2924 113),Z4761⟩,⟨⟨(R u96 Z1247 96),(R Z6779 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2193,(R (R Z7553 u55 55) u119 119),Z2193,Z2193⟩,Z3153,Z4986⟩⟩,⟨⟨⟨Z344,Z5228,Z344,Z344⟩,⟨(R u32 Z1577 32),(R (R Z6942 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R (R Z7812 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3572⟩,⟨⟨Z665,Z5576,Z665,Z665⟩,⟨Z1846,(R Z7201 u74 74),Z1846,Z1846⟩,Z2664,Z3861⟩,⟨⟨Z1017,(R (R Z6714 u68 68) u74 74),Z1017,Z1017⟩,⟨(R u48 Z2047 48),(R (R (R Z7339 u55 55) u85 85) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2991,Z4824⟩,⟨⟨Z1348,(R (R (R Z6802 u55 55) u68 68) u119 119),Z1348,Z1348⟩,⟨Z2236,(R Z7644 u85 85),Z2236,Z2236⟩,Z3205,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5081,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1419 32),(R Z6840 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7666 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5309,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1642 32),(R (R Z7032 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2436 112),Z3668⟩,⟨⟨Z765,Z5777,Z765,Z765⟩,⟨Z1919,(R (R Z7232 u74 74) u85 85),Z1919,Z1919⟩,(R (R Z2731 u85 85) u119 119),Z4084⟩,⟨⟨Z1138,(R Z6741 u68 68),Z1138,Z1138⟩,⟨Z2113,Z7418,Z2113,Z2113⟩,Z3047,Z4907⟩⟩,⟨⟨⟨Z159,Z5149,Z159,Z159⟩,⟨(R Z1489 u25 25),(R Z6861 u68 68),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2332,Z7751,Z2332,Z2332⟩,Z3399⟩,⟨⟨Z547,Z5395,Z547,Z547⟩,⟨(R Z1759 u114 114),Z7100,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u112 Z2483 112),Z3758⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5871,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1963,(R (R (R Z7261 u55 55) u74 74) u119 119),Z1963,Z1963⟩,(R Z2786 u114 114),Z4739⟩,⟨⟨(R u32 Z1210 32),(R (R (R (R Z6760 u55 55) u68 68) u74 74) u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2164,(R (R Z7457 u55 55) u119 119),Z2164,Z2164⟩,Z3104,Z4936⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5188,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1547 96),(R Z6904 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z7781,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3488⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5525,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1812,(R Z7182 u74 74),Z1812,Z1812⟩,(R u113 Z2617 113),Z3810⟩,⟨⟨(R Z984 u81 81),(R (R Z6556 u55 55) u119 119),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2016,(R Z7295 u85 85),Z2016,Z2016⟩,(R u113 Z2933 113),Z4768⟩,⟨⟨(R u89 Z1286 89),(R Z6784 u68 68),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2205,Z7596,Z2205,Z2205⟩,Z3157,Z4996⟩⟩,⟨⟨⟨Z351,Z5248,Z351,Z351⟩,⟨(R u32 Z1581 32),(R Z6972 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,(R (R Z7823 u55 55) u119 119),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z669,Z5666,Z669,Z669⟩,⟨Z1858,(R Z7206 u74 74),Z1858,Z1858⟩,Z2674,Z3870⟩,⟨⟨(R Z1036 u68 68),(R Z6718 u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u112 Z2061 112),Z7357,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2997 u114 114),Z4860⟩,⟨⟨Z1380,(R Z6810 u68 68),Z1380,Z1380⟩,⟨Z2240,(R Z7649 u85 85),Z2240,Z2240⟩,Z3210,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5096,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1440 96),(R (R (R Z6844 u55 55) u68 68) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R (R (R Z7684 u55 55) u85 85) u119 119),Z2295,Z2295⟩,Z3320⟩,⟨⟨(R u2 Z474 2),Z5338,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1648 96),(R Z7045 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2460 48),Z3703⟩,⟨⟨Z773,Z5826,Z773,Z773⟩,⟨Z1924,(R (R Z7236 u74 74) u85 85),Z1924,Z1924⟩,Z2754,Z4232⟩,⟨⟨(R Z1142 u85 85),(R Z6746 u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2133,(R Z7431 u85 85),Z2133,Z2133⟩,Z3051,Z4915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5155,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1504 89),(R Z6866 u68 68),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2337,(R (R Z7759 u55 55) u119 119),Z2337,Z2337⟩,Z3432⟩,⟨⟨Z560,Z5401,Z560,Z560⟩,⟨Z1765,(R Z7117 u85 85),Z1765,Z1765⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3762⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6085 u55 55) u119 119),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1969,(R (R (R Z7268 u55 55) u74 74) u119 119),Z1969,Z1969⟩,(R Z2865 u55 55),Z4745⟩,⟨⟨(R u96 Z1229 96),(R Z6766 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2179,(R (R Z7484 u55 55) u119 119),Z2179,Z2179⟩,(R Z3131 u57 57),Z4950⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5196,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1557 96),(R Z6909 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z7793 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3506⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5559,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1817,(R Z7189 u74 74),Z1817,Z1817⟩,Z2647,Z3827⟩,⟨⟨Z989,(R (R Z6588 u55 55) u119 119),Z989,Z989⟩,⟨Z2025,Z7322,Z2025,Z2025⟩,(R u113 (R u89 Z2939 89) 113),Z4789⟩,⟨⟨(R u89 (R Z1305 u81 81) 89),(R (R (R Z6789 u55 55) u68 68) u119 119),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2223,Z7606,Z2223,Z2223⟩,Z3181,Z5014⟩⟩,⟨⟨⟨Z378,Z5257,Z378,Z378⟩,⟨(R u96 Z1601 96),(R Z6979 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R (R Z7850 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩,⟨⟨Z697,Z5687,Z697,Z697⟩,⟨(R Z1868 u68 68),(R Z7217 u74 74),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R Z2678 u114 114),Z3876⟩,⟨⟨Z1044,(R Z6724 u68 68),Z1044,Z1044⟩,⟨(R u112 Z2070 112),Z7367,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3020 u51 51) u57 57),Z4866⟩,⟨⟨(R u89 Z1390 89),(R Z6815 u68 68),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2247 48),(R Z7653 u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3236 u55 55),Z5053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19968 ok19968)
