import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28606 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 981901280086278228) (lf 9002902928456405270596) (lf 1138821)) (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 17247289364) (lf 5436465225) (lf 5436465225)) (node (lf 16712130805) (lf 9224254817156718952456) (lf 16712130805) (lf 16712130805))) (node (node (lf 112711552835717) (lf 8855364976076177129488) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639541) (lf 7896026217641687826484) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1157560354500165658) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 9002902898769591320590) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 7822131141761518780444) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325179) (lf 9372080998813587701818) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 1071964474259128388) (lf 8523603999) (lf 8523603999)) (node (lf 3326259) (lf 7453367393773962166294) (lf 3326259) (lf 3326259))) (node (node (lf 103364831715468) (lf 7527046288075924013086) (lf 103364831715468) (lf 103364831715468)) (node (lf 14564270277) (lf 1157540562082611208) (lf 14564270277) (lf 14564270277)) (node (lf 1080995317913600174) (lf 639585916695986184) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3252619) (lf 137447141097510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581641) (lf 6715317483540607893520) (lf 1098989367538319434) (lf 581641)) (node (lf 3288719401) (lf 7600977387255553949740) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 141303753916436) (lf 16174948497) (lf 16174948497)) (node (lf 139105067163835) (lf 1098953083654602760) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 113809185431691) (lf 7895909108658213191704) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638576115739) (lf 9372080995515052818484) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384969) (lf 10805411878) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 111055640772628) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 7600842270470639566876) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 9372081008709192351820) (lf 2105535) (lf 2105535)) (node (lf 1990851) (lf 1098987171535028294) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 1125982378402873366) (lf 3211591) (lf 3211591))) (node (node (lf 105014032031887) (lf 7822230222052832739358) (lf 105014032031887) (lf 105014032031887)) (node (lf 129207314800843) (lf 141296639721484) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 74774038609928) (lf 16846348531) (lf 16846348531)) (node (lf 3416479) (lf 1126007667169984550) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001391241) (lf 9150296708473952649232) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855234388183685070992) (lf 9372026947921477763116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206034056095482002) (lf 1157533965952270358) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672121417788) (lf 7305793435686459179020) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44533509398537) (lf 6862999526919656341528) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 115459526115370) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 7231817313704694988822) (lf 3473693) (lf 3473693))) (node (node (lf 1270046982769180699) (lf 7822257242551085383708) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1157559258746617938) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 882790193923702810) (lf 3277139) (lf 3277139))) (node (node (lf 12148088965) (lf 9297996769550045495326) (lf 12148088965) (lf 12148088965)) (node (lf 114912724082885) (lf 1157562552583929868) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664330421) (lf 7305604282303086018568) (lf 139104664330421) (lf 139104664330421)) (node (lf 981891930814890000) (lf 1098993765584617510) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 24740957921293) (lf 9371729694952907980816) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 8855355985369596788782) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154714497220) (lf 141297579278362) (lf 134154714497220) (lf 134154714497220)) (node (lf 140204310388927) (lf 1098956382188912654) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 9298122867041077215256) (lf 14161240211) (lf 14161240211)) (node (lf 16980091053) (lf 9298086856935755857978) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 141301337702450) (lf 6241869901) (lf 6241869901)) (node (lf 3522857) (lf 1125982378402299926) (lf 3522857) (lf 3522857))) (node (node (lf 8043618172539944263826) (lf 8043735265026314502172) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1468220762757857351) (lf 141304022384673) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129856700463) (lf 1157562559697469558) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473761) (lf 9076689881661633511450) (lf 3473761) (lf 3473761))) (node (node (lf 1515689) (lf 8855401012569777553438) (lf 1515689) (lf 1515689)) (node (lf 114912858300615) (lf 1157533965415399438) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 882780298319052808) (lf 140204444672183) (lf 140204444672183)) (node (lf 954870334929666092) (lf 111057922768938) (lf 954870334929666092) (lf 954870334929666092))))) (node (node (node (node (lf 1597579) (lf 5756068777307456864272) (lf 9224281871739832057924) (lf 1597579)) (node (lf 61026049810471) (lf 9297942734051098345516) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 17247387668) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812229816) (lf 8781541966586139164680) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046280383705464964) (lf 8855419019271705673744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 7822257255745224917044) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270018969750) (lf 17247322150) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3514795) (lf 9224281842053018107918) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 9150296715071022415900) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 9298086866831360507980) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1107993271278157892) (lf 761945) (lf 761945)) (node (lf 3522871) (lf 9076680872263355498518) (lf 3522871) (lf 3522871))) (node (node (lf 52228882915351) (lf 9297933719155262193694) (lf 52228882915351) (lf 52228882915351)) (node (lf 7969930299079227113608) (lf 1157559253780561928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856946257) (lf 639585921125171208) (lf 62129856946257) (lf 62129856946257)) (node (lf 3449251) (lf 7248166950) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319511) (lf 7822122127965194256400) (lf 319511) (lf 319511)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 1157509776696098838) (lf 185823237144659) (lf 185823237144659)) (node (lf 9372081034555501002938) (lf 9224443968341068857352) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 113810124955787) (lf 6641539518842936737816) (lf 113810124955787) (lf 113810124955787)) (node (lf 67623924949035) (lf 9297996782744185028662) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 141303216980006) (lf 14564368537) (lf 14564368537)) (node (lf 3408153) (lf 135247849373716) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210760) (lf 7379508363183486566428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105533) (lf 9371927887421373104206) (lf 2105533) (lf 2105533)) (node (lf 958533) (lf 945866983227408458) (lf 958533) (lf 958533)) (node (lf 3195211) (lf 9224470997635414523926) (lf 3195211) (lf 3195211))) (node (node (lf 855771900802154638) (lf 8043600158137004769310) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8634058123378647646346) (lf 882794047046451212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389599349) (lf 1125974681820758024) (lf 8389599349) (lf 8389599349)) (node (lf 3539325) (lf 1071965570347876390) (lf 3539325) (lf 3539325)))) (node (node (node (lf 756688309946753156) (lf 6641602564839673528336) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1482805) (lf 7600878309163263246382) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1157540563022135318) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754468896956) (lf 78072573493262) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 82209907429036952849072136) (lf 7896026202248525037592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 9372026953419035902006) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357895706) (lf 141303216980010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408159) (lf 8781343815899115896854) (lf 3408159) (lf 3408159))) (node (node (lf 102815008792731) (lf 9150422815860589019164) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459212463857270853) (lf 9298239996915272777818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7584194605) (lf 141303216980076) (lf 7584194605) (lf 7584194605)) (node (lf 3424597) (lf 945840589646479386) (lf 3424597) (lf 3424597))) (node (node (lf 12080971908) (lf 7822338308443889827870) (lf 12080971908) (lf 12080971908)) (node (lf 936861435992506508) (lf 1157507577135939598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1135041812513849524) (lf 9224065665972369047560) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 878288799225069596) (lf 134148204101670) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 1207006483456327693) (lf 7527109330774125920272) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 135802505322647) (lf 9298086850338686091310) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254355) (lf 891801247240732698) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153061708850118846) (lf 891790796242894862) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 46732801155093) (lf 9298275989428408090648) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 134151224066098) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 1071939182068580374) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 117661167575234) (lf 141296371138568) (lf 117661167575234) (lf 117661167575234)) (node (lf 140203907735787) (lf 5682227753418909384712) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178861) (lf 1098962979259252762) (lf 3178861) (lf 3178861))) (node (node (lf 163831125213227) (lf 9298140884738121613342) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912858267791) (lf 141296774512654) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310192311) (lf 1107960283043020808) (lf 140204310192311) (lf 140204310192311)) (node (lf 927848737836482614) (lf 1098986069003108402) (lf 927848737836482614) (lf 927848737836482614))))) (node (node (node (node (lf 1122437) (lf 7600743184681767469072) (lf 909835983628353606) (lf 1122437)) (node (lf 131404458745999) (lf 9371765739143089799212) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 141300532297748) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 909801898767892488) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1171471) (lf 9298275985030361579536) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 7822338320538517733428) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 141300398063654) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 9003083042754686468110) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 8043537106642709839900) (lf 118209782145171) (lf 118209782145171)) (node (lf 516145) (lf 9298113888429124780108) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 909835987185123398) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 8781541974282720559126) (lf 3408193) (lf 3408193))) (node (node (lf 34636696838159) (lf 7600842271570151194654) (lf 34636696838159) (lf 34636696838159)) (node (lf 181425459003467) (lf 1157503178955145228) (lf 181425459003467) (lf 181425459003467)) (node (lf 13577380161132188794928) (lf 9224011622776840503304) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3187075) (lf 137447141163046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677860873) (lf 9297861653864642740240) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 8855364991469339918380) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 141297310810134) (lf 118211795902611) (lf 118211795902611)) (node (lf 2072701) (lf 76968364245004) (lf 2072701) (lf 2072701))) (node (node (lf 927828394321764490) (lf 8855148807692109463576) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001394393243) (lf 8855355989767643299894) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 141304022384678) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 111057922768916) (lf 3522841) (lf 3522841))) (node (node (lf 972878685320454294) (lf 6863008536317934354460) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1450145) (lf 9372062995410194464846) (lf 1450145) (lf 1450145)) (node (lf 16711753897) (lf 1157559258209747018) (lf 16711753897) (lf 16711753897)) (node (lf 3342667) (lf 891797393312628762) (lf 3342667) (lf 3342667))) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 59928551710789) (lf 1157540562351046668) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 7305586267904576503816) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441023) (lf 945866977925742630) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900812294652559497) (lf 7822194185559232315408) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443187381) (lf 9371765740242601426990) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1157555956185153558) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975227999) (lf 693632415188598798) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 114908697059469) (lf 8043618169236979400728) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 8043681238323460374586) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 137449758998570) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522847) (lf 882787994900414486) (lf 3522847) (lf 3522847))) (node (node (lf 102814874558603) (lf 7822338307344378200092) (lf 102814874558603) (lf 102814874558603)) (node (lf 117111747289221) (lf 9372063014101892137072) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389501005) (lf 141304022384748) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 8781532969282489057306) (lf 3359067) (lf 3359067))) (node (node (lf 1384489) (lf 9371864810638310735902) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 88520215805966) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 891787497707978760) (lf 69827109511223) (lf 69827109511223)) (node (lf 878304192522305566) (lf 1126030756914511910) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 112709673787531) (lf 9297996761853464100880) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252279746710) (lf 9298140893534214635566) (lf 135252279746710) (lf 135252279746710)) (node (lf 65426781003799) (lf 945844442769276954) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056889) (lf 7305793436785970806798) (lf 1056889) (lf 1056889))) (node (node (lf 1243039680132513813) (lf 6346391615862070296604) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 141304022384690) (lf 6376087639) (lf 6376087639)) (node (lf 3391789) (lf 891795194289471510) (lf 3391789) (lf 3391789))) (node (node (lf 33537051025421) (lf 9372026939125384740892) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912455614661) (lf 1157509775756574728) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735727) (lf 7305541231908302716936) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375473) (lf 107756703268902) (lf 3375473) (lf 3375473))) (node (node (lf 59926672416811) (lf 9372026940224896368670) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 1107974028549603342) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144050661371592886) (lf 74774038855688) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 981891933633462330) (lf 108858899480626) (lf 981891933633462330) (lf 981891933633462330))))) (node (node (node (node (lf 1613957) (lf 5829873768000938803216) (lf 1071965570348187718) (lf 1613957)) (node (lf 1071961176731410574) (lf 8855274919476792344620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948557) (lf 10805411860) (lf 16174948557) (lf 16174948557)) (node (lf 1702429936633724986) (lf 9224281838754483224584) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 43432789811215) (lf 6641530511643681980440) (lf 43432789811215) (lf 43432789811215)) (node (lf 1531963) (lf 8855392017465150701620) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 141300800765990) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 2818883604) (lf 3440913) (lf 3440913))) (node (node (lf 963870386017198226) (lf 9371720694350722990108) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 9150666036628746534988) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 108862456561734) (lf 1712289) (lf 1712289)) (node (lf 3522881) (lf 8781559988681230073878) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550798350) (lf 9297942726354516951070) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113813212455051) (lf 1157507577001721868) (lf 113813212455051) (lf 113813212455051)) (node (lf 1153054011731607728) (lf 74769609424904) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3309947) (lf 107759387836454) (lf 3309947) (lf 3309947)))) (node (node (node (lf 84122371432581) (lf 6862900443329807499280) (lf 84122371432581) (lf 84122371432581)) (node (lf 16174686381) (lf 8855419034664868462636) (lf 16174686381) (lf 16174686381)) (node (lf 133605361344659) (lf 141297310908438) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329366109) (lf 882782497342275596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 8043555118842196099096) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 9150512902146787754038) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909905947) (lf 141300398063658) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 1099009158747635732) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 9372081013107238862932) (lf 1614019) (lf 1614019)) (node (lf 16644636840) (lf 141301337915474) (lf 16644636840) (lf 16644636840)) (node (lf 3359055) (lf 1071941381091803162) (lf 3359055) (lf 3359055))) (node (node (lf 1319065) (lf 7896044219945569435678) (lf 1319065) (lf 1319065)) (node (lf 44535388872717) (lf 1098966829160628236) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 9224047651573859532808) (lf 139104664576181) (lf 139104664576181)) (node (lf 878288798419763216) (lf 1107996566926999590) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 10403045515) (lf 9371720687753653223440) (lf 10403045515) (lf 10403045515)) (node (lf 65424767508531) (lf 8855274920576303972398) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098997070630109380) (lf 1157560354231730198) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 115457138711704186097745982) (lf 909805195020779534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7674638256168252850312) (lf 9298077831044803428376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058221) (lf 9298077849736501100602) (lf 12685058221) (lf 12685058221)) (node (lf 137453652033690) (lf 108862456250418) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375401) (lf 82470620151830) (lf 3375401) (lf 3375401))) (node (node (lf 102815008776331) (lf 9298077833243826683932) (lf 102815008776331) (lf 102815008776331)) (node (lf 954875284410613892) (lf 10805583892) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13429788193594314162220) (lf 1157562559160598638) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3318163) (lf 7748524308352129875994) (lf 3318163) (lf 3318163))) (node (node (lf 1333096279248805896) (lf 9298086841542593069086) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 61028197523471) (lf 141296773971982) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 1071931485487153160) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 1080971123556745246) (lf 1071964470836232234) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 95118293082253) (lf 8043699229632225706000) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 9298276001523035996206) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1071945232335880218) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105593) (lf 9002893891570336563214) (lf 2105593) (lf 2105593))) (node (node (lf 47830836387863) (lf 6862900449926877265948) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341855) (lf 9298239979323086733370) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 945863684692525124) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 1098960780235522070) (lf 3195187) (lf 3195187))) (node (node (lf 85837127663781805736230924) (lf 7895963155152276619294) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027399367) (lf 88519813251080) (lf 14027399367) (lf 14027399367)) (node (lf 131407411798191) (lf 9224002615577585745928) (lf 131407411798191) (lf 131407411798191)) (node (lf 3482023) (lf 7248101414) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865974057410572) (lf 8043618178033072422952) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1071971074416656526) (lf 141297310679060) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 66528440393785) (lf 882780301003620360) (lf 66528440393785) (lf 66528440393785)) (node (lf 963883583041880142) (lf 1071972167417741362) (lf 963883583041880142) (lf 963883583041880142)))))) (node (node (node (node (node (lf 1204357) (lf 1117009268907638868) (lf 9076689904751377694788) (lf 1204357)) (node (lf 61026184060971) (lf 7527055302971760164908) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965263) (lf 10804871188) (lf 7583965263) (lf 7583965263)) (node (lf 136905775554777) (lf 7453376393276635529224) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 112711552966797) (lf 9298086833846011674640) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 8855256909476329340980) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 1125988427864424474) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3416479) (lf 9076689875064563744782) (lf 3416479) (lf 3416479))) (node (node (lf 100615582834835) (lf 7895918118056491204636) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 1157555959272161348) (lf 778333) (lf 778333)) (node (lf 3391797) (lf 882787997585014806) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 7600833264370896437278) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 141296371859464) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788145326) (lf 7231763262812585050120) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3375481) (lf 107756703334438) (lf 3375481) (lf 3375481)))) (node (node (node (lf 188431) (lf 6862891436130552741904) (lf 9224444004624952574026) (lf 188431)) (node (lf 3288719377) (lf 7822338316140471222316) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 137449758998548) (lf 1728595) (lf 1728595)) (node (lf 138004481663163) (lf 1107960283043561480) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 113810124972175) (lf 8043483061248158040088) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624193450035) (lf 7600896327959819272246) (lf 67624193450035) (lf 67624193450035)) (node (lf 16711885015) (lf 8657928230) (lf 16711885015) (lf 16711885015)) (node (lf 3227925) (lf 115454224154644) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 8043564128240474112028) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548473) (lf 9150548944137946316878) (lf 1548473) (lf 1548473)) (node (lf 16242262210) (lf 1157559257941311558) (lf 16242262210) (lf 16242262210)) (node (lf 3424585) (lf 9003083047152732979222) (lf 3424585) (lf 3424585))) (node (node (lf 105014031999119) (lf 8043591150937750011934) (lf 105014031999119) (lf 105014031999119)) (node (lf 8634058124478226456770) (lf 88520081621004) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 1071931485487005704) (lf 16577880275) (lf 16577880275)) (node (lf 3441021) (lf 909835981346619430) (lf 3441021) (lf 3441021)))) (node (node (node (lf 110511187435657) (lf 9297870661063897497616) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 9298276000423524368428) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 909815645481811990) (lf 1744981) (lf 1744981)) (node (lf 114852675792886373586534460) (lf 9003083041655174840332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82208726765350394861289480) (lf 7527082313574408159256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124077) (lf 9371909859828724056118) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 141301337702442) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490077) (lf 7305604289999667413014) (lf 3490077) (lf 3490077))) (node (node (lf 1270064576834273307) (lf 7896044218846057807900) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 46734412161093) (lf 9298276023513268551766) (lf 46734412161093) (lf 46734412161093)) (node (lf 137454927306954) (lf 1157560358258262098) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293523) (lf 84669643440154) (lf 3293523) (lf 3293523))) (node (node (lf 12148121733) (lf 9371783745845017919518) (lf 12148121733) (lf 12148121733)) (node (lf 112713566560397) (lf 88520215658510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135043461982863572) (lf 7453178234893030866952) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 927848735823216664) (lf 1108000964973576230) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 42333143965709) (lf 7822230214356251344912) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 8043708253324154880046) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915848388) (lf 88521021210650) (lf 134154915848388) (lf 134154915848388)) (node (lf 1153061709118619886) (lf 1107963581577871374) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 115459056910483) (lf 9371909843336049639448) (lf 115459056910483) (lf 115459056910483)) (node (lf 16980091037) (lf 9371873833230728282170) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 10805411890) (lf 8389369947) (lf 8389369947)) (node (lf 3162411) (lf 82466727870486) (lf 3162411) (lf 3162411))) (node (node (lf 8043618172539944263818) (lf 9371900838335818137628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 118211393167559) (lf 137449759055994) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826438094895) (lf 5239505895649074839560) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 9224263834251578359834) (lf 3490145) (lf 3490145))) (node (node (lf 1384585) (lf 9298122870339612098590) (lf 1384585) (lf 1384585)) (node (lf 131405666967755) (lf 909815644944941070) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905775308983) (lf 891787497708011528) (lf 136905775308983) (lf 136905775308983)) (node (lf 927848737299611694) (lf 891820483057057842) (lf 927848737299611694) (lf 927848737299611694))))) (node (node (node (node (lf 1597587) (lf 6346364587667236257808) (lf 8781596042767016542276) (lf 1597587)) (node (lf 61026049810447) (lf 9371729710346070769708) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416017) (lf 107762944606228) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 7527046286980976582794) (lf 9371927853336512643088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639129) (lf 7896044232040197341236) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 10804936742) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 8781596013080202592270) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 9297870667660967264284) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325167) (lf 7896161338824648720460) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 1157560357318737988) (lf 1056857) (lf 1056857)) (node (lf 3359035) (lf 9224254824853300346902) (lf 3359035) (lf 3359035))) (node (node (lf 34636696870927) (lf 9371720695450234617886) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 1125988426656464904) (lf 1663051) (lf 1663051)) (node (lf 62129856946225) (lf 8781289765007005958152) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473785) (lf 130849266090022) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581655) (lf 7895909104260166680592) (lf 581655) (lf 581655)) (node (lf 3288670225) (lf 9150503889449974857772) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 82465922490390) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372081034554964132026) (lf 9224470989938833129480) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 113811198697611) (lf 6862900447727854010392) (lf 113811198697611) (lf 113811198697611)) (node (lf 67623924949019) (lf 9371783759039157452854) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 134151224066086) (lf 16711885001) (lf 16711885001)) (node (lf 3424537) (lf 137447141064724) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252200188107194376) (lf 7822230220953321111580) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 16712081609) (lf 141300801044554) (lf 16712081609) (lf 16712081609)) (node (lf 3244363) (lf 84665214222362) (lf 3244363) (lf 3244363))) (node (node (lf 1318945) (lf 8855256897381701435422) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1157532865769537548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 675614713446580232) (lf 68727597867093) (lf 68727597867093)) (node (lf 3359103) (lf 1098987168514752550) (lf 3359103) (lf 3359103)))) (node (node (node (lf 900803498022609028) (lf 6862963493724590800912) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64324987412501) (lf 7896026214343152943150) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 88520753250326) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 675618011981463566) (lf 2089087) (lf 2089087))) (node (node (lf 82209907429036952849055752) (lf 9297978751853001097240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 9298276005921082507318) (lf 8389107765) (lf 8389107765)) (node (lf 104576584816600607743361050) (lf 134151224066090) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440927) (lf 9224065673668950442006) (lf 3440927) (lf 3440927))) (node (node (lf 120407194837147) (lf 9297996768450533867548) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727060930637) (lf 141303619682412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 7305793443383040573466) (lf 3359063) (lf 3359063))) (node (node (lf 12081004676) (lf 8043699237328807100446) (lf 12081004676) (lf 12081004676)) (node (lf 114362968260748) (lf 725164211931660302) (lf 114362968260748) (lf 114362968260748)) (node (lf 1135043461982617780) (lf 74769609572360) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 878304192388087836) (lf 135247849947174) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 1207006484530069517) (lf 7600896307069098344464) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 104465954168982) (lf 9371873826633658515502) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106587159) (lf 1157533966220705818) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105473) (lf 882783596854001678) (lf 2105473) (lf 2105473))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 9298122885732774887482) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 141303619682354) (lf 8389369933) (lf 8389369933)) (node (lf 3309867) (lf 1098960780235456534) (lf 3309867) (lf 3309867))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661570228418) (lf 725162012505718792) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507192090831) (lf 630578717172793352) (lf 132507192090831) (lf 132507192090831)) (node (lf 3285391) (lf 1125984577426128922) (lf 3285391) (lf 3285391))) (node (node (lf 163831125229611) (lf 9371927861033094037534) (lf 163831125229611) (lf 163831125229611)) (node (lf 131405666967695) (lf 1071945231530573838) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144050661371822294) (lf 1125974681820938248) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 963877534855512118) (lf 1107993268392067122) (lf 963877534855512118) (lf 963877534855512118))))) (node (node (node (node (lf 13221568645) (lf 7822104113566684741648) (lf 8781596043866528170054) (lf 13221568645)) (node (lf 104465417232526) (lf 7379535393577343860780) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 111061479538708) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 8781559980984648679432) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 2080514063) (lf 9372080975723843518480) (lf 2080514063) (lf 2080514063)) (node (lf 12416524441) (lf 9298077846437966217268) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 108862456250406) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 82465922400276) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 7527046286976412385308) (lf 118209782210711) (lf 118209782210711)) (node (lf 499761) (lf 8855419052257054507084) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 1157536168196784198) (lf 2105561) (lf 2105561)) (node (lf 3440961) (lf 9002902903167637831702) (lf 3440961) (lf 3440961))) (node (node (lf 86440483642843358226989070) (lf 8043564129339985739806) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 181425459019851) (lf 88520081440780) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175194321) (lf 675614712372822024) (lf 16175194321) (lf 16175194321)) (node (lf 3219847) (lf 891820483057057830) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 9371648630159615164432) (lf 4899086345) (lf 4899086345)) (node (lf 11879702697) (lf 9371873825534146887724) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 88520752709654) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732084845) (lf 675616912469835788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 927837190414786698) (lf 9297870665461944008728) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001528610971) (lf 9298077847537477845046) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 10804936746) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162395) (lf 130849266565140) (lf 3162395) (lf 3162395))) (node (node (lf 7969822190145161576584) (lf 7527091322972686172188) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105521) (lf 9372081009808703979598) (lf 2105521) (lf 2105521)) (node (lf 16644964552) (lf 1107996569813041226) (lf 16644964552) (lf 16644964552)) (node (lf 3391821) (lf 909811792090546202) (lf 3391821) (lf 3391821))) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 88520082161676) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566517) (lf 7453160220494521352200) (lf 8389566517) (lf 8389566517)) (node (lf 3473791) (lf 111057922768934) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9597722763) (lf 7895981161854204739600) (lf 9597722763) (lf 9597722763)) (node (lf 16443220149) (lf 7527109347266800336942) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771155) (lf 1098966829831716886) (lf 134704738771155) (lf 134704738771155)) (node (lf 115457138711704186634747998) (lf 78068681326606) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 97316511015049) (lf 9371783742546483036184) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107381) (lf 7822338323837052616762) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 141304022384682) (lf 138003407790235) (lf 138003407790235)) (node (lf 3211559) (lf 891795194289373206) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603019) (lf 7896125283639350624284) (lf 120407060603019) (lf 120407060603019)) (node (lf 954875284611965122) (lf 9372081028500401651824) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8389500973) (lf 1157559260625666158) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 9002893898167406329882) (lf 3391835) (lf 3391835))) (node (node (lf 10920724719606218145800) (lf 8043708244528061857822) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556295) (lf 78073982926862) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528440148023) (lf 909801896485896200) (lf 66528440148023) (lf 66528440148023)) (node (lf 927848736225869854) (lf 1126035154961088550) (lf 927848736225869854) (lf 927848736225869854)))) (node (node (node (lf 95118293049483) (lf 9371783738148436525072) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974287310998) (lf 9150666020136072118318) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 1157540563290570778) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056881) (lf 7748515294555805351950) (lf 1056881) (lf 1056881))) (node (node (lf 1237015) (lf 6420178592157042720796) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 9298140900131284402234) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 891820489163980868) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 909809593067388950) (lf 3457325) (lf 3457325))) (node (node (lf 51129237069837) (lf 9372062967922403770396) (lf 51129237069837) (lf 51129237069837)) (node (lf 119310502125765) (lf 88519813152776) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507191861423) (lf 7453115184498247565320) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408241) (lf 108856349114406) (lf 3408241) (lf 3408241))) (node (node (lf 33538124898317) (lf 9298275992726942973982) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 1125988427059118094) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144050111280234678) (lf 7305793433487435923464) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 963880284506996808) (lf 1071965570347876402) (lf 963880284506996808) (lf 963880284506996808))))) (node (node (node (node (lf 122889) (lf 6346382602065745772560) (lf 1107994367904022598) (lf 122889)) (node (lf 130854635823246) (lf 9297996777246626889772) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027432081) (lf 17247862804) (lf 14027432081) (lf 14027432081)) (node (lf 140204713140467) (lf 945830695786921992) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 43433863553039) (lf 6715317487938654404632) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064487979) (lf 9150539922645040398388) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 115459526115366) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 3355754516) (lf 3457297) (lf 3457297))) (node (node (lf 963870386419859607) (lf 6715398554930970476572) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 140751985574048) (lf 141300532609094) (lf 140751985574048) (lf 140751985574048)) (node (lf 3547567) (lf 1071939182069121046) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 9371729702649489375262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129207314784459) (lf 725164211797442572) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 882780298318872584) (lf 16577896691) (lf 16577896691)) (node (lf 3342715) (lf 1071964470836232230) (lf 3342715) (lf 3342715)))) (node (node (node (lf 110510650499205) (lf 7526983229984559317008) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653521) (lf 9298140892434703007788) (lf 11879653521) (lf 11879653521)) (node (lf 8929206034056162730178) (lf 882794047717539862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329366077) (lf 891789696731234316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9346855575561) (lf 8855211858086892765208) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065261210) (lf 9371873831031705026614) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909840411) (lf 108862456250410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 693636808537489430) (lf 3375389) (lf 3375389))) (node (node (lf 50029859676187) (lf 7379535384781250838556) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630403) (lf 9298140915524447191126) (lf 1630403) (lf 1630403)) (node (lf 136355549610152) (lf 1071972170840522834) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457359) (lf 1098962979258679322) (lf 3457359) (lf 3457359))) (node (node (lf 1319057) (lf 8043618172535514284062) (lf 1319057) (lf 1319057)) (node (lf 59928551661581) (lf 1107974028415385612) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 693629111956094984) (lf 139104933028053) (lf 139104933028053)) (node (lf 878304191582781456) (lf 1126010965704917030) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 13624270987) (lf 7527055287578597376016) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680295) (lf 9297996778346138517550) (lf 34638307680295) (lf 34638307680295)) (node (lf 118761551708356) (lf 1125988427595989014) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204578889967) (lf 945833992576614414) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7674638256168252833928) (lf 9371864807339775852568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685058205) (lf 9371864826031473524794) (lf 12685058205) (lf 12685058205)) (node (lf 137453651968154) (lf 141300532297778) (lf 137453651968154) (lf 137453651968154)) (node (lf 3424553) (lf 1071939182068547606) (lf 3424553) (lf 3424553))) (node (node (lf 120407194820747) (lf 9371864809538799108124) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630279) (lf 88521021857818) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1157560360539963508) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 891797395863027738) (lf 3375457) (lf 3375457))) (node (node (lf 11879653513) (lf 9371873817837565493278) (lf 11879653513) (lf 11879653513)) (node (lf 100948774286038799349235726) (lf 88520215904270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1684415537855774774) (lf 1098953083654029320) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 1135014319085289502) (lf 1126007667169984554) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 112711552868493) (lf 9298077826646756917264) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 9372062977818008420398) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157555956453589018) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105585) (lf 7748524301755060109326) (lf 2105585) (lf 2105585))) (node (node (lf 47832447000599) (lf 7379409283991684235292) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 1157540566109143108) (lf 6376054815) (lf 6376054815)) (node (lf 3227955) (lf 1107967979624480790) (lf 3227955) (lf 3227955))) (node (node (lf 87971467575436) (lf 8043537107742221467678) (lf 87971467575436) (lf 87971467575436)) (node (lf 14564270279) (lf 1157532865501102088) (lf 14564270279) (lf 14564270279)) (node (lf 140203773255855) (lf 639585915219591176) (lf 140203773255855) (lf 140203773255855)) (node (lf 3506545) (lf 130849266024486) (lf 3506545) (lf 3506545))) (node (node (lf 11879686285) (lf 7822338313941447966760) (lf 11879686285) (lf 11879686285)) (node (lf 1071971074416623758) (lf 88521021014036) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 113643749955258445950812216) (lf 8781532959386884407304) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 1117005970372755534) (lf 7453376426261984362564) (lf 1117005970372755534) (lf 1117005970372755534)))))) (node (node (node (node (node (lf 1597573) (lf 1144046259834699888) (lf 9224263857341322543172) (lf 1597573)) (node (lf 34637770743847) (lf 7600842279266732589100) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465169) (lf 17247322132) (lf 5436465169) (lf 5436465169)) (node (lf 16712130777) (lf 7748524298456525225992) (lf 16712130777) (lf 16712130777))) (node (node (lf 6346382602072256233604) (lf 8043735258429244735504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8120639529) (lf 9297978767246163886132) (lf 8120639529) (lf 8120639529)) (node (lf 972895731106496662) (lf 1157562553523453978) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3449251) (lf 9224263827654508593166) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 8043492070646436053020) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292319) (lf 9372081006510169096264) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 1098986072023400516) (lf 778329) (lf 778329)) (node (lf 3424565) (lf 8781532967083465801750) (lf 3424565) (lf 3424565))) (node (node (lf 17044242358287) (lf 8043555122140730982430) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399305) (lf 1157555955245629448) (lf 14027399305) (lf 14027399305)) (node (lf 1144045712696787118) (lf 7305550239107557474312) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3408249) (lf 108856349179942) (lf 3408249) (lf 3408249)))) (node (node (node (lf 319503) (lf 7526974222785304559632) (lf 1126030756914511980) (lf 319503)) (node (lf 7583703087) (lf 7896125292435443646508) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 141304022384660) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372081034555501134042) (lf 1125974681821478920) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 113811198713999) (lf 9297861658262689251352) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624193450011) (lf 8043618185729653817398) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384921) (lf 17247862822) (lf 14564384921) (lf 14564384921)) (node (lf 3293461) (lf 7248068628) (lf 3293461) (lf 3293461))) (node (node (lf 48929945346057) (lf 9371729701549977747484) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548465) (lf 9371909873022863589454) (lf 1548465) (lf 1548465)) (node (lf 958573) (lf 1157560357452955718) (lf 958573) (lf 958573)) (node (lf 3539273) (lf 9224443976037650251798) (lf 3539273) (lf 3539273))) (node (node (lf 855771900802187414) (lf 8855247890182446678046) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8043708269824413548682) (lf 141296639754252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 1098953083653881864) (lf 16846315731) (lf 16846315731)) (node (lf 3473789) (lf 945864778902454310) (lf 3473789) (lf 3473789)))) (node (node (node (lf 110512261177481) (lf 9371657637358869921808) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 9372062976718496792620) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 1157536164975558678) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 78067875872782) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 82209907356971112272592904) (lf 7822230218754297856024) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124061) (lf 9298140897932261146678) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 10805411882) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522845) (lf 7453178242589612261398) (lf 3522845) (lf 3522845))) (node (node (lf 1270064576834289691) (lf 8043618171436002656284) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 5167980613) (lf 9372062999808240975958) (lf 5167980613) (lf 5167980613)) (node (lf 8389533805) (lf 1126015366369067090) (lf 8389533805) (lf 8389533805)) (node (lf 3342675) (lf 882790193923768346) (lf 3342675) (lf 3342675))) (node (node (lf 12081004712) (lf 8043681222930297585694) (lf 12081004712) (lf 12081004712)) (node (lf 114912724033677) (lf 141296773791758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135043461982863540) (lf 693629116653715464) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 954870333587488792) (lf 1126015363751493670) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 8855364992568851546158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 141297579343898) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619838) (lf 1125977980355788814) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 29139004497941) (lf 9150666008041444212760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 8043735281518988918842) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 17247862834) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 882787994900447254) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 8043744272225569259548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583378350274) (lf 725156514947497992) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1648379043718479918) (lf 630578715964833800) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3514795) (lf 7748542322750639390746) (lf 3514795) (lf 3514795))) (node (node (lf 32438747504683) (lf 8855419026968287068190) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300559) (lf 945844441963970574) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310421719) (lf 945830694041763848) (lf 140204310421719) (lf 140204310421719)) (node (lf 954870335063883822) (lf 945863679390810162) (lf 954870335063883822) (lf 954870335063883822))))) (node (node (node (node (lf 106662426919044) (lf 6862873421732043227152) (lf 9002956971651933814852) (lf 106662426919044)) (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 141300398063636) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 9076689871766028861448) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7527046286980775231620) (lf 9150666003643397701648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622839) (lf 8043618184630142189620) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 17247387686) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 1098956382189486094) (lf 3383707) (lf 3383707))) (node (node (lf 100615985488019) (lf 9371657643955939688476) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325151) (lf 8043735291414593568844) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 1126007669787672644) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 7748524306153106620438) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 6641611579735509680158) (lf 52228882915343) (lf 52228882915343)) (node (lf 50033081294923) (lf 1157562552315494408) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242032) (lf 9002650693891923230728) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3506553) (lf 134148203626534) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581671) (lf 8043483056850111528976) (lf 581671) (lf 581671)) (node (lf 7583703081) (lf 9298077842039919706156) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 88520752676886) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298289549712696230074) (lf 9224479997138087886856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 113811198828687) (lf 7822131139562495524888) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 7822338321638029361206) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 141303619682342) (lf 14564270233) (lf 14564270233)) (node (lf 3473689) (lf 7248101396) (lf 3473689) (lf 3473689))) (node (node (lf 119307280507017) (lf 8043591149838238384156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 16712081577) (lf 1071967772794011722) (lf 16712081577) (lf 16712081577)) (node (lf 3260747) (lf 84665751093274) (lf 3260747) (lf 3260747))) (node (node (lf 270367) (lf 9297978755151535980574) (lf 270367) (lf 270367)) (node (lf 1679437) (lf 891801246301208588) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 675614713715015688) (lf 68727597867061) (lf 68727597867061)) (node (lf 3383707) (lf 1107994367903711270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294115631236) (lf 7527046280379342618640) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11363716799950966136882) (lf 8855256906177794457646) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102762974726248130400632852) (lf 141297311383574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243729007) (lf 7305586271203111387150) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 79724190736521) (lf 9371765728147973521432) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 9372062982216054931510) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 141303619682346) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473695) (lf 82466190966806) (lf 3473695) (lf 3473695))) (node (node (lf 102814874558611) (lf 9371783744745506291740) (lf 102814874558611) (lf 102814874558611)) (node (lf 112713432342661) (lf 9372081016405773746266) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930605) (lf 141303753916524) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 7453367395972985421850) (lf 3424599) (lf 3424599))) (node (node (lf 30239724216359) (lf 8855355976573503766558) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713499443340) (lf 1157509776159227918) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 74770146443272) (lf 2023543) (lf 2023543)) (node (lf 981891931620196380) (lf 137447141638182) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 1207006484530167821) (lf 7822257235954015617040) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135252682408119) (lf 9150548926545760272430) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 909815645750247450) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056895) (lf 891790796242960398) (lf 1056895) (lf 1056895))) (node (node (lf 1243039678521868309) (lf 9372080980121890029592) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 141303753916466) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 1125982378402332694) (lf 3326251) (lf 3326251))) (node (node (lf 33537051025429) (lf 9298140883638609985564) (lf 33537051025429) (lf 33537051025429)) (node (lf 1646665) (lf 1157507576733286408) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 630578717441228808) (lf 132507192090799) (lf 132507192090799)) (node (lf 3309935) (lf 9003083049351756234778) (lf 3309935) (lf 3309935))) (node (node (lf 1417261) (lf 9150666011339979096094) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 1157555955648282638) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144050661371822262) (lf 882780298319118344) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 1144021519950659638) (lf 1126007667169984562) (lf 1144021519950659638) (lf 1144021519950659638))))) (node (node (node (node (lf 1155205) (lf 8043465042451602014224) (lf 9002956972751445442630) (lf 1155205)) (node (lf 130854635831471) (lf 7527109346167288709164) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448465) (lf 115459526115348) (lf 14027448465) (lf 14027448465)) (node (lf 13946306041455445753914) (lf 9002920909869565952008) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 3154255887) (lf 5829873772398985314328) (lf 3154255887) (lf 3154255887)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 141300532297766) (lf 8120901717) (lf 8120901717)) (node (lf 3375377) (lf 84664945688596) (lf 3375377) (lf 3375377))) (node (node (lf 819742003801809042) (lf 8043555121041219354652) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 466993) (lf 9298140910026889052236) (lf 466993) (lf 466993)) (node (lf 1777825) (lf 945864784204152902) (lf 1777825) (lf 1777825)) (node (lf 3473729) (lf 9224263832052555104278) (lf 3473729) (lf 3473729))) (node (node (lf 86441664234464075638292494) (lf 8855220868584682405918) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 120410416455883) (lf 141296639574028) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194289) (lf 693629111150739464) (lf 16175194289) (lf 16175194289)) (node (lf 3244411) (lf 909834881834975270) (lf 3244411) (lf 3244411)))) (node (node (node (lf 22541666230281) (lf 6346391609265000529936) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702673) (lf 9371900847131911159852) (lf 11879702673) (lf 11879702673)) (node (lf 133604958691475) (lf 141297310842902) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727732019293) (lf 76968632827916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 927837191354318991) (lf 6862963498122637312024) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 104466222637210) (lf 9371864823832450269238) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978075) (lf 17247387690) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244315) (lf 134148204101652) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320454280) (lf 7896026204447548293148) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 9372026969911710318676) (lf 2105505) (lf 2105505)) (node (lf 16644964520) (lf 1157560357721391178) (lf 16644964520) (lf 16644964520)) (node (lf 3457357) (lf 945840589646381082) (lf 3457357) (lf 3457357))) (node (node (lf 1319071) (lf 7600896314765679738910) (lf 1319071) (lf 1319071)) (node (lf 59929625469003) (lf 141296640294924) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329169461) (lf 675614718144200712) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 1071967769371164710) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10403029131) (lf 8043555114444149587984) (lf 10403029131) (lf 10403029131)) (node (lf 134153036562613) (lf 7600896323561772761134) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319301) (lf 1157559254720086038) (lf 134704470319301) (lf 134704470319301)) (node (lf 115457138711704186634747966) (lf 882783596853903374) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 114908697043081) (lf 7822338305145354944536) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107357) (lf 8043699252721969889338) (lf 12685107357) (lf 12685107357)) (node (lf 137453652033738) (lf 107762944606258) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227943) (lf 909809593067290646) (lf 3227943) (lf 3227943))) (node (node (lf 102815008776339) (lf 8043699236229295472668) (lf 102815008776339) (lf 102815008776339)) (node (lf 918844288368394372) (lf 9372081032898448162936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315497005) (lf 1157560360137310318) (lf 7315497005) (lf 7315497005)) (node (lf 3490139) (lf 9224254827052323602458) (lf 3490139) (lf 3490139))) (node (node (lf 1333096279248805926) (lf 8855364983772758523934) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 43435743043599) (lf 141296773939214) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826975031351) (lf 945830694041731080) (lf 69826975031351) (lf 69826975031351)) (node (lf 963877533244899358) (lf 107756703334442) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 112710479093899) (lf 7600977371862391160848) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682399894) (lf 9298239972726016966702) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215151126) (lf 88521021685786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105599) (lf 882783599538503694) (lf 2105599) (lf 2105599))) (node (node (lf 2080579607) (lf 6641539521041959993372) (lf 2080579607) (lf 2080579607)) (node (lf 4228243487) (lf 9371927876426256826426) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157533969039278148) (lf 8523604059) (lf 8523604059)) (node (lf 3506477) (lf 82470620250134) (lf 3506477) (lf 3506477))) (node (node (lf 85837127663781805736280084) (lf 9372080982320913285148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512069) (lf 141296371286024) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485263) (lf 7748263089678137262088) (lf 140203773485263) (lf 140203773485263)) (node (lf 3441009) (lf 111055640805414) (lf 3441009) (lf 3441009))) (node (node (lf 59927477723179) (lf 9372080983420424912926) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071971074416656582) (lf 1157562552718147598) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929)) (node (lf 963882483530252364) (lf 1098987168514752562) (lf 963882483530252364) (lf 963882483530252364))))) (node (node (node (node (lf 188425) (lf 6420169578360718196752) (lf 1126008766681940038) (lf 188425)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 134151224066068) (lf 16174948553) (lf 16174948553)) (node (lf 140204713140459) (lf 8781596009781667708936) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3154370575) (lf 6862891440528599253016) (lf 3154370575) (lf 3154370575)) (node (lf 67624059232283) (lf 9298113875234985246772) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901657) (lf 141301337702438) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 107756703236116) (lf 3490065) (lf 3490065))) (node (node (lf 963870386419851410) (lf 6862972507520915324956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 9298276018015710412876) (lf 1564849) (lf 1564849)) (node (lf 1990891) (lf 1071965573770756166) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 1098960780235997206) (lf 3293509) (lf 3293509))) (node (node (lf 87421577519247) (lf 6862999530218191224862) (lf 87421577519247) (lf 87421577519247)) (node (lf 120410282221707) (lf 1157509776025010188) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 891787497707831304) (lf 16846332147) (lf 16846332147)) (node (lf 3375485) (lf 1098986069003108390) (lf 3375485) (lf 3375485)))) (node (node (node (lf 92919001325701) (lf 7600770206279531741200) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686377) (lf 9371927868729675431980) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 1157532866440626198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792889672658419804) (lf 76973062012940) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26939175854093) (lf 9371720692151699734552) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451571470490) (lf 9371900852629469298742) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626341195803) (lf 141300532297770) (lf 67626341195803) (lf 67626341195803)) (node (lf 3391773) (lf 693636808805924886) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 9371927891819419615318) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 1157555960211685458) (lf 16846282987) (lf 16846282987)) (node (lf 3195219) (lf 1107970178647638042) (lf 3195219) (lf 3195219))) (node (node (lf 12148121769) (lf 8855274911780210950174) (lf 12148121769) (lf 12148121769)) (node (lf 100344237589254090412032012) (lf 1157560353560641548) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104933028021) (lf 693629112224530440) (lf 139104933028021) (lf 139104933028021)) (node (lf 927848735286345744) (lf 115455969345574) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13624369291) (lf 7600842263873569800208) (lf 13624369291) (lf 13624369291)) (node (lf 30239992635415) (lf 9371783754641110941742) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915848402) (lf 88521021112346) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204578889919) (lf 78072573640718) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10403111059) (lf 7822347312344609701912) (lf 10403111059) (lf 10403111059)) (node (lf 16980091061) (lf 8043708259921224646714) (lf 16980091061) (lf 16980091061)) (node (lf 1126020317460381850) (lf 111061479538738) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457321) (lf 1098960780235423766) (lf 3457321) (lf 3457321))) (node (node (lf 6862900449933387776138) (lf 7822347314543632957468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5839069255) (lf 17247862817) (lf 5839069255) (lf 5839069255)) (node (lf 69826572574799) (lf 1157562559563251828) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 8781541976481743814682) (lf 3408225) (lf 3408225))) (node (node (lf 1450153) (lf 8043735266125826129950) (lf 1450153) (lf 1450153)) (node (lf 100949364644900102929465358) (lf 882794047180668942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775538391) (lf 1107960283042988040) (lf 136905775538391) (lf 136905775538391)) (node (lf 927848736896958504) (lf 945864778902454314) (lf 927848736896958504) (lf 927848736896958504)))) (node (node (node (lf 95118293049477) (lf 9371864802941729341456) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120639543) (lf 9372080992216517935150) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1098966830100152346) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 891790798793261070) (lf 3219847) (lf 3219847))) (node (node (lf 3691241495) (lf 7526983236581629083676) (lf 3691241495) (lf 3691241495)) (node (lf 12819325103) (lf 9298276008120105762874) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 107762944933956) (lf 8523604047) (lf 8523604047)) (node (lf 3277107) (lf 1125982378402398230) (lf 3277107) (lf 3277107))) (node (node (lf 103364831715482) (lf 6420241643651337650206) (lf 103364831715482) (lf 103364831715482)) (node (lf 13490512009) (lf 1157533965012746248) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374734) (lf 5534662808028219293704) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3539313) (lf 134148203560998) (lf 3539313) (lf 3539313))) (node (node (lf 12684992653) (lf 7896125290236420390952) (lf 12684992653) (lf 12684992653)) (node (lf 1071970524325265550) (lf 141297579147284) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710259286072) (lf 9002893888271801679880) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 1144027568137027662) (lf 7748524331441874059332) (lf 1144027568137027662) (lf 1144027568137027662)))))) (node (node (node (node (node (lf 1204363) (lf 1144052856904466556) (lf 7748542345840383574084) (lf 1204363)) (node (lf 25841409253391) (lf 8855220876281263800364) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 10804936724) (lf 7583965261) (lf 7583965261)) (node (lf 16712114393) (lf 891787500258377736) (lf 16712114393) (lf 16712114393))) (node (node (lf 7526974222789667537028) (lf 8043744265628499492880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639513) (lf 9371765743541136310324) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 10804871206) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3482023) (lf 909805197302775822) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 8855148809891132719132) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 8855365009061525962828) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 1157559257807093828) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 9002893895968383074326) (lf 3359031) (lf 3359031))) (node (node (lf 34636696870935) (lf 8855211861385427648542) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564270217) (lf 1098966828892192776) (lf 14564270217) (lf 14564270217)) (node (lf 1974385) (lf 7453124191697502322696) (lf 1974385) (lf 1974385)) (node (lf 3424633) (lf 115454224252966) (lf 3424633) (lf 3424633)))) (node (node (node (lf 581647) (lf 7600761199080276983824) (lf 1126034055449444460) (lf 581647)) (node (lf 3288702993) (lf 8043699245025388494892) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 725164212468531222) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372081034555501134010) (lf 9003083039456151584776) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 96217938911371) (lf 9371648634557661675544) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439015923739) (lf 8855274924974350483510) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 130852689133606) (lf 14564368585) (lf 14564368585)) (node (lf 3375385) (lf 134148203528212) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107210772) (lf 6862999529118679597084) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548449) (lf 9298140911126400680014) (lf 1548449) (lf 1548449)) (node (lf 892997) (lf 1157562556476244038) (lf 892997) (lf 892997)) (node (lf 3162443) (lf 9076897045045469675542) (lf 3162443) (lf 3162443))) (node (node (lf 855771900802187406) (lf 6863008537417445982238) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8634004080183119200394) (lf 88520081686540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007157) (lf 1107960283042840584) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 108858899480614) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110512261243017) (lf 6420241635954756255760) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 9372080991117006307372) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 945844442500841494) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754468946108) (lf 891790796242714638) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 82209907429036952849072140) (lf 8043591147639215128600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 9150666024534118629430) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961242) (lf 17247862826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359007) (lf 693636813235109910) (lf 3359007) (lf 3359007))) (node (node (lf 87421711769747) (lf 8855274910680699322396) (lf 87421711769747) (lf 87421711769747)) (node (lf 5704884293) (lf 9372081014206750490710) (lf 5704884293) (lf 5704884293)) (node (lf 7584194637) (lf 1157562557281550418) (lf 7584194637) (lf 7584194637)) (node (lf 3391829) (lf 891797393312727066) (lf 3391829) (lf 3391829))) (node (node (lf 11544100996) (lf 7600977379558972555294) (lf 11544100996) (lf 11544100996)) (node (lf 114362968260804) (lf 725162012908371982) (lf 114362968260804) (lf 114362968260804)) (node (lf 1117027414004367540) (lf 8781343808202534502408) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 963877532842246168) (lf 130849266565158) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 882794047985975322) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153061709118554302) (lf 882783596853936142) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 46731190542357) (lf 9372026936926361485336) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 9371900854828492554298) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 141303216980018) (lf 8389369941) (lf 8389369941)) (node (lf 3244331) (lf 82470620184598) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539877081226) (lf 9371909845535072895004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 113263121064130) (lf 1157502079175065608) (lf 113263121064130) (lf 113263121064130)) (node (lf 13503584177088541343790) (lf 5534653800828964536328) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3539297) (lf 9002920919765170602010) (lf 3539297) (lf 3539297))) (node (node (lf 163830319906859) (lf 9150566932148176764958) (lf 163830319906859) (lf 163830319906859)) (node (lf 131405666967751) (lf 88520216379406) (lf 131405666967751) (lf 131405666967751)) (node (lf 135805995245751) (lf 74774038790152) (lf 135805995245751) (lf 135805995245751)) (node (lf 963877534318641198) (lf 1071964470836232242) (lf 963877534318641198) (lf 963877534318641198))))) (node (node (node (node (lf 9463472261) (lf 7526956208386795044880) (lf 9224317900536851087428) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 7527091331768779194412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 108862456250388) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 9224263824355973709832) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7527046286980976582788) (lf 9372026932528314974224) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622745) (lf 9150422829054728552500) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 107762944606246) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 1125977980356362254) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 6862945485923151052828) (lf 118208171532435) (lf 118208171532435)) (node (lf 516153) (lf 8855392030659290234956) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 1157562556342026308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375425) (lf 891795196839772182) (lf 3375425) (lf 3375425))) (node (node (lf 52231030431771) (lf 6862972508620426952734) (lf 52231030431771) (lf 52231030431771)) (node (lf 181424653697099) (lf 725157614727577612) (lf 181424653697099) (lf 181424653697099)) (node (lf 13577380161132323012656) (lf 9076437670186895654920) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539321) (lf 135247849472038) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 8855139796094808195088) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 82472029437974) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372076526007534436538) (lf 639588115450806284) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 783713206245908618) (lf 8043492068447412797464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 94905178124558541550665754) (lf 7896125297933001785398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 141303753916454) (lf 16711884953) (lf 16711884953)) (node (lf 3490073) (lf 108858899480596) (lf 3490073) (lf 3490073))) (node (node (lf 828750302635278472) (lf 9371756723147742019612) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105529) (lf 9372026966613175435342) (lf 2105529) (lf 2105529)) (node (lf 16174882985) (lf 1157555959674814538) (lf 16174882985) (lf 16174882985)) (node (lf 3293515) (lf 882790193923670042) (lf 3293515) (lf 3293515))) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 59928820162635) (lf 945844441829752844) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121131093) (lf 7231799291609604079624) (lf 8121131093) (lf 8121131093)) (node (lf 3408255) (lf 1126008766681628710) (lf 3408255) (lf 3408255)))) (node (node (node (lf 900812294652502148) (lf 7600833256674315042832) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716799950966136852) (lf 9150404811357684154414) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 1071945232067444758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243728991) (lf 693632410490978318) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 97316511015053) (lf 7822257240352062128152) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 9372080996614564446262) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 141303753916458) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 82466727837718) (lf 3490079) (lf 3490079))) (node (node (lf 120407060603027) (lf 8043681221830785957916) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 9298276037806919712880) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129722466349) (lf 137449758998636) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539287) (lf 7748515301152875118618) (lf 3539287) (lf 3539287))) (node (node (lf 1324087980348211239) (lf 9298077834343338311710) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114362968211596) (lf 78067875979278) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511255) (lf 882780298319020040) (lf 69827109511255) (lf 69827109511255)) (node (lf 878297595452440606) (lf 1108016358136594470) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 95117487743115) (lf 8043618164838932889616) (lf 95117487743115) (lf 95117487743115)) (node (lf 1107989974287310998) (lf 9371909855430677545006) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 1157536165243994138) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056893) (lf 78072573739022) (lf 1056893) (lf 1056893))) (node (node (lf 1243039680132481045) (lf 6198817663272125448220) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228309039) (lf 8855419042361449857082) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 137449758998578) (lf 8389369885) (lf 8389369885)) (node (lf 3375405) (lf 882787994900512790) (lf 3375405) (lf 3375405))) (node (node (lf 51129237069845) (lf 9371927859933582409756) (lf 51129237069845) (lf 51129237069845)) (node (lf 12101460473106039078920) (lf 725164211529007112) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203907735759) (lf 7231754255613330292744) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342703) (lf 3355787302) (lf 3342703) (lf 3342703))) (node (node (lf 26941055131661) (lf 9298239963929923944478) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 1098966829294845966) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117028513516011702) (lf 891787497708077064) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 954870335869190202) (lf 945864778902454322) (lf 954870335869190202) (lf 954870335869190202))))) (node (node (node (node (lf 13221601413) (lf 9371630615761105649680) (lf 9076743949046417866822) (lf 13221601413)) (node (lf 130853696299150) (lf 8043618180232095678508) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027432137) (lf 141301337702420) (lf 14027432137) (lf 14027432137)) (node (lf 1702428837122097210) (lf 9076707886164538376200) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 25840603766799) (lf 6346382606463792283672) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 7822347327737772490804) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 111061479538726) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 891797393312530452) (lf 3408145) (lf 3408145))) (node (node (lf 963857191877664914) (lf 9297933718055750565916) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 9371927886321861476428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105553) (lf 1157540566243360838) (lf 2105553) (lf 2105553)) (node (lf 3506497) (lf 909809595349286934) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614550798358) (lf 9150368773764572102686) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129206509478091) (lf 725162012774154252) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174948529) (lf 74769340989448) (lf 16174948529) (lf 16174948529)) (node (lf 3277179) (lf 945863679390810150) (lf 3277179) (lf 3277179)))) (node (node (node (lf 40133852274697) (lf 6641539514444890226704) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 9371909854331165917228) (lf 11879686289) (lf 11879686289)) (node (lf 120410953375891) (lf 88520752775190) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732019261) (lf 76969169698828) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 927837191354310794) (lf 7527046284777389129752) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705696443) (lf 7896134305132256542774) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905995) (lf 107762944606250) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 137447141638164) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 9445588753034933305504) (lf 9298276022413756923988) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16107765928) (lf 1157562556744679498) (lf 16107765928) (lf 16107765928)) (node (lf 3490125) (lf 84669643407386) (lf 3490125) (lf 3490125))) (node (node (lf 1319069) (lf 7822257243650597011486) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 1157555955514064908) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 9002686722688942260232) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539327) (lf 1098989367538040870) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13624254603) (lf 9297933711458680799248) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 8043618181331607306286) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1107974029086474262) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457138711704186634616894) (lf 891790796242862094) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674638256168252850316) (lf 8855355973274968883224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 120410617757850) (lf 141300398063666) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260711) (lf 945838390623125526) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 8855355975473992138780) (lf 120407194820755) (lf 120407194820755)) (node (lf 954873085387358340) (lf 88520216551438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792233005) (lf 1126030759531855982) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539291) (lf 7453376403172240179226) (lf 3539291) (lf 3539291))) (node (node (lf 1333091880732508168) (lf 9150512888952648220702) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 61028197556239) (lf 88520215838734) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537923153974) (lf 74774038757384) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 981891931754414110) (lf 891820483057057834) (lf 981891931754414110) (lf 981891931754414110)))) (node (node (node (lf 112711552835723) (lf 7896125277042280857616) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 9372026949020989390894) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 141297579819034) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105597) (lf 8781532962685419290638) (lf 2105597) (lf 2105597))) (node (node (lf 30238650343447) (lf 6715326497336932417564) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341871) (lf 9150666026733141884986) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1157536168062566468) (lf 6376087583) (lf 6376087583)) (node (lf 3359023) (lf 1071939182068645910) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 6862945487022662680606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 110514274869385) (lf 88519813185544) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 630578721870413832) (lf 140203773485231) (lf 140203773485231)) (node (lf 3457393) (lf 115454224187430) (lf 3457393) (lf 3457393))) (node (node (lf 59926403964941) (lf 9371765736944066543656) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 88520752545812) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528440393817) (lf 7748515291257270468616) (lf 66528440393817) (lf 66528440393817)) (node (lf 1144026468625399884) (lf 1126008766681628722) (lf 1144026468625399884) (lf 1144026468625399884))))) (node (node (node (node (lf 319497) (lf 6641530507245635469328) (lf 9003083073541012045894) (lf 319497)) (node (lf 3288719405) (lf 8043681230626878980140) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 141303619682324) (lf 14027399313) (lf 14027399313)) (node (lf 139105067163867) (lf 1071931485487726600) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 43433863667727) (lf 7526974227183351070744) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576115755) (lf 9372026952319524274228) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 7248068641) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 108856349081620) (lf 3522833) (lf 3522833))) (node (node (lf 1253401) (lf 7527055294175667142684) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 9372062994310682837068) (lf 1564833) (lf 1564833)) (node (lf 1925315) (lf 1157555959406379078) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 1107967979624955926) (lf 3342661) (lf 3342661))) (node (node (lf 105014032031895) (lf 7600869293167915466782) (lf 105014032031895) (lf 105014032031895)) (node (lf 129206375243915) (lf 88520081588236) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662547) (lf 909801896485748744) (lf 16443662547) (lf 16443662547)) (node (lf 3391869) (lf 1107993268392067110) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110511187370117) (lf 8043492064049366286352) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686353) (lf 9150666019036560490540) (lf 16174686353) (lf 16174686353)) (node (lf 8929206032956583854226) (lf 891801246972297238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672658288700) (lf 1125976880844161036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26939175854089) (lf 7600842268271616311320) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705688218) (lf 8855401025763917086774) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072694859) (lf 111061479538730) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440925) (lf 693636809342795798) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 7600896313666168111132) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 9150666042126304673878) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1098993768604794962) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 1125984577425555482) (lf 3227987) (lf 3227987))) (node (node (lf 11611218053) (lf 9150422816960100646942) (lf 11611218053) (lf 11611218053)) (node (lf 100344827939109294114897932) (lf 1125988426924900364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641074869) (lf 7231817306008113594376) (lf 136905641074869) (lf 136905641074869)) (node (lf 963877532305375248) (lf 1071972167417741350) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 7600977388355065577518) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098997070630109380) (lf 88521021145114) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204578824383) (lf 1071934784022036494) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14161207443) (lf 8043735262827291246616) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 8855364999165921312826) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 115459526115378) (lf 6241869909) (lf 6241869909)) (node (lf 3506473) (lf 1107967979624382486) (lf 3506473) (lf 3506473))) (node (node (lf 8043492070650799079562) (lf 8043708243428550230044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5839118407) (lf 141303753916449) (lf 5839118407) (lf 5839118407)) (node (lf 69826572574767) (lf 1126035157578367094) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440993) (lf 9002902905366661087258) (lf 3440993) (lf 3440993))) (node (node (lf 12416524425) (lf 8043744273325080887326) (lf 12416524425) (lf 12416524425)) (node (lf 100949364644900102929432590) (lf 891801246435426318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 1125974681820905480) (lf 140204444672215) (lf 140204444672215)) (node (lf 954870334661230632) (lf 108858899480618) (lf 954870334661230632) (lf 954870334661230632)))) (node (node (node (lf 112710479093893) (lf 8043708236831480463376) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825639449) (lf 7527091336166825705524) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 1107974029354909722) (lf 135804116164759) (lf 135804116164759)) (node (lf 3318163) (lf 8781541969884674048014) (lf 3318163) (lf 3318163))) (node (node (lf 47832447049751) (lf 7600770212876601507868) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325087) (lf 9372062984415078187066) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 141300398391364) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 7305793441184017317910) (lf 3309875) (lf 3309875))) (node (node (lf 846764701413228684) (lf 6862963501421172195358) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14027399365) (lf 945844441561317384) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788374702) (lf 639585916427550728) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3211639) (lf 135247849406502) (lf 3211639) (lf 3211639))) (node (node (lf 103365905588364) (lf 9372026945722454507560) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465229) (lf 10804838420) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710125068344) (lf 9076680864566774104072) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 963886881576763476) (lf 8781541999571487998020) (lf 963886881576763476) (lf 963886881576763476)))))))
set_option maxRecDepth 524288 in
private def p28606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15345088517221644041c183cea203017c03d8867036644021fdc6750cf22b3433d8ac90cee2b3c3358b8306fa0e0c88583fb0eea1a143c3910f221a2af42d584950bfd443633a8679159a2e0c887837d070619ec564910b07f61dd434286db221a1274466804703b227da887c285050e27dc02388cca21b2e0c1be83830cea19ec564910b07f61dd434287870cf22b343358513157717fc2c6c5a708c50fee33a867b159219ac28b85910b1a101c201840d0ab62ad455d8867079e03341fd510b845a08bc4fb804510cd44262898335065e04d2883c6750cf62b2433b8acf06962ad42a583831705441609b86750cf22b3433d8ac90cee2b3c33585170a260cd4194846302fa169c49c85ff21f605ac3c3854d0a961a145088ab50d320f3c03d8867220708bc880c40d019543fe117840d0b2143f649c8083030143ee16884ef0bfe190c87cc78521ef1e843cf50f5826a2332879c517066a0ccc03d80da8e3b1d6438e50f18b3e148a358c68b0d6143be194832f04a943b60de8534a1d719ec29950e98c223212873cd5d199a0aa467550e5866a0ca40c050e386520c8401f82b8a1c3331c6a482091949437e154905aa1bb01640b350db833a057a86cc2a919c9435e23e90cea1ab038402c800ca1a712fc21542ff8cea146a0acc2ff02b2069a868c671091e13c428750cf86760daa85ec4172179433619081a6a19705440a6800ca19306dc0be50a38a1e428c3af50c78a1e195c3d5875aa18b06dc0a7817ca18706dc28d50c18b3a148a85fc23103fd42f61a5838882c7129c22e416182c6001c0b050ab86721044855851b072a129c1ac4bab97522eac19b50bb8b4209ba85cc34b079142de1ca83f6a16b1c4418b50ab882242ac28d50b386720d5a84dd09b062d42c619c8358a15f11c413088c8a15b166c2f650ab86e60fda854c0550109429e2d085eaa14b1a2c3b350a38bfa42863428786a13f1e843a347638d121d8c287473789d6155c0fc83bf0dea1d9439b509d8de61de43d2509b8e1e1eae3d687aaa1331cfc35ac7810d69425e1558fd48e0b06e48428513066d1afe0bc824f0d7e1e2438250958b42148a097c1b9025d424e5ff8c01066d424665a8cb3066d321e6438c89066d423e7c182a71ee1423617d82b4a1171dac3745089875a0e3a843cc03180a0cda526c38f149a07a2099c1b9095a04ca842c1b90265420e19c8522a1030e4483fc72b0e7d41f63ac87988e171eb4385507b8a7a148a1b2c33b06c941e63d086bca0ef19cc2c783170eee1de438a50758e7e1e563c087948e971eb43a547918ee21eb439c47698f221da2839ca4d072141c633d86770cea2ccc2af8b2ca0df0cd4190815709b2037c0d2506d86660c8429f8214a0d7145c006801320d3003c1e74a838b462a0a82ec05315091a0634086eca09b0e4c52681ea807f00fc29e867b0cea15f4190803f0a7a19dc33a8329209a0ad4315504d807e41741f883ed20994176190803f0a7a19dc33a832909ae169482e50538a7a348e33d86750af91cae3c0872a8d67097c123403f9a4600fc829859d0d6633aa833c33d002e0f0c1ac46b38a4a3392350c16b028603c435987910d4141960b58142a0c316b42d5905f848a416421550558eb21d0a3a0c76b0e81348e82a905f0b3a16846918d4120c200b468b50618cf619e42948cfb20770dd42994d23a0c240ec6a58321065e09b46ad867b0cf219dc28985271a0e14cc1ba84831a4611b455f8545158140ee33d86790a4a14a467f853306ea40ea831c20903cd418612f8d5b0a4a353282fc03f20a719dc33a9052a0bb0ad4313505b885a091c82cc7430eb21bfa82bcd5b088a342a82ac03f0cee19d42d29053a092189a542c01700192a0e33c8675065e0c842f585ed08fe09aa53fc67b0cee29fc541854b150940ee016903aa0a3144c00c8462a09f05ac078504d804a00b45f0504b84ba3162822c01f17051a3e3c8868ea07f1dac37e4d31805a344a66dc5d514f531ae2e98b30941319ec33b904b14112936375867f8eb21cba01fc6770cea14742a090490c5234c426b84b106420ccc10a851f0a3a00fc63b8cc71a92082452683930e5e19fc3759045054e3392526c67b0cea0cbc19083d107a6346c529836b1a9a11f4626827304c629342ae8a50807f135c28e803f18d614946664c6b8cf219dc2e184550a4e32e201fcd3109ae0c8419982150a3a19e433b803f0a4a354c2e1845516db149c6814a538cf219d423d85ea8cfb014c06680b2807f135c258851f0a3a19e433b8517041219f401f802d18d640ec2e18455078e33d41d88cdb054e294a01fc4d7007e1b941be801f00522db2372c67b0cf214ca369c34b078d00fe28b8513066a0cbc06f847d06d20dac08c811d07f202a4006803f026919f610486e50cfa1b4c33d867904ae40fc0e746e58dca1ca40f38391209719ec33b854f0aae29d2698c4d70a3a34ac33c86770a4a34c42e1845519ef149c67b4a099412152c503504986420ca415a5035a06a354a81dd03b1a45411e0b5806ca08b331c8158d48a087003c820c053001940fe0e885348e431e4c39046e78f021b9a81ecc7b1a5e130469e503b8a4a346a81cc51f0a3a40de23e8440a06b14946a450338a9e155c5a45031805200b4620502f8f261b4a816cc51041230d2815c20903d540a669e82091939) (q (ReplayFast.packedGroup 6 0x441615d8afaa20319dc33a867b16a60b4427781af0cd60bc488081770d761b0c34686890d8e1e9c0cb863f09ee182c26d8b4aa20319d433d8329064243f2383c7ad0e0d43f609c82b515f543ee33a867b0cee2d4c33c8b51065e0ca487ac5a70b5a095454f50f38a260cd4197800f026942f619a8329209603740be42cb866a0ca4165504b866a0cbc2898130979b19ec33a8517066a0ccc19483c9073a016c02e83991696035c0bf90cd165e223c4b889f1013204ec5e64d358f1a2d763b286ae963f325465e82091a3d2c6e65c8d030412324258bc05b001905e616881788dc333ac656832f0642315413586e08d371aac3c4875e8d0f1a1c34d4adb8d161d5a3b8c771159b1eb436345af8cee19d46a5867916aa16bc59c47938bb61be43bfc7930efd2b2633c86770a42170a561c6790cee19d42cd85eb0bda1714232825704922af62149059048528be33c8675145d2ad66268ce5065e0c841378d4d04c208b254ac05521992a1e33c8675065e0c84135826d0b3628be24085ea90fb01bc00646f38cf619dc33a86f310fa2d4a508c4bf21bd24be6728d4d065e0c8449749d19a160ec469a495b91d6174c47148db8cf219dc33a8b550ba62d1a466c50f0bfe42843af487d8a9e291a379c67b0cea1bca3fbcced209632ba381c67b0cf214ea379c54b0aae2902378c38306a91b8612e822c8d7f1a2c34f45cb8b5a039460f45038cf207442814191832224e2281c67b0a69064633c867b032214ca126c6790cee144c2e285cb0b3e116a0c8c6e100be19d433b8b210cf62c6c126802f008a21f40d9822f081a032c34b86830de2064454a81bd145e153416781f8832319d4126804711b6011443e8679163e19dc59085ad0321093633a8679163e19dc590832f065209342d385ad04aa2a52126c6e1002a017c33c8675163e19dc59085170a260cd4199832f049a21f406c80530a06256c04684ef05a206f454a82810d7e039446646bf835e1afa281c51706660cd406c80910dc2017c33a8677164219ec58d866b0a260cbc1948079145e08a42a682cf16ba2e0c0fc86ef0de61a3434386c70f4a04d460d817d0c86236c09081370a0631340ca819d13a109363708015066a0ca405c824d037a023c04482cb80aa05f2126c6750a260cd41978a95119a064633c8675163e0a0433b8b21059619ec58d822f03661b8400a866b066a0ca424e819101ca256c0be8a110d061c0c3cf824d0fee0c5c38986850f0e17fa3fbc6750cee2c8433587f713a205240a58adb162e0a8c271863e8fef19d43fb82eb21962b6a508c6790cea2c7c14089f78cd6093e3c285fe832319e433a8b1f093a0a0433b8b21059619ec58d840d045e06cc370805f0cd60cd4190824f0e061a0c34b86a90e22031c0938317012203cc0c881a913a126be28b83350666011406d46e18cea0cd419489390dc206044ad49398cf619e429a48cd826a236a370c675119a2a5433b8b210cf62c6c28b8335066606f40e081e3145e036c370887c919b19e433a8b1f0cee2c841978321049216b44668d4b0b8a33942cd8d4d125f219c65248cd8cea19dc590867b0a8a2c6a433c26d04be08b23f6c6bd0f421aa23bbc6870eed1cd624e90fa8dc305a40f6854d00c2023c5da458d8cf619e429a80470a6513ae33c86750bd90fee07480e7125d0efe34586e0845b1b9433a867b159219dc56787ed0b1a2ad42a5822d157a0c4c1a38cfe862700641ac422d919a0d0433a867b1592163455a84070cee2b3c2a584eb0cf22b3433583fb00be0efc39987350d061a1c3b987a50b220c4c114822d0c8628444fb85ad037a2a1a1fdc6750b1a2ad41fd802f0a2e0cd419980db2202219a466c3fb005e144c28b83890cea19ec5648677159e163455a854b066a0cbc60d813508b623340908c4d01be11f408c458d8b1a24e46a589af0cea19e433b8513157a170c2cd859f1a9a34e485e8cff06ea346c241846d158542f62238c1a935f163449c8d4b07f600bc33a87ed0a2e144c19a832f069642f41e38c1b026a116c466859f0242148c626839721ad24e633a8679159a19dc56785130b4e16ac55e834b08c516361fd802f0cea19ec5648677159e145c289854d221e2844879886721fa0f3c02f80831272441455e90f50b1a26ba87ac3fb005e19d433c8acd0a260cd4197849d21e926be33b8675159e0b44277867b1592103411781b30cf22b343358335135d441633b8675159e0b44277867b1592103411781b30cf22b3433583350b5612544d7c5ff0f0a1e1c34186850d7a1a643af8177018e143c09b818d012243344d750fd8cea19ec5648677159e1534508910f07f600bc33c8acd0cd6144c19a832f06520d041a58abd0b56125427385ff0f0a1a0c3a3844f026a233407390fca20319d433d8ac90cee2b3c2a58bb500c6439449c506b80ba00321fdc6750cf22b3433d8ac90cee2b3c3f685170a260fec2a6854b14222ad4887910b220e0f1c1e7805700be01ec0418867127206cc11784ef05a2440434b86830d7a05dc0bc910508b6123c24e8ac3119a10c48359108a21f19d433c8acd0a260cd41978287221e43d2886c0770019442e33a8679159a2af433b8acf0b5619ec56483fb0a9a28448858b8921da172a885c6750cf22b3455e84950cee2b3c2d5866b0bfe1e1c34286990cf62b241fd854b156a) (ReplayFast.packedGroup 6 0x4aa05fc3290642150415d40a78bce148a01ec0bf014e004401e86830e8e19dc33a867b16a613bc086867916a2145c199832902060f3c1a0834b166a16ac24a844f01ce239c02381ff038d040e0c8810b03220434199832902062ed2085c10d0cf619d4083c3330652019c0ff8a40820707fc37941018a2e0ccc194805d03fe0f2c3798190817f029c0f18702814f19ec33a803d0d0602f459a86bd017e029c33a867b066a0cbc289813511ce039454f85170666043406d888f16061c0c08081bd00c2290205fc6750cf6145c1998335021a036c447867716a613bc0d7817900c606441e7834b160619d433d851706660cd408680db111e144c197813516d200dc47340bd8cea19ec28b8333066a043406d888f0e8e1af433b8b5309de06bc33c8b510b56125405f8179089e018c1a080bc817f19ec33a8513066a0cbc07380be820319d433d851706660cd408680db111e144c1978b67006e02fe09a88e6814f19d433d851706660cd408680db111e00f434187330d7a19dc5a982d109de06bc053834106960644031840902ee2e841de8137007e0e2c5e084db0e11029e33a867b0a2e0ccc19a810d01b6223c2898389014e018c05ec3cf0321029e2898335065e2e6409a845b08c6037c23e8a87023100f633b86750cf62d4c16881af021a19e45a8866b0a2e144c19a83330d521e1405e8a9f007a239c24e82870252049c01780e701b62cd44478035006e27fc58181bd1482018455d822706820d2c0c884090e6d00f62898335065e04c408686750cf219ec28b8335066600f444780db0082010c29d403d8cea19e433d8b51017e2d0405e8a9f0932029c142803d13fd029e33a867b017a2a7c05f8b410e2206bc33b86750cf62d4c168866b0f0a126418b875d0a260cd41978135007a004419a832f0a2604d405c86750cf219ec5a8848f100a19ac194804d014e003408182550b4e17ea053c6750cf219ec5a8848f0cee2d4c27781af021a19ac28b80a713e213ec17a850f14ee10242028191165e2f34055839906ee0fda053c67b0cea0cd4083822d05ce0bbc57d8a77014e056201ec335065e144c09a802f0cea19e433d8b51091e1d7434b867716a613bc0d788050cd6011c01e8b030816143c86880c909f62d2c04889f1020243340ad800c817f19d433d87110cee2d4c16881af0cf22d443358109021627c4116827d05e20c5c33a867b017a2a7c33c8513066a0cbc09a80bf0932223c020853a893319ec33a822b044e27fc0de8a40817f19ec33a8043008e223c11589fe817b1c4436486a90cee19d433d8b5305a206bc086867916a219ac28b833506660a0487488e713ee1414247849916822c0c8258109021627c411682f1062e066c04880d7111e02fc33d86750a260cbc188822b017a27fc0cd804713e2042484240bf8cea19ec33c8b5113ee1264581848f1682141435490e911ce0a0438886c90cee2d4c16881af021a19ac5cc8109021627c411682f1062e066c11580bf13fe011c5b349f78cea19ec33c8b51050219dc5a985ad13ed440633585fe820719d433c867b16a204140818b410ba608b2874c281035e12740728126a17b06c427780e502f142b609d90e88dbb1de436e503188f609ba622c6790cea42b254ac6790cee11542cf85c28e270374370c05500191aae3c486aa89d71c4c18b43fb866a014c54a42cb866a0ca40a3817c821b19ec33a88050cf22d4400a84eb0dc2003406e82cb13e20434087822d168217c42e98c81195e33b401f90e31ac20aac57d42cb8cea19ec2758015100a1b8400682cb11ce0fec2d3867916a20a1c24e866b188a093e341824e988b19dc33a867b16a60ca42758015100a1b8400680dd066a05f44b882d109de0b2c47383fb0b4e037c0d8805f0cd61af43cf81770c7e04ec30584d916951b8633d8675066a0ccc190805300aa441c10990cd14ee27c404b888f00e201bc0c886f3198e440465243fb8cee19d433d8b530cf22d442898335065e0ca406f80dd04aa11740be8a9f166a0fec2d68c1e89d7005433a867b0596239c402832f065231148189107001a1b8412a867b0cf219dc33a8513065e0c8485e826b0b8608b407d8b41086213ac24346e18cf619e433b8675153e442c33b86750cf62d4c33c8b510b5a1b82885c5c5217b19ec33a8513065e0c842cd859f04e6121c85e51078cee19d433d8b5306520c84029805500ae2f5401f82bb09b62fd457d8611169540c662286750cf60b2c4738335065e0c8404881a913e203dc135822ca05b0df42994c45a06230c433d8675186a44045e48c4514ee40b41f98582988b30c461a9101179219d433d880506660c8410a83f306ce15f48368375188a313428b8c3d078e0ec40c851018cf619d419983210122081c1098a76a06340c461850fd836204ac06590fb8d561e2434c50bd968203ec1164709898a2d2a165d04b059603cc33d86750cee2d4c33c8b510cd6040485e81050206037c06e89f112e22d0411685f1091e174c13e82f11902350c676813b0272418457d85fb21c61e3c133868b0e110b2e879904b01e6017c33d8675100a0cd41948321001a014c02a8057059643344b889f121f64404116810b168213ec87e9106a213082c65451078cee19d433d8b5305a213bc0d7866b06520c840bb86bb0d861a3434486c70f4e065c31f82eb0c16))) (q (q (ReplayFast.packedGroup 6 0x19e433b86750a2e0ccc2ce86270a82170c26b83cb03fe10bc219815b06d2003401d80da87b7145c54a83ce873f0e7c33b86750b3a18a21cfc329066a05fc33a8517066612641cc8af507b6035c8668873138604ec5ce806103fe0e7a1edc67507322bd4194833502fe126405e8513065e0c841ed8c85074a31bc25f8c73092a04c40d28c2911a6270c07b80f9045a40c457643a5867619e433b851707de0e941d5851d06ce170c265c34b079d0f6e04886750cee2c0416884ef15ea169c1ad803d0cd60cd4190813b1386069424a84cb1a8e18fc26084b90f3a34dc34683ef0e722b8c20183da8997130c5d8816b182d125619d80df0b3e40da1ccc399092a0aac1568cb4893319dc33a897512de25343088399092b334c1538cf0817b0ccc19481ff0179100609f8c84873b1a2c368439998c232141548c64817b0e641948335017a05fc1ce439f8cee19d4523898b147a42b450e439d80b60cec28b833506660f2c0c8815b0de6036c0508d2b176a0d9c1d9837719fd0e661948335017a05fc28b83330642035c127840102b60e741cc839f1a46086424a8329066a05fc01e86770cea12644ba854d1231126619a90cd0a2e0ccc06b803d0cee19d424c854d112629f4599806101362e4224cc03d0cea28cc505898b147a158409d8c7a892b0ccc19082190a2e0cd406b8675198e2ed45f48d490416218449280611415056e0c886f302b5100628b8333066a035c194817f0cea0f2c0c886f308022ed40838832880331dc5da816b18350f2609e813913d5093e194833303fd040615681e8817b145c19a83330652040402c80d7030202f40c8815b8cea0ccc1948bb503fe0436083883300ce2162083c06300ca246205ec05d0a2e000433d8679017a42e429940bd8a2e0f24053c33b06ea0d5a01ec67b0cea0cd4194810d007a06044b8403d821a19d433d8517066a0ccc1978329064200f407980bd01b61c1444788e7014e06440318b6702422e5205fc6f31769029e28b810d014e0f2a05ec0a7021a145c05e83cb032102f60d786770cea19ec5a984ef05a200bc05e8b35017e056c0bb810d020d056e33b86750cf62d4c27782d1005e02f459a80bf0802239c33c8b51093a0a1c0ad824f0b4e03948778a9e849f1af434187850cea19ec20088e70cf22d4424e8287220105e663783b71739056e0d7824e817f029c01e80f30cf619d42898335065e0c8409b81a513e204e409d8afb1696136c3118178817b029c01e80f30cee19d433d8b5305a213bc33c8b510cd6144c19a832f064216ac24a80bd026e06944f8813b1696136c26b860b084618fc3d186850e921134073815a817b19d433c867b16a219dc5a9803d01e60b442778513066a0cbc24c40a7807a03cc33b86750cf62d4c16884ef0cf22d442898335065e029c09b80bd005e02fc59a849982b612540d7828701ce093e09587ed02e902fe05e80a70cf619d405f8b4b099e017401e8513049e116c33d8675100a1026009800c849f133c26980f30cf619d44028513066a0cbc190800320de04c422d89f111ce03dc07c822d168209bc24285e70a460ddc1cd8354817b029c33d8675017e2d2c269805d007a03cc08688050a2e0cd4199832f06520c8406d8705111e239c05e906f13e203dc07c822d168209bc2f3852307420e6c0ff8b2f01620644379810381322fa205ec67b0cea02f40818b34817b19d433c867b16a20ccc1908329065e00f4079870511ce0a1c24e867716a619ac2d5824f0179040e33a867b014e0174402800d0cea19ec199832106520cbc01e80f30e0a239c28b8335021a036c44780a7017e2d2c267810316061c0c01b8b6700c206fc52041038a260d3c22d40bf8cf619d405f84f1168200f4079851309e62cbc190833509ee27c40d483ef090a108c33b8b5309de029c09b838b0a0e0244051888f015a29dc11181030d1a1d44265860b0962038402e816902ca0ca415b4103807a03cc33b86750cf62d4c16884ef035e0ccc197832906421a5435d80c902ea00bc090870511cd02fe33b86750cf62d4c05f8afb0c22040a05fc0bf07730ca419082b68207029c09b838b0cee19d433d8b5305a213bc33c8b510cd60cbc19484c90ea21a343ce90f50c7d02fe258803d01e619dc33a867b0a260cd419783210a8218942d085a504de121c1168b4101f6056a053c03d01e619ec33b8675066a0cbc19081a513e2029c5a5813b0802239c07b822d017e32142a090bb0c4902fe33b86750cf62d4c19483210c16184488240a7807a03cc33a867b0a260cd4197815b020619d433d8321007a03cc19a81a513e219dc28980f901ee2d0411680a707722cd421784d9090e15042f38626814f19d433d8103017e029c59a83b981ce2ff2081c6750cf60c8401e80f3066a06944f88329031204e457d83b9166a100447380e70206182c15d4401807a03cc82543b98cea19ec190803d01e60cd40d289f102722bec05f8513065e05e6053815b8262239a053c6750cf60c8401e80f3066a06944f888050a2603e407b8b41045a10bc053848682b30b44277863f021743e42fd41038cee19d433d8b5305a213bc0d7810d0cf22d443358517066a0ccc2d584950c7e1e7c3d187a70d061a1434486a90eba1d24361850f089e05e41dc8191072a2cbc2028401111e2c0c06d89af008600bc4ff88e7050a) (ReplayFast.packedGroup 6 0x19d419a8513065e0ca43728383026a23b405e8b3901ce25d40b18180817b00e4289845d086a10c406f839f0179042e1ba86e4817f0a140ec407380e619dc33a86790cf60cd428b8333017e224c81680d8817f01cc05f837d017e004405c810383c6013205fc073007219dc33a867916aa144c1978329017e017c00a8103160a042c60f837508c60e9659c83138b62093a0d3c5a314a5042e33b867500be040c5828335065e144c09a88ed00e600e40b1897501ce2ce41ba8462820719d433b8335065e144c09a88ed007219e45aa803d006e040c5c4810b16d102fe33a8677066a0cbc289813511da00e41948181034e25d407380e516722a8423180bf00c2291c0de8938817f0d0433b86750cf22d5401e8b67020600d45828a01069602fa039c0390cee19d419a85170a260ccc1978329062603644498073026a06044768975034e0394127c2551541069e5ca8b6901762f1203ac3c300ae021a039c6770cea01cc4ba805f0a2e0ccc19a831301b2224c33c8b55007a144c197813511da005403a834102062c140d3803514020e94608802d1801069e18986750cee145c199833501b2224c039897500ea144c01e867916aa017c197813511da0d040818b05002a19ec5b483a50a69040e24e840d045e06cc01b80cb06de1a7c38d872480eb19d433b8335065e144c09a88ed0072145c1c48463160a2ce401b80e716d101ce01c86770cea201c2898075034e27d403981030019069e01c86770cea201c19a8513064206a40d387130207005c03f807d08c6093c52340758cee19d42038b050a2e0ccc19a831301b2224c00180390cee19d440383350a260cbc194813502fa23b438980e1029e00dc22e8485169a2e0459c8425168d01ce33a86770a2e0ccc19a831301b2224c01e805700e601d41fb8a4716422ccc2a78102880f0c4c28985170712005c0b186750cee0cd4403832f06520c8409a817d11da1c4c0d48bf913ea03dc1358ace82c700e433b8675100e0cd4289832f065204d40be88ed00aa0034070816304aa2ce40748aa0877b038437043a58cee19d44ba80e701ca2ce4550834b037a023a189c6750cee140c0f18a00849f19d433b8b21007200f42a785ae821700e433b86750a260d0422584631671041e3b2869c808b08bc20680c6807319e433d8039020e1b94022810b045226bc29a422983c60122085c58d0071011601c86770cea01142c688ec808b017c01c802f0b4e19dc33a867916aa00f433581b1050e12742ff87870f121a6402291031125011633c80390dca19ec0228534820f004401cc5a70cee19d433c8b550cd60cd428b8513065e04d447686e5020e03cc345810b071200e400a86750cee23b440383350a260ca4389817d12ea039c59c845b01be11f400683fb022d042e33b86750cf22d5419a832f0a2604d4476849d050e169c33585ff0f1a1d9435781b1020e03cc09486e50f0e1e243af87850f421ccc403851706660ca41a08a950452042c1a58b21049e060406d8975112643a401a80631542280405fc1bd017d093e01e84070cee19d4403866b066a0ca402f871302fa25d4276850f077a0e2c26b8b4d096e12ec639410b8cee19d440386e5045219ac2d38335065e144c09a88ed0cf22d5408380f30d160ca459c835901ce25d40be818100ea03740854229869a0d3c18941078dca19dc33a867916aa169c19a832f0a2604d447682870cd612742ff87870f121dd412783751272041c1b18b33007a100c12686770cea201c33585170a260cbc19081bd04d6291c6228229090e16442c7859f0de615842918b2114fa41b41e341078cea19dc19a832f0a2604d44768679020d093e37286770cea0cd41978513026a23b428b8389152a093a1cfc6790cea17aa127c513090a19e433a8107817a166c2f540bd8cee19d4197832104de1a145674039849e0e7c05e833b0cea145c19a83330652060408380dd074a064405f810d01ae036c0ce800d0cea043400980390bce126623e8116874b042c24c40bf817e0642085c0190019041e1278329066a06041d28107021608b41978321093209bc2cd86790cee170c1a590ea820f0cd4197851302620ca40c086750a2e0ccc0c886f3183631345da81070bce1a5c06d8b830242205a34bc33b00260ddc1aa45e78de634e460d86750a26116c67f844712c6019c51a43a5849e0e7c05e83350642038454a849903221bcc5da8cff076634ac267815f074a06a2085c24f04ae31140858a95093206443798ab48933145c1e7410b84ae311419a832f0a2604c41948181049e169c01e86790cea121c08586850d2e15342f389730932259a34bc6790cea291451b84998ba612622f3c257188a144c24385a7049e0ca419a8181065e04c408586850cf219d42f38b4501f63132342c6770cea236c24c8b468bcf19ac342410b807a19e433b86750cd622f445388eb11da238c2f382cf09de09f42a6848f0216190a346c59b1586110c2e1468b83620a1c24e81271a6a17fa344c7650d851a1614387348d07166c29145e78cf219d44ad41c383860064126449981f631621cfd049073d0f261e4896f129a04fc48643c98792270c09d8af487b70cec291439f86520cd40bf80bd067619e433b851706660e7c24c84d90b3e17142e18433001a00440e183db01b6056a24cc39f06520cd40bf80bd0676)) (q (ReplayFast.packedGroup 6 0x6cc06540c78366031a095c1b10255049e0d88126825306c4094463f8cde18fa321c66f0c8518f6337863c8c8319bc32046c58e361b12386c7650ea91b3e3b286ce8e031c3438046b98eb21ae2352c7590d491a4e3ac86928e771de439d474d8f121d32391c7890e451d4e3d087528ea31eb43a846b78ed61ada348c7810d21143e3b3850e8ebf1d84287475d8ebe143a3adc75d0a1d1c5e3ad850e862f1c5c18b47158e2a0c5a51bc33920b906560d68194832f06b40cb4199835a06620c9c1ad032503260d980c8833706b40cd49678a82259a171c67705c516360dd858c80eb005c03a40bd837202f21abc01906ad01ce0088072808b06cc0224a358ce643fa510c69d20e1036e0dd80da81b306ec06c435586720d5206bc1bb01ad05ee0db817a82ff06dc0bf43a7867a0e9a0d4c1b5035106960da81a48b3319ec2cc443d867e10f221dc33f08750d4e19c835286d30cec1b4436786760d9a21fc33f087d110619f844087470cf41d143ab867a0eaa09ac1b9026904c60dc813087530cf41d446498cee1922334c6750cd1182633c8608943b037c81c46678cea199a332c6750cc9198e33a86628c8f19dc323417d867205f236dc7890db5281e12386fd03d11c6618b850f214a1c62387c70f062d281618b871b0e31280612389ff83d61bf684586fc93ef067405849db80a60334044436b86760daa4d7c0dd033a43721b5c3f306d50d6619c839108560eb4221835892eb0334057473780b21cda4b9d07f0859086e106820b1ee5085e10b831d043508b6116869d09d925be4b78ca88def1eb437b49718672430242dc5a50a4508b611686790cea216a397c61920fa1cba127c6770cea093a379c29920b51bc637887030cee19d4379496f99ce097c6aa49678cee19d426985a10c4917c633c86750a260cbc190826b090a17c24b1c4c30855256e261842c845b19e433a895b18d608b24adc5cf0baa2ae219ac3350a2e0ccc06c800f01ad253623282570be1239e33b8675099a18923cbc76b0f2d216e42d8b2491c7238c6aa48db91ce236c68f49258cf619dc476ca650a9a29a2475c8eb040e083466448eba2123222473c3d707b2344a471cd1f08da34f246dc3d51a5d234e26d80e109a91c1638287030cee08b4382860f158922f633d8677007a2d243078aee8e1319dc33a87090e062bb43068aea914f1934447c0391103151401e48758c9a1862433c4c507251c2633b86750e122ba2430c5251a81205e87990e4900f00b465847a38f46205c69247a3900e1e8a42fcb3114ce157c595485b956e174459148598cf619e459f85d1157d205e68b84711881201e23684731891201622d85c28fef174482d47498e9230c43fb826119191fb60168c868f47350c2378c588f3f186483a842c8f0f03740ce811c8eeb1a7433d867515be157c57146ed8dda1864386879a8e871d643a1842c8e931fdc12f826318711d1e667833306420cbc1948c8710ce424239cca590c1e29d22e9c6770cea29ac534860f0c1a4132276c6790cea13b42e985d10b9e292a2e9c6750cf213b411685d314dd1cde0ce80b68e6b0f441c94733805a349a392cc9d04be3382388cd5b1a862a5468547099676183c59e47058cee08b4552860d15511c0e309861100711bce3788b290c1e2c9a378c6770cea2b74571860d15c11b9633b819115b2183456a46d18aba217c04c89948d37281c2ae8a048d1719d4519851707160f2c33d8a21146228142af86bc88030ccc048832104320e2c19482bb09b610043458a5515ba082c34d468b8716136c19a8091219a0f5c34d89bb013e295a200c38b09b60cd404890cd0cee19d4345820b07ae16dc5358a6914c6183c20046c7876e07dc34f46c3976e07dc6a446bd976e0edc6a446af942e183c51d46a997820edc6a8469fa0e607a234ec5630ac200f234dcc7b098a3562345cc7b055a3562342c85b10ea027c41d45e78132026c4c945b78cf619d44ed89d50abe26422d7cb15162615345134591832219ec33b8b070aba28842a68b0880e30fec33d867714ca27545968097110201c40378b070aae28c22c7c5b70a45163611b80d68a0715941c7867f0ed913b65278cdb14d90b8e1718646886b103c85b4425882e146a203c6730b1d0e9633b82910b7a18220c0c1b703010e7e11b81fe86270b4432042cb959a1a9a142cacd0f3905f600986f082b71284208851a829f065c2638adb0da1034e143849d0a1e1a6c09340bd894a04c2039c0d303b6013201cc285002a01cc02980910cee19d4403803d066a0ca401c802f019a0034449815b036608bc20680c912ea1a540be90cb0596053c3d68137160227d45a686c705d613dc0cc403980720cbc19486750cee144c05e8463167219e45aa83130cea19dc19a832f0a2604d44768039017a118c59c8015100e0ca45c48c1f01ce04844ba8c550e2605f2142c6770cea43940ad8974849f1684313415b817a00e433b86750a260cbc19484631672056c075824e82b719dc33a80390a2602f42318b390cf22d5419783290626307a05ec0730cf619e419a851706660ca400c80bd00a6016402d817f050a036c28b8333065207fc1e5815a850b0e0c29940bd8cee19d440380bd0019058e620812116f902f60b180390cee19d433c8b55066a144c19783290dca307c1c1813511da02f41d241638cee) (ReplayFast.packedGroup 6 0x3fa412f8e4115c6074436a4e418022007c6fe4d3b8a7a00644b88abb0a4a3fd412f86d71a6b074457141cf84be073a522c25f04851b5e00c825f0dab073c36a86d70dce40fc0f38a45048534be12f8ae294eb154453a4d258a4a31f259ec483022d1c4e3898b3d0a4e3e4a389c53d15761c4a632c4451d4d31061db83b11c712b8e0e481c7049207b412186fd03cd1c4e620871280e701cc5718c651f7e00b48094d23851e347e25481309a2708e42cc4c6598ca00b46898d178a4e3e5a689c53d19eb25c42928fc098cb1d542938ffc8eab14f44b88525202901ce57180730eaa009c0168abe958b00747644abf9cbe31942368abf1e7229b41d6817d0042376255fc01906721de40158eda8eab3ea410383eb0a4e3ffa1f5ce7f07d600a478843eb80320ce43bc8f5d179a3fca039c52500e60804571846d07d6009c01680cf8a4a149c72a8f9d019e3cbc38d8a6d0e7e1554373908f03d1033e29e90c1001616742e68f83157e17643aa853d218200146488c8f071e0e4c1db84b1019e38e255fc5cd04ae336c0ce8787022a129424143eb8a7a25c4013802d0483006419c8e611f1a2f3479d877900563b72039c5250a4e080429e8ae300e640047c990c1040e001473882411e9613041f58abf07220f441db8e410cfa2a7e00f8df287d72da47f142419ce214f4860859d1f2617347f1825f07d61764120875587a21cdc138848b0fd5090629e90c1000a33d4679838f07260edc2588e41019f2b140ee8595019e07ec12043eb9f263f8c12f81371ce214f4860800b0012167467a85cd08ca11c477f8737033a1e1c1f58117051609b4159875502ba1cb4861903f0c0e12a454f824280e70ce400c89711f563fd41038bcd1d023d7c3bc8f13003a382c0f1817d070601cc0e381c9009a0b6403d81fe99b73e0c1308ed092eb009c293802b1c723954768802100aa06744ba8dce957f149c1c984c11e951c4e7988713157e395a57dc63b09c61c62571c38b15f6336c69d8d3d1f7e081c7458ae319c3149c8054ae3803218ac575837507d22b8c1aa4cdb947a3274654c5270a4a403264ec3e70676042c575837506ae127c2928d3f0a352bee57d8abb18ca081c2938e7718ee322600f8dfa98ef0df45aa80730b32104c1b34c6f816e043c2434c6b803a3c12632c5271f352bee10085cd147a2aec59e82070a4e149473c8fe907e62bec12f90cf1ea6119426082a720b52cf651e85270a4a3e7255dc33b00322bac59e837508ca1cb455d8356989b426c32c4afb87e61cdc1b38afb219d31065e68f84957f0ce400c89710ef23e1455f8faa958b2b14614c1e1183709440e44713867200644b88f851f562f347988c1b0e262afe7698abf1d3d306e00c8091003637440f1817d070601340e38c01883616325fec339075a0edc0be8e3b1ba21c4c5f4c01d1da52f3600c8bc586b22e8637586ff14952e061db83b11c7239545bec01520812afe2388abe96d31cc4340872d207e292a5aac1e306fa14da5a9cc9b0a352cce39886810e5a40fc00c8a4a964b09b408a4b13964a1cc22b2c455166515262a485470aaa15940f386810edd2c0e1c18b12811f11f486b836908222c0c1b4408b811e00040454b498b4a2d2421e42d78c5e189416b8648851b0a3430443e787ce2d461bc8366967b0dd459e8366969b07a413ac6fd048909c613a831b04e12d2e15386b2969311dc28d4b4786f22c0a571cae307952d161ba8354968311548584b33966610fa59ec3d121120d5259dd08f1e5d2ce63168649063219a259ac43d1667000c8584b318b4a11023d0c05901ba1e840ce815f0dd605a4349806c9543104c2cc45d98e521cb43bf903f0e822a842ec4b2fa0fe10aa596c53d12e12cae861815e94df13045374b298c1214d2593c013009915261c785030e621524592c68103cd0dde009837721652c8e1b883668c570dd41b346298c5614743144b2180b21cdc0ce80af082a0fd2589c01321652aee3a08aba961300846b54b07804236aa1b0c3d306c12c1612f8a0092e725cc1c84b0386f6146a580c6cf062d2bee250848695db12c44d747559e9639c477f89af0eaa1cda575c37506d12a862fa8aa095c7005c859849f0a352b7e251860895b713047974acf819a01321acc01920aa19fc2608358958b0ac43224abf84c2298a55dc44308512ade0ce80ae85630ac455b46458b3a14f4317862d0cbe191419b4ab98836036255bc2b3066d1e163c290f70c7d2ad605d806a954310a41218443153f09242e34a85872629f623283d1219d29de260836706d20f442328a6f872641fc38d4a6d8982420438d4a6b8d261baa533c0551509298e224824b1579294e1538a06949f015400b83390019292e1538a47848a07a4522c249148307b40e54a3d8a7a216619d90c08f5b1d8c3da47a18e6e26bc100829903d51e2600c90b08eb30cec3ac47818032072a3bcc05901ba00323b5c361071e0db41d683548ecf0cec389476586ee012a3b0c4c1054e0e4c12387010e611d6600a87128eab12c439a471b898210b20a7c1ad029d1b462b186d082b319bc0ac40d38362034a2f8ca830be117fe42c803c862719bc18945fd8ce217fa0d7c6710bf905de0d7817682eb06bc0ba46578cda195a32cc66d0cb1194e33686528cab19b432a40c38366030a062c1b3018917ee33885fa8197)))) (q (q (ReplayFast.packedGroup 6 0x1e8602f8517144a018443b81e301b50c562bd8668836706cc3af875d0d0e1aac064831502551e4600c83548d9f273c09c8958808f011c14981348bb3129c24f83648aab169426880e1087d080e10180730ab6149c63885551f2e39cc104854907a63ff463b89fc8aab01cc29382030bb215241e985551f262a7c00881e31c81155603985d90a920f442938203219e0d9c232837d0d9e15545368791003e36fa3c8c073040617642a483d1219e11941b3837d0d9e15541bd8c710a4e2b6c1c884b1163625d42e687910f42121a59dc0b701622c8611a80da9637007c6c14adb8a4e1cc434081e712eb07dc3c8c01f1ade1d643a1c0291b5d1b3e19d80730a920f4463885271caa373c2aa8a6d1e5e25cc25886cf03ee38e400a8ada8d9f007476887590f4238e22aac555071a079c3a186ea8bb301cc63885250a4e080c2ad838b0402082472a8f9d0b3a1b3c7c9846d07a629bc7978f830f220e3c2ec8b2119b51e462938f9307a611b45378f2f076e25d2367c07318e2080c29382091caa08042ad85cd06762c6c36783d1219e0d9c232837b0f2229b47978737090d1e4672a83b717021e446374b1b80e60824293820318e239542ad8c771b9e0cec6478b1b04021c9c3478b3b179a3cbc5a38a76979b016400e8ed10eb2067471c80af03ee02e40354b3b8e621a04293807318e239542aa8b8103d2000c59d8adb8ef21daa4fec01f1bed25e600f80291b611b3e1c78c41002a1b3c59987591b9e1dae00e8ed08d9f149c56d8392843b0f4c1c7420380e6080c367821d0ed627f44bc4abb803e38124fec9fd03c62aec5a9c20916092aee7d28a4f804237523b5cf350ed63d624fec2a719c1087603982030d9e08744bccf871fde1dae10483d30a910876367801918e20ce410e81e30ed608242a483d31cf638143bc801d1e191dae72d8dd50ef2007476b46cf80320ce4085862b15d60dd41e8835706aa152424f840f04122d4a10ec0190672156c0e3821d193a396c7d2877900563b5a10ec62b06ea0d5429b840f1a25080e101821c86b306d40dd8053016108760398c71043a2aec1ac81e30d9e08242a483d30e53007c6f746cf8d9e01ca1acc019038e07b436782090a92079c1e986eb06b23d1a367cf8508da0f4c5378f2c843b2aec5e6821d03a2078c36b8c6a843b00645e68abb038e072464e82d91c9e31ac1c1804d019a0e7a101c0731576006419c8203043a1de414f82090a920f4c0148ef0853f3e140158ece843b31c473683d30a920824729420380e631c4292821d01ba2aec10181d103c61b5c12cc259005600746e84259960e3b4a101c5cd01ba04dc2ad8abb18e2149400c81c70392327467082d905360a7c25b872904c209643a48c2b185e30b4769846d07a615241008203062e13ac36786db032607543b589791dba094419b497981ba001c1c581fb046e38cc05983b709160fd420789fc8ed703740d0848b12f11ca600c81c90492327455d8ae304861be437f877f0cfe1ca45fe8ed3071e11c463947298dfe19fc37c87210ed512de725802b1cad08760398abb00320ce40068a4f00b208740e881e30dae124e6bf80211cad087600c81c70392327467081ed05b2395c7178e61179e2f4c14d829f03fe11b41e983b70b3a08744b9838f096e12cc39487270e5a1764390868f0e8209641b0806b08522814249840b0a1d338600c8ca9838e07240f6824916992c161538b048daf082436b4c9d803208246974c738ac6176a638c3d7041615223b5c46d07a61daa635cf31176300846dd4ac58c7e43dc85a407380e62ec421880110032149c6fd80211bf6340c6808fff011e31aa218cbb100e62b142938f8b1fce0e2c218802d1fe52cce0f1837d16aa071c1b3823915412b165d880730a4e31c45628f9b004a00b400f8e771ffe31dc6fd4ac58a4a2ec403985a5071617342188ac5166631cc1c783910962327480f83d51d2200ac79180df146e390c75c81f702d607a4535806c993b0cfc22a8357087e10ec1c080df091131ce29283ad02fa2d047138021203d2b161c584310a4a2b146394c718a4a149c1538c711f363d443aa80251ced31c6153838b086231c4639d01f1eda1d540138e9098e30a9c562c5a5067e2a5422a835707060dfc1c08c71087e038406f8ac51b8d31c62688c790a3510c619f862b15d60dd41ab83550862103c1e58a3707f12ec60398baf8b4a0cfc83d4abf84c2091a3c8ce3900a639521dec33f07791d5619f90d4819f069405b407380e6033c3aa8ce11f7e00643c881e3003e38723c8cd2f1ff11d5606787910eaa149c6548a3d005a3ff23aac53d12e2327401687548f23033c68b853d019e33d236acbb1175e0cda322cc7318e20cda1f5c791080d033e03980cf0c8a0fac36a80110a4e322236ac5270daa078c64446d59a5e3f9a1f5c6451576009401683ea8c8b149c7cd8abb1f52009c55f40cf8daa00b406742418b3a170431640cf8daa01cc12085270a4a19140678ac983c61c4e0108dce8c8b14f400290c11f39033e12085250a4e11b41ad8027019e3e740e382310a7a43047c181c904a2071c0f681e70dd240fc3759055049210a4122842d08860a642588ac9191e1912120c53d12e2149401382408dab14f403987131a761b542938525200243040028e4103c62a7a720cd2f1fc51b5651e85270a4a) (q (ReplayFast.packedGroup 6 0x341a461c8c31931235628b8a0b0795230e00a801920a22ed44a847a1892a1ccc2928d5c8d8303cc19081a5065e0ca40a380e102aa351c67887a10d1a095436047a199e2351c0798513065e0c8413784871ac2098423889348d83144c22e8d5d0b5616b449545cb81e6144c197813109de03cc19081a5026e1ccc24a8c990cf619e428b86c10796172c2d5863f0f4e1a240ba817701ce03ac1db88d71186153487688b68b9703cc19081a503521b0428b83cb1932144c3d08a0d003209345da84631522172c46a4a0d8a2e0f2c02c849502c60cec64c800d0eaa05543548a0d02160932506c5131aba11744fec5ad15211e860798321034a06a402c86c10a2e0f2c33d867913fa43b43d049fd892a058c19d867b0cf22f040aa815700191e8633d867902ae326439983b701e60c840d281a900b212540b1833b0a260ccc1978329001a1d540e381551a8e0954678868d090e358423887a082af070429a41558cee19d40ab81550c511b06277816901e60c840d28137092a017c0bb86c10d121a1c3d3863f0b4e16ac2d680f3064206940d480590e66058c33d8517065e0ca44fe8a39078e005c04280a306ce0d2c12a8a0d153128e600a808c93fb03cc19081a50352016424a89fd1472005451dc1630676003251cc0f3064206940d480590cee19d4289832f0652000c0ab815501c2021c314825508ba033461288c5144f04845c649fd80be024433d8513065e0ca403d8a2701c227f412a845d008a2a62513c517141728dc1e349fd8a260cbc19480e104aa11744314919923201ec41948db82ee011434386c0900f223c3994159850e12740ac47a3853228020c8ccb503211c9633d86770b5e289c51d854b147116be0f6867b0cee40cc2d744958e661254293816302161b962928d06892b1ccc0b18a87188a145c08583c70cf619e4299837d065e14d43058c990cee144c19483210dca167c12685c3026a06f40e082b7092a234c26d8b7502320ef43a48705976a2ac4559854d141d12565438c45092a29ea372c163150e311428b810b078e182c64c867709aa1b9425f85f11a860644392860d15651b960b18a87188a145c08583c719321e8c372870507622744648825f19ad1e8e30583b88e67058c33d86790a660df45c1801f19491a3633c86770d1917c669c83b119f5174e3ca86e703d2155c30b4583855a07aa0b1c67b0cf214d40f189fd0b06058c822458393fa17c43994163993227f42f8858302c619ec33c88db09b614d40f190e30cee174c15684c515e6151445e45d3803e2dc22c1c5f113fa326433d86750a2e0ccc19083f70426160c3d188070ba633222f8c5f113fa326428b83f720a61e8c40388db805a32f2403c3330642084c33d8677141600b45328a691a36153463747a39932201c46d8bec8be327f401f816393fa19ec33c85170a260cbc19085350a66078c1c4833900321de43aa8135090a09ac2f887a30e9223240168163182127f664a86790cf614d40f189fc99ef19ec33b8a6918df2c4c2a58a649417282c63749f780b227da64ccc991a6234ac0858cf69a5f12041364d278a2e01fc1e54d1795e604e44b64cb9855228025e7cbcf1aa128ae5158b18962b32e4197832906660c848438cc70cf619dc2898cc308b6111c5118b0f962215345874a0d8a9a2832372c67703222c5430786e48b5f19ec33b85ae976b0ccc197832906422ed41db8bab07622ed667f83b3176933d628b833306420fe410c869a93b7003c4ed4a2b8cf219dc58e854d14553386260842a99b7080405b4cb5807a152c01c479f8c9a1e7a4d3c9b9134e03ec4554cb18c1a270a52ac77514a9327602b83c3074d1fb62a7854d15b11a2e28b83c706660c8410c83f90d162494105810b004e32f2345c517078e0eb41998321065e0ca44758b1302161fb465e45918a2e0ccc19481ff07961a2c4928591176e082c5d24591876e07dc2c88cc88d870ccc19481ff07ae3324361884d0136280a63bcd55034e34f25b3c63b0e31238e5cc801d16cd1c26289848311c61c246ac4c738aae079a637c8eb17d930ae33d86750a7a30ac2be4c2f875a1a5c5e74c2b8cf619d4199832107e614f4109857e97fb0ca4029805902fd2f860c0815c97a719dc33a832909ae42343144bcf9a6e0ec46874bcd8c9a354a5c0d07902ed296652c8cfb089230325bac42f09a92d1e33c86770b36170c2218cc3158632d2589cb13071d29865308cc892cf19ec33a83330642085410983f10af9093e1948321049e259c15a48e78b4a239a376c6ed03d52c7e1548ce694e319fc1c847398cf619dc39c46e18cee22f42af8a7114ad0cd619d85170666035c19a86e0807700ec06d4b1ba1ee1d6a538c55f14e1273e1d684430f11217e4e7867b0cf219d442f4a718c1e29c256dca591a82111c60f4a59888a112c60b4a5594aa19ec33a8a5914b929ee3a4870494e7350c3268d4694c3334c3268cce94b3157452c4a339272078c658801f171928c6197832104dd289625f897293fb00845ba480787ae0f4c5f045d386660cbc194832113fa1fb450585d3100d282e105820917a927f665e8b1f0ba6349a200ccd308022fd234dc67b0cea1a6a3d9c7770f65273e34e867b0cf219d4539855d14f525d62ae8a608d3725d434d8a0a92eb1a7433d86751462157c519473b8e761eca43bc2a9140d) (ReplayFast.packedGroup 6 0x9bc1998caf0e92323465690930b9e1b0a0acc0f3100e01f40a380710576036464c87330cf219d41978321077204dc2ff820302b2168413585ec82b3144c19780f30262201c03e814700e20aec06c805f092a19dc19084870d3609bc5af8ced18420564179827d091e1ebc34488e101ee278a3d7c90301ee2282344c733092a19ec33582d109de05dc35d86890f560c5c32b86550a02162c4f0448f85e613e407f80fb0cae22cc44a87af05a213bc5c041598576017c0a3807d100e125433b8159091e13e444d8817135a03e4465489b91ee03e444d48178e66125433d866b05a213bc0bb86bb20f21eac3ad86570ca60be42c489aa82b32b0449a88c914c605622ffc513065e1ccc33b8321180a205c243826f199e173c2ff481786420ca419783332122330c33c86750b422d1c2f685eb199a16be12b846514c50ee6079880700fa051c03882bb0f42036624a86790cea334c51d83b911a6058464288171a8e22ec06c894d092a351c51d88d31932058c06c8465219e0f443b08cf081b332642608733092a058c28b8333085a29bc536873f07a20eb461786e7010e16bc06c8cdb03cd22ee24a8d471932058c28984871ac2433c2e783d114dd205e1dc849502c6069c6b085d102c6069c24a8cd30e6619ec33b832f064203841cc826f19e22aa4553854d140d1b0e1258a808bff174456085450bfd1aa64aa89cb02722b5215dc14700e228ec03e86a911a60ee40b082ba8d530ccc19481ff065e1b0c2ce86a88d87058c0a38071147601f43618333065207fc33c86770a260cbc0e582550b86042c22d47a1865219dc33a832102a51b0e2d2815702a20ccc19481ff0cf219dc19784330b861aa612a81ca82a319dc33a8329064205420abc0e109a2057a038c163000e03cc403807d028e01c40ab869d00b20cd43548c2b0b230ccc19481ff0e66145c19083f9043216445c88bed19ea07dc5ec45918a2e0f2c3998c990d861642354c333065207fc28b83cb0e66058c64c8321076e2e4461583f90432164445d86bc8d3b0ccc19481ff0a2e0f2c39986770cea412431484d70d521a74367c67b0cee1e8436787ed15ad1b3e33d86770d9e15344e6813912ad1e8650a891302722602354c163034e0ccc19481ff0a2e0f2c399832f064231846408179173a17440fb826f141d1a7628b83cb0e66058c64c83b7176a1a5c471469b99321ccc6a182031985055e0ab82bb892a2f0464c86a909b6321428b83cb0e660ccc194832103fe334c15d872503ee16dc09f8a1480e3125402980710802008c5fa45b791e2261409e897e880330ac0b1414d8b4a054a038c05300aa32643998163029a100403888168803053433b867506520c84211815389ae054615a8628829b145c1fc849508023262038c055007e014c19983210432145c1fc805500fa201c3998c99029a07b403b81510b6e2f540c2807118c2157c67b41518e6619ec33b869d0aba29d43d0414d86660c8410c851707f21ccc0b1869b029a229445d414d86660c8410c851707f21ccc49285531441051e1948147029a05440a990c891771a7450487a082a319dc33a83290c520544864481798ee01cc66447a18cf61a744ba414d828e058c19d86770cea1e84314800d0652053486447a182c60cec19490c50019051e19490c9028e1ccc2a990e50f42020c399849502c600745c686970d811e860a38513065e03cc0988495184a205c0b185170f42229608583c6902f1ccc24a81630cf6152c6178a2711751e86399867b0f3b151451441578e66125464c851706660ca402a805919a607fc1e580d70d522f045fa814b83ee260442681498132025c5894147900e1ccc24a8c990cee145c1998329028e28ec02a8cd303fe0f2c3548bc103ee28b20a3c6770a260cbc19480e1184a351c67881470d1a357412a845d0496112454e41479a8e03cc33b8513065e0c842438d6104de11c42e88ac080fb03cc0b1833b0cee19d419081a9034a016403e8157028e05240a58629001a125433b83291a4e205c2e58bcf11b206046128121001e2e322e5c329002e06020abc1630216172c03e80f3064206940d48059092a19dc28b8513065e0f1c0ab8a3b01c205540988c2508b62f3c46c80e716211b062938d0e82af144c19780f30262145c1e3807d0cf619e433b86c111b21e740ab8a928f3b19dc289824901ca093460f84630b622c42360cc99002a2ed22e5c07d01e60c840d281a900b21ccc24a81630676326433b85170a260cbc16783c712b22f3c1d88bb502aa00340988c0d001e22940908b7a859f042c0b1407d81e60c840d281a900b212542e582cf05a21b043d08a3b00fa235400c8c99002a070c5da89128b9703cc19081a503520164403849502c6326433c86770a260cbc2e586c1147623543d0807d0f3a16742e1810b08b6069c1378015176a1d24499479d8b4e058c461810b026e12542898bcf1a1e255427a84e30c7e1e743a884c70846309422d844712a1230e24a81630cf219dc26a81a7152a167c6b08bcf0b86173c5ba895280fb03cc19081a9034a016451d88d50e66125433d86770cea0ca440b8149029606043148a37001e01f46128bcf171a048446b854d116d1e860798321034a19dc33a87a1118605240a5862891871e8407983210352125436081a500b228ec46a88c3088616ac2aa8adb0032))) (q (q (ReplayFast.packedGroup 6 0x19343888d0b0846042c24140d99466229c6ad40a588ca28cc33c86750bda095c0528ccd19d6437c5418d40814b19e433a85ed06520c8415b855b0cee0ccc19785c308860854541826b168e044c08880a501b213641cc8a5681b300fc19e8513065201740ae818114ce116a054c73900790296541855b041240a45618c8c80e30f0c0be406f87de0eaa01fc1c3007e00540528163007e01c403785a519320c845da89390382093482880d90aaa11f40d28146814b006401f40718a2e0f2c00b83c680df00fc00a803f0cf619e403781bf0a6901be01f806f0e6601c405281f700322c52052c7330cf619dc3ce8a2c80e300fc03787330322058c64c867b174a01c40a68c2b176d01c61908333065e0ca436a867b0cee144c00c8bab172a116c2238b0e80df058c64c810b176900fe038806f007e1ccc0b1833b19320ccc197832906420034052805300b207fc09083b702f22ed434b80a909ae1b5426087248153058c289832f08fa435c0548135022d04860b1833b007e003405280590246148c20083330652014c0ff8bfd0e6601c40c8806f193219ec09090d7143a02a431186cf173a31ec63081f7029904860378163007e0cec00680a500b2048c517840106660ca402981ff0e6601c40c88c990cf6135c392903d029605340fb8120829b0aec514414b9986130463041238cee19d41948321029902960b18c2b0149048664c8733174a080c5de40a5807e01bc052833306420864399816319320ca43b3833503fe16441db8a090d7a2e941058b90814b058c037851707f2435c3d0407182c6145c452406f807e01bc3998c9908023144052807111aa0bcc5e440a580de1ccc0b18c990762042c61e407180de00fc51d840118a230d464c851706660c84038805317920fe410c83d70416297a038c73303220c8401f8a3b00e2069433d867906660ca40ff817f0d3a28aa038c06f186a1ccc0b18c990a2e0ccc194832100aa01641e58b9903fe06a419a8bc9076e052a01fc06f19321ccc28b8513014a0f2c038803f187203846248121216211743468c59040630d2090c06f0e66149c61e40a580e201bc61c803f014a30d201fc06f007e30c2052c06f19321ccc33c8675077a31245fc820318b216842f683b90d1a095c2328a6318a901c633b867506520c8406f80dd02a501be3998495193219ec33c86770cd6144c199832f065203cc038827d196a0ebc1da80a508d604845a18b4f0a9e290c0ff801502aa27cc0d6806f147605441de8487026217340d3848f092e048c59b8c09182e2b0c22e406f80e2048433c867702aa27cc0b1846b06660ca4399827d0cf62d3c2a78a4303fe30ac190805300de0d3c10c889117da025c53c415581e611ac33b867900e2048419983290e6609f433d8b4f0a9e290c0ff8015064206941fd8155147504860b1867b16aa058c079846b0cf201c4052867b04fa1ccc2a58b3f066630ac64c83b1075a144c1978321210a069c0908b7b170a1e441b1821510bd04860d880f30cf201c433d827d0e66152c64c83b5075e32d424a866b0242049416789ed01ee123c56385cd14610b3e079846b0cf201c433d827d0e66152c19983290aae28fc0ff8c9907620b3c606448f8a020be4863446b84fa01c40798733092a058c289832f185e42145c681a7024230920d3c67b0cf219dc472854b11d10296399827d196a02942ea85cd00e203cc33c8677065e0c840d3854b04de2b2a0d3c73304fa32d405285d50b9a01c4079867b0cf20cbc1908273158d0296232827d0e6612540b180a508d6123c0d3810b13a1123e6a383b91a85029624a8465091e058c867873304fa32d427c8c99076a0edc1d780710cf219dc33585170ec61d7c3da86870ca6195c2ad831105f20bdc1fc8091018e16c42a58a79014a22422d8c67b0cf227b4051888c891f2d841dc8b5e84fb058c28b88a504f90ee633c8675214d054633b867506520c840a9843702a10d3e2ad80710a2e0ccc19083f90432217a179c3d70d150b3e19081a9034a055451b42bb8aba157c589427d80e219ec33c8b190e6619dc2a28b1c83871ccc24a82cf0d81056629386e4828f058c61580010a2e0ccc19080150022036c2c8807d842a02ba038c071100e03cc24a85170a260cbc190814700fa00641e381c30b361674243826f1ac22f3c0ac41c38cf219dc289880480fb058c0e18071028e09f4001800100fa058c19d86790cea16842f6852317a60aec2e5815f0c46057215dc14704fa168433a86790bd611942f682570e66326415d83b10be2335c6838a6318190aee0a387330576149c68342bb8a26116428b83c70cee0cbc194825514b227f4588427d892a19dc28b8513065e0ca46ae8d47059e0f1c22c8d0f179e111458885ad04aa2a420e1c10b06420cbc079826f028e01f44038c990e66145c1e381c307621b920e1c51308b203cc24381591a86415c4e48b0b01fe2ab20acc5cf0ba22aba0a3c321065e03cc0b181a704de01c43998c990cf619dc28b8749028e2a541e3801503861c120a3c0f302c6069c3a48321065e09bc03887331932145c1948255002a006482883cb03022ed45568a7f126616c40758c1e81b3000c0b1851306d210f41a7846280e301f440380f302c619e433b814700e20aec06c8a3b02b2069c0ab85a502a200fc21984370b860cbc19482550642) (ReplayFast.packedGroup 6 0x52e0da81b70c26183c0a546bd836a06dc3068147828e270234ec017010d1a6e6368b9b076e31d2346c2ab098a219c326872e8d1719940ea86688107020c0c0445788ae02a2344c3690822433a33dc3a9081e0eaa33cc33f21e119de001800121b519d62a082d68cd71144859462f888e10aa312c53f07550d5e19c83568c4710ac83a86168bff0dd429b45fb8a320f1c2e745f18006021a2e7c1bb036e005404345cb8a4e319a2dcc32d036a0c7c0dc81151a5e045a2bec65b0af916ce0da81b904ae097408d8bc68b6311c482d459188ca045a2c6cce90a5233522b6c5291875155e0dd81b5016115560dd81b507de02c22a8cc670a4e31d22a7c1bb036e01d465b8527198912660da81b901be12622a3c6010b89146e0ba8197159a1aea23ec01508f9145e35584ea8a270b4431f450d864e0c7c15b44ed8c0214e224ac3d1016111f65cf801f00222d92235c02d1759109602c819d01ba2f82200c37d06cd0fee024804f083e1632131cc9704c6310a1f5c22f081a101a1eec287093a04a487d80c8877f0cfc19d833d07ee144424143b986760cf420883f687330ce419e83c6872f009400d8dd083fb129c24f836883f707ec0fe80a486e7016c1f783a6869f105406d433780222cca19ac6290c5e16743244333803242c43c884a7082202a2197c3670222433a194cb1b0c7d0c8600881df038d0bce00881df03910b860e382d903910b7616981ca859f133459841118942044215fc37301510af6262861885630adc0ae4281804200b46e9427d893e02a212dc4cd0751093e02980cd001e276c043824d85be4322116c05b03e315041d441d58a7a43020e1c5090a16143430782ed1589070606f847f0b4610f20dfc3bf140a096c0ea41b1850216b42fd41ad85c2191a0d3c23f01b5064625084ad023105fe257813082f315b42cc41638b32056e323853d02b3430432441558902433a047c5b905ba148c29e8646807300e4047415380722caa0a8c0391691053601c82b0822300e4212410b8072056a06cc039215502a601c851a814b00e419b403f857a0c6415f4039807202942ce803f0cf619e429a81e3195a007c5c4403f8a4a02a401c80a50b3a00fc2a0824f11ce144c19783211a9a352c2948cff021643844b3826d090613b2054c03f0072150433d86750221029601f80390a8219dc33a83290642189431384d3056900e601f80a50a3a19ec33a8111007100f603d804c807302a401c803d0a8a029406c80a90b3624ba06cc32906420adc0548039007a03642a28d4a81b328cc0548039029a036431990d9198d05360aa8d4881b302a433a8333064203646668215195a082452e40d98cf219d40548aff0b5200e2054ca330cf619dc199832906420adc06c8151198e3394154815302a2331c51980a501523394154814d0b36352c1948321056e19e4197860d20c216cc12a8a8e82a30294054832906420adc2cd8a3302c60544307803f0cf60ccc19481590aa6154450c8ad7078607fa0b1c54502a3029405481510b361494873415182c6036605280a90b3640d2054c0a91aaa03642e885cf02f235240a6842314660ca419082b702a2416c25885270e12042c68140d982f203640548d490cf219dc1948321056e151457e4179946602a458f8a6081b302a45308a33163e02a46aa814d146619ec33c83290642036430682b702a22bdc2e787f681b319ec33b832906420362054ca61146600fc33d8329064219346a682b702a20aa40bc860d0a8a22f40548775072a154456b40a986660c84519864d1a9a05e42a28329056e0854054417994c228cc0a882a902c70ca419082b70cf619dc199815395f2157c10a8a5a829b02945198163029a167c2d1817902a635243268d4c82f32f346ad415382c602940a685a314c228cc0a882a90c66054a0a8c15119cd054e1948321014a053415b85a302c619ec33b8333065e2be410a826d14b62aa42af896e829b058c0528d3902a605320b1c0a5146600e40b1859b0b4635043198d3882c7223c49741558c66354a0a9c59b10c105463268cec829b29cc69e414b9a2e27a20a3c13b1295029601f867b0cea029429f811192ce15fa052c111014a35246638a3306660ca41908ce5056e0aa410a8a54822302945198cc706520c8467282b705520442090ca5b14ba183452b41119a9200fc19e86770cea0ccc190821521c2297452d860d0a460e8437040a5807e0cf42918a33014a0ca419082b7024200fc33d86790cee14fc6738cc9055204443198d530b8a051c8768a18828f1514088c0a5007e14fc6648a3319ce0aa41948321056e048433b8333143607fc33b8a33055219ec57c8111007e14fc1e18b6c82471ecc2034121807e19ec33b81210a7e339c66482a903e2048c57c87ed072e0e6c3788af309e619dc33d8af9080600fc29f838b20da296c47583eb07b9048e01f867b0a9a155c01e8ad70c1a0e6c45e4121807e0cf429140a5807e0cf42918a33014a04843068880824300e451980a50e0600fc33d867706520c8415b8af90aba2b841cb81118a8e2b6206cc2b715f102962928a330cf219dc33a80a50bd603642e185c508860924088812119da0aa482f85270e21048633a86790bd6156c01f833d06660cbc190864d032209b410a822d02270e5c29141118ab629843a340a5814a149c4478a330a26)) (q (ReplayFast.packedGroup 6 0x20fc0d58519066216642b784bd13a602d44c984050bce0ba45ab86c2844f06cc14181bb036a04e441f822b006a0b140d58519066219b41768265140a0c5c0b587b7020e032c283840d0cb227942ad859882f306d40628139037620fc3eb81b3018206ac0db8327044e05e4187827b050e09fc4d489e7134614b44f2840d0ae20f241d285cd0bc6277c27c86570f6a1d8c2d485e18b7a19221d2c1b5036e04e43eb8571079206ec41f840d058a14540d583a5051a16a44f486290b4e357c31f87a50f4e1ddc3b1865107d515c628a831f0bc21a2c1464179818a04e40da87d7018206dc0bc82e905ce0bb44c989a9079212f44f2857113d21b3c31b8639865a0c7c13646378cb615162a28d4e8ae30c9c323851781fe192225ec519066215c42cc4179818a04e411381bb036a20fc06081ab036e0c9c28c8331097a088c117899313ca05e42cc852f0ab615cc2b889c513a60f2419a840b09fa191c32c85a90f5912f60628139044e06ec0da883f058a06cc0d584eb062e1aac08384b5138a12f429889e689f718fc4f444bd818a04e40da81b3037620fc0d58227058a13ac3558317020e12d44e2852f13ca28143d4878f064e12f432485a70bf912f606282c5027203040da81b70b5227a4189863f0b5a15344d181bd0b6d12d601b840b08eb04ac161c16b0195089e0da86730ce2279429689e6818b06cc0dd81b5035606dc1938905105a0bac062896d0c92089c2de85bb125a2584160827f01d2125c5ac8265122214b44b4822f09d61aac09580370a62253a132c0350456145c0954227836e03144b681b312d60a1c24e81b712d619c419386470c92169c0da890505d606ec41687cd0356146419881d50bfa16643c78969045e281416182c1122a43b449640ff863e1874341868a818b06d40db890505d606ec41681b30a3218c416380c512d60a1c24e80ff0c5209941138223045e245449189690ae2344a132c49d050e19bc0db832d03560c9c502878f0bfa169c2d68255125903fe0db81b501820c7c6a780ff0cca0f240da81b7120a140433781bb105a06ac1328969045e103450287190f1e18e42fe4265836a06dc48285010cde06ec41681ab0a320cc42cc855b0cb21ec43da87b7214228142fe82230c72248c3b18573080a257a07fc66f036e06ec41680c1036a06ac28c85cd035e1e0c3c787ab140a089c111822f122a248c4b48d130ae2156c32a83c8818b18c40d980c50c5203046a781b7037620b40da80ff12d2152c3548121171600dc01a894f0a622442090c1bb0a3206e40908531070641a40244121837606e40f1805081ff06dc0dd882d037214b4295891101f7014401a8b8a818b18c428a832d063e031433486650c1214f42ce862c818b0b1c33781b5036e241417581bb105a06cc06081ab0a320cc40dc85cd0bc2177c49b811b01ee09ec62d865b0b3225a4619822f054e1c3c3838264818306d40db831f0372182c0628665024217842ef811b018211d415681b301f604e44b2893701fe30ca07dc1b50372046c4d489df01f630ca23ac1b50372046c193860b0c8e26ec5798ae9154a03fc62586330c02314a060c60b063e19942e68667064e191c0da81ab037212d426184bd09f618d40a3866f018204ec35789a7137212443ae874d08e9030633781b50372046c0dd81ab036e23e44118931128603dc13d82f1092211d4625874f0e9618dc358870f0e2e030409444fb836a06dc3704121818a0c9c3058647036a06dc09084fb0dc304fc09e8611121513ee305831f0cca173433381bb036e1af427d86af0276208c2068405128e15bc49f44fb89f618d236ac1bb036a20e411789bc8d7b06d40db89bf027625220a3c1b5036e051a357c1bb036a20e42068405137a15bc4da4635836a06dc0dc889d027622aa27dc4bd096a0a960d5814a853b01140b581268243182c18f80c50cca173433383270c8e06d40db812105560a74152863509f625ac09c89e689f706cc2e681bb035606dc3388287093a06bc3c1878b0f1e1c1c3bb8a050d5e052c35e813909fe13ec0c4882d12be259413282230af617a448d46bd8ab606ec0da883f07d6088c4f2857113251abe2ad81bb036a1abc09c883f07d610144f2856f13a51abe2ad81bb036e20b41f5840512d215bc4af4635855a0c9c3058647036a06dc2d4896d0c6a33122d4c13909de27a20d9c1b5036e06e445781391145052e3388287093a428a090c55b037606d40d581b7037226ec4378af3128a2344578866f09de0a1c24e81af0f161e343bb83eb15de15bc56e84ff080a1d8a062c3270c16191c0dd81b5035606dc28c81b9079219b40a586bd137621bc579894511a2140427786d50b52089c117822b04461abc57789f90242344c296852f0ae62bc45688add093a00dc20580990ebe06cc343816b018916a60db8945064e182c3238af309de0b440da89bb0a020be40dc88d1037621bc33681ab0dc228143c786e515de16a4578852b15a2102c24d87188b530c9c305864715e606e4468849d0b5217f2372c1ab140a1df40dd83eb10dd1b860da89bb0a0206e446881bb10de19b40d58283050e27e4578852d15de1034298840715a21dec24d87628dab0c9c3058647036a06dc1e4814b0d7a1464198855b0b322bbc2af81210d9f0cc418f82148d87032434387148d8303dc13d8b010335) (ReplayFast.packedGroup 6 0x15040adc6830c9218b2095c0d30daa06d44de80c50c6a03ec35e849d050e06dc47c84e5037620e43e880c10ab6049c1f581470ef61dcc168810721ee056c18985ab0b5a152c2a689b7133a26cc09585b682431464198856f0b3103ee0c481b501a61f4406281b70242061c07d84f109ea26e413283c8831306d406987d1018206dc193866d0cde2d8c1e485171381061e0da80d3036e1f440628635092e124424d89b7137226c413283c902e614ac36a81b5137a04840dd883906620c7c2988977006a032c083877b080e156c2af8215131d05ce0da81bb107206dc47c851900be018c26589b2824306d40dd8839081a102c4de852b136103ee06281b5036e034c47c84e5037620e431a81ab0ec61d6c28787a70dbe41e484f86bf0d6203ec4de852d0a5625dc4d8822b050612d207dc0c5036a06dc06988f909ca06ec41c863501820c9c28c8587045e03ec2d38649028e0c4c2a5854d136616dc09089b70256267413f90bd096a017c26589b0825706d40dd88390256017c0658035037a25da095c519079e06f41a58536824306d40dd88390b6a26740de8977006a0a0c0ec40fb836a06dc47c83270a26270432485bb136e039c22785271831034e0628635037606d40d581b7064e04ec27b882302560f2433680fb128e103406986470c920cd42d3854102421af42dd85bd1282249c26f849701d21d6c609909f09821132090c1b7018a04ec07d84f7036a04ac1e4866d064e034c32485a70c8e0cd42a08635050e12742fa81bb036e208c4a3840d0356146429985fd0f1a1d8c27084df127a1b4c4a040d3837606dc062813b104603ec4a3840d045e06d409583c90cda034c27b8635018206ac0a3862909c6353c2a5893d02421af4143849d0e321d8c31d878d0bf904860dd81b7104604845c58037006a24ec298890e8247048c32c4171864e14f419a40fb836a06dc09583c90cda034c0dd80c50276208c3e584f70c6a030428c8331037216642ad81270cb2051c31487b10f6a1edc2718d4f214205c435e852d0a5603ec4874171837606dc41181ab050e12742fe87630c761014502893f044615cc48e412b81a606ec0db80c50276208c3e584f70182145419681b503561464198812b128e166425e856f0ad2049c48e893f016a05c40a38223012e10145f38bf30cde196c0ea8bf10c122fbc35e85f70bf22d9a095c1b7018a04ec3e586350182145419681b5063e06e40b9812b0d7a15c41328931023603dc62d865b044d04ae2ad81bb036e04ec411840d045e19cc27b86350356127409581b70f96138c093894a82e7031409d81b701a60c7c33486670b9a05cc35e818709c6252c30e8170830f031431a81bb036e04ec411840d09ee0a920b9c31f0cd206ec0db813b1046103411786730f9613dc31a81b503560c9c0dc857104ca24c408d894301ee09ec62584910c0219246298afb028d05c60db87cb064e138c26f894b128205662c7864882571d8c3bd840681a706ec0db80c50276208c3e58635036a0c4417c818b030e0bd417883c9123a24c425e8571128e1af4206803107b903160da81b7018a26ec0698aef02560be417a83c9097a295a095c1b7018a25140da89bb0fe2146419880d315de16640938d1705a213bc2ad81b911a204ac578849d050e05640dd886f018206ac0b883c90a0219643da87b70ec62814202822315ba15cc52b41718a320cc42cc81bb10de06d44dd81ab097a15bc52b8add044613fc202871882b71e142fe4127864e056a069c1b9018a23440958af1093a0a1c0ac81b7128a06ec43781b5137606ac193822f081a034c68b86470c9205cc09382c9059a05b40b88a8d142e43f401a81bd13f105ce3f881b5137606dc17c80ff0791049e0c4840d045e1c6418b816f02e6041c5ae8045030a049a0c4c22f0311034e117849d050e0b440698189831e06340c48317020e2d7414e40d385a213bc206822f093a0a1c38c850f0316061c35f804502d6034a095c159018a1fc40dc88d1036e25140dd886f036a26ec0608515065a06ac19382c302560a0c13d827f13f22a94546852d0ae22bbc1e4840d0a0206cc32486090a62345c2e68ad109de126c24741b3837223440db8945036a26ec0d585a70b7e16f45728d1709d2125c1944159818a1fc40da89bb018206dc193866d0cde2d8c1e48d170c3a0562095c0c5061e0b0c09581b911a206ec43781ab09d61b6c0d989f9006a07620d9c0c5061e0b0c09581b2861f1fc40da89bb036e0be417883c90ae22a92161c1b7018a25140da89bb064e0b241688a8d0bc2345a0d9c1b911a206dc4a281bb10de06ac18b81790a622b420bccb5d020e126c25a412b837621bc115822f13f214b457740c5818206ec0da81ab036e06cc0628139058a1f5c41f812b0a0a142c28484970922126c24e89dd13be27144f3817904ca0f24161830f140a08ac117897b0a5e2792187c1b5050614c44bd42c38a2a0cb40da87b70f52195c2e686090b4e16ec27d42658a2a0cb418f85df044f1a2c3044179836a1f5c0db82e705da26a42b883c8825706d40628139037620fc3eb82c5036603040d581b702f225ec01a822b0506089c1e4830f13ca19cc206826505ce26a42b889e70256032c34c86db017d04ae141822b006a05ac09586ad0dba02fa132c283045600d418b8265020e0b0a187c1bb036a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c4e68bcb01970d641e540bf8c6218a41e88035036a06dc0b08515065a06ec32d853d18fe18b42ce8c630c1202fc5e580b5097a317431c825f135502fe0da81b702c200d463e832d036a0c9c05f80c5097a265c2d682551319031619681b5064e27b42d68255134902fe19681bb036a0c9c04d88410b5a095441b4045806a06d40db81610376146419888f9120a1f2440c8045120e1664093890b0c22320c31484bd0ade0312022c1b5036e241447c8161006a31d428c831f008a31e405f890b0c22152c2a68c8311fa23c431486690b4218b42a08c6d0796317c03b80cb07a20f5c2ab8bca819706ec0da81b70a3223fc58983f9018f080405740bf836a06dc0b0803518ea011463c87c9064e191c32480ff121a0cd42af855d0a8231b42a48c5e808b06dc0da803502c2011405f890a818b23cc05a88ff0183026c5e540bf864e191c29e8649036e06d43e481b9112a023c2c788f5120203a45fd40458b0e06d40db890511f2058401a8c750a2a0cb431886110a9a320c47886290cb614f4316859d0c1231f448485ad21da23d201ac1bb036a06dc06080c5018e04fc09e8819017e241c117840d01f600d42ad804507920bb40914045806a156c07d81b7018a031c09f81bb036a04f440c80bf120e103433987c903560c9c09583eb0ef61d8c27184df1216240432386490c3a163a01ac0fb036e0314063813f037606d409e8819017e241c206822f0ce61f240dc88950182145419683270a320114324890b09c60b1c01a83c90c520bb46a78d570a96157447e88ff0196125c248849b093a240448188fb12120d2c30485dd02260f1a065c1b5037206dc44a851503561c5c38c87ab04f60a1c32b88f7121217341464035836e0314063813f036a04f408388f5064e192448582c709c603ec0dd8819017e241c206822f0ce606e444a80c10356146418f86690cce04ac2d0862d0eb61d7c2a090f70d0e19042a5854d11fa16dc1e5805f037a032c01a88ee820f031c0da80c5027e04f40db83270c92242c16384e301f606ec40c80bf120e103411786730f9206e444a81ab063e09fc08386690b9a04ac3ae871921420b9c0d888f70ae22422095c1b7036a1f240dc88950922127448182651211041e06280c7027e06d40db813d064e192448580bf120e03043148544808b03ec0db80c5018e04fc0dd81b5027a206405f8907081a08bc33987c90372225406081ab0b4e011448584e3058e18fc3d38763092e124424e8901120624242df826511ea0f2413f81c2808b169c07d81b7018a031c09f81bb036a04f440c80bf120e103433981b9112a06ac02285bd0b8224244808287093a137c4664045864e191c07d81b7018a031c09f81bb036a04f440c80bf120e08bc33981b9112a03040d5851906620c7c47a82c104fe04ac1e4833505da150418b8a05020e1edc32c855f11e60864048804500be0f2c0ff88fd00ca16da095c1b7036a0c9c323859d0f92187429140fb818a031c09f81b7036a04f43e4831f09e213d425d84b909e6240c1e488ff02f206dc06280c7027a04fc0da87c9064e03ec16382c1121623d4047864881f7031c062813f027a06d40db84f5079213cc47f857b11e60ba42ad81b9112a1f24278890304ca242414381bb103202fc48380d3881a08bc0d59076817f0314063813d027e06d40db85190662166405f84f509e60f242b788fe817f0314063813f027a03ec06981b5036e1f2428c83310b32049c48582c709c619bc0dd8819037222540608515065a06ac3b1875d0f4e1b7c391863f0b4e02fc47d803706de0d0409589090a5a18240288b8b0cb618a2095c5a7036a06dc28a85ab08c6240205fc1b5036e06ec40c81b9112a14ac297890911de00d411580be81f706d40dc81b7112a126c24e88fb0a562422069c0c7036a031409f813d036e1f2428c83310b32049c48582c70cde156c0dd88190372225406081ab0a0e101420588ff11f604842b9852b079223cc48482ed04460a1c62640c7818a03040dd81b5035606dc1938519066218d406987d111f220e40c480fb0d7a0a1c0638507081a10144de89b50b3204842b981630ab60f244c7814705ee088c1688c4c818f031431a80fb0d7a12741438189036a06dc06988f909ca06ec41c80c10356146419880c7079213d43b1850f0f6a1afc358812b0b32156c32c8311096a061c4d880350a5e25da095c0c50c6a03ec35e849d035606d40db80d311f213940c480c7079213d43b1877b0f1a0a1c0dd8839137a17f42928a34818f031431a80fb0d7a06d40db80d311f213940d5831f0256031c33485cd0295031e0c480c50c6a03ec35e849d036a06dc06988f909ca06ac095850f0d621afc3b1878d050e06ec41c87d1031a26d40c584bd024e263c2fe81470446026c2d584b5018e26dc0b989b0831706d4069855b0312031431a80fb0d7a12740db88f909ca06ac09587630ef6062a0c6c55b0312031431a80fb0d7a12740da81b701a623e427281ab02561d8c3bd8121031726f436a8406830f1ac435f847482b3196c28a8327090612242d280df0c5a056421f41798cd2199c2f281790a82148a0bcc51907ea11ec694412b81a606d406284f3136a048436a84f1137218d407d86bd093a0a1c0dd8839036e23e43e883270a320c7c09586690cce17342f281af0f1a05e44d8836307ea) (q (ReplayFast.packedGroup 6 0xcc419381ff18ea317c5cd81f70376212c42a80c90c16206c16284e5008a13dc0dc880b065a0e2c2a084c90eae1b140ba80e501ce2124428824104a903260dd83270c8e320c3088856818b00d40da81b702c2011406280c918da034c02d811281a70eb4193831f0752150429f86471906199c2e78c5f18ea06ec0db832706622e6c0ff806303ee043448a860d122d03261d68c75037606dc1c583b10d36319c00b808706aa014c5e58375004e31a2062c1b5036e058401a8c7518be01140dd80c503da07dc5cd8015010a014c08940c5806a06d40db816118be01140dd8519018a032463683cb029204845e540c9836a06dc0b0803518ea06ec19383310192034c0ff40fb837606e411440c9818a06d40db8161006a31d428c80fb079e049c064812b0372048c45a412b837222d4009834d16de00dc5094127837222e40938013069a2dbc01b8a1e824f06e445c8123819600c45b7411381262f2a07dc1bb036e034e03a85ca8193011427b82eb071606d40db8161006a31d462f80d31796066402d86c90d9a15543a9868718d203ec08981e70dc61da42ac822f081a0084064411380b606ec0da80c681f7138c30884c881a700d40da81b702c22e6c28c80c5079e02ec5b780130197078c0e340c5806a06d40db816118ea149c633801906aa05f41ba8b6f004231a205fc1bb064e182c308864710f502ae3008532811f180429a4045815602fc022808f067a0c9c28b408f836a06dc0b08035011e02ac05f804518be31b463a80c50ab6196c63f80d301961a6c08940cb98ea31b4062855b0cb6032c63f40d383ee2e6c065c0150861031630d861d064e19242c38c75037606dc28c831f0cd2180429980cb018a07b40fb8b9b21820e6404540cb98da31d41d8908318cd031663c8c6d0a32041c0898bcb00a6155c2fd837507e9011602280c5058a02fc055808f036a06dc0b0803518ea06ec18f80cb18f219a42d0862d0a8231b462f80d301f6152c0838bcb02260486029855707a2031c5894113836a0c9c28c8331079607fc4c0410787ae082c58940fb837606d41938519066227a4421898909ca07fc02f88db01220f5c1fc89d881a70b140dd81b506620c7c2a681e503ee27a4421899909ca236c0488218819702ac0da81b702c200d463a853d0c5a167469240c5817e02ac0478587036a06dc0b0803518ea145419680c50cb614f406589c10c5a15342ce897f0c1231f44df85ad21da2672065c0c5036a1f4409340c5808a06d44dd84e5037620e43e880bf0156023c0db8161006a31d428c831f18f219a406085410c3a31b462f89c105a2152c2a689b3149a0f2c1eb805f11b503062d0832702b502fe055808f006a06d40db816102e231e405f89c30abe1b3c4c740bf836a06dc0b08035011e02ac0b88c79064e0cd42a0804503760cc418f82c50182139405f8845018a086404888db00be01840ff898a818b317c0da899b0412317205fcc5f18da31d405f8c78818331d463c8c5f18da06d44f580bf8abe15742a440ab806a06d40db8161063e320c05f80ab0cce0304308860f13d5030665889ba815706d40db8161006a320c63a80bf0c6631f418f80ab018a26ec3e8898f0c1a03044e140c5836a0c7c308860f0fae264c4f580c18cca15dc34140ab836a06dc0b08035190631d405f863318fa06ec18f80c50c22183c3eb883f13d602ac33280c113a503160da81b702c200d46418c75017e18cc63e81bb063e26ec3e888390c1a02ac4e189b50cca03062ba8682817f06d40db8161006a320c1938647011e011418f89e91382184c16289f50cce156c05f80c10546318a060c1b50376034c42140bf837206d445987db04f60a1c4d6857113e502ae10081bb036a0f44060408f806a06d40db816103760c9c28c8331011e191c64180ab0b3202fc4f489c11086184c4fa84bd0ade041c0608998817f0cc428c81b5064e023c3238035036e058464180ab0b3231d418f863318fa03144dd87d10c1a02fc4e140c5836a0c7c308860f0fae27ac05fc6650ad21a0a055c9bd13ca18444f7408f836a06dc0b0803518ea0c7c05f80ab0c96023c10084bd13aa15ec18a8c7901f6168431885670c5a1db43b785410cfe1a046368c5f18e60e3a047c0ab017e06d4047899102422652047c0ab017e011401a81b5036e058419381b90196031408388b10fb227bc0478648820f06d42b787d3024e2762062c53d0cb606d40db81610a2a0cb419386310c5a16743048c7d018a15bc4eb85ad04aa267a065c0ab017e00d40da81b702c206ec193851906620c7c2cc8669137a27542d080fb0c6218b42a083f90196317a07dc1b50a320cc42cc80fa815702fc01a81b5036e05840dd83270a320cc40b883350b3231e42a089bd13aa317c1fc80ab132a032e05781e500a607fc4c340ab98da31d40dd81b7040202ac28183ad07621a6c34e8c66817f00d40da81b702c20c9c28c8331063e0f4405f810702e20cd42cc8c790a8227944f8856318da26541c6821901962732083c3d1037606d428c8331020e166425e80b51796044c421809b1331044e0dd81b5064e1924089809b0f72049a089c7cf03a9041e0da80fb864e1f6428b89ee818302d4060408f811e26940728bfa817f0f4401a81b5036e058428c8331063e18c431480bf0b3231e433489e50b4218b42a08c6d071a) (ReplayFast.packedGroup 6 0xb1e1838666858b0dcc1f7832e854b0a94749420f8dee083a161c2a903d50b061af871a857f1114670406d83ee01b215dc447088a3ad2157c24b209d0a9606e8e948547051435c86fe8367092c0d9429d805a293a14dc027005a395214bcfdb1eaa0a9c7f64085819a0212146c2a703d10a0e258905a84ff0aa40f4426f823e03ba132c2610f25096e380879a827f04fc026424d825e0122120c235014908be18481a4825f04bc09884ad009908ae8648084811b021455c808c844f000c1be804e844b06dc0dd808483eb416421441d9861617b20e1c2fb014906fe126808883670a9c12241b19516267407c88c0835f11dc1bd83688357192c2f641a989820a9c82f41a789820e420ccc3ed065e0e9a0cbc37b08f20da20c7c25f20b506361be8368831712041b441898556130c82d418789b200d20bfc2ab0986417a0b4c16903da02320bcc279037d054e02a815281f7004407d417786e20afa0bac333074d04ae207812a8247089409141738a7a42520b8c027072d058e29e857c82c30e04335415b8a82096a041c2df0105056602d8554829f0c340d4414b8842069a0a3c29702fd011e2568046827f0a4c098412b88220d52093c0032165049611882128247158420341218606084a086c12904ce1c1c35340d389de190a064c16b123903162cf8564818300ac63440bf87e21892022c061127900d60da81b702c206ec1938035018a034c05f81ed0116048c28c81b701a606ec05f81ed036a058401a8c7518be0054042805718da014c064812b036e02fc06981bb036a058401a8c7518be07d402f80c5008a06e443f886b104e204427b82eb09ca0302064c1b5036e058401a80d3017e07b40dd8c7518be005404280531796015c63683d7024e31e205fc0d300be031402281b5036e058401a8c7516b606ec0d581b9017e0eb42e7805700a631b45e583af076a0ec463380c9105a2054437810d058a0bac0a3817710fe1aec83c84ff07aa2b343ad8c69032e1a5c0928b6e819302fc1d68327066200d40da81b702c231d406985cf00ae31b41d88c670f1200240628c5f065a06ec18f838d0242182c25f86470c8a04fc22a86670cca31f406486330a4615d44414121806a06d40db816101a602fc1d685cf00ae31b41c68c75076a017c0628045037606e46418147104e2044090886a828f00d40da81b702c202fc63a80d3075a173c02b8c6d00a6317c28c812b82560fe2090c2eb09ee0b14060c1770d762b3407a8196817f034c0628035036a06dc0b081bb03720304434880f10f202fc2e788251906015c0908c6c81830c9c0628035036a06dc0b081bb0182048e3238c83021a048c09fc13f0c221834439413f90e2184c4494123827a043401a81b5036e058464183270c8e031462f8c75063e199c33280c9024504f628c8398819306ec2cd80c88247031401a81b5036e058462f8c750376048c064cc7d0c6603244384123865a0c9c28c8331063e148c29f8c6d078e12fc32284550b86099421d410d806a06d40db81611906031462f81bb10de03261548c62818303240698077021a04f409180c503761f0418f8541075604fc0608668827f150406281bb0f8200d40da81b702c20cb41938331063e196c1f68c7f18d2056486088870c9211b431685a50c89048e086813d0192034c03b81b5036e058401a8c7518be31b41c887310d02079c09f812318f104fe10081bb036a041c0578bca827b031401a81b5036e058462f81bb064e14641988171066a222c2cc8c790a82051c444410d864e03140da81b702c200d463a8c5f008a06ec086882303d204f409f86e305a205c419a88730ed2156463c8541028f0aec636413f837606dc41187bb064e04f4168851710e104f60dd81b7104613940dc880d09ee318c0f486e9207e091450380e505e203dc28d410d808a13dc30580d300be031401a81b5036e058462f8515065a06ec18f81b905d6043440484e5058a05dc35d8acd0e161d440cc8197055e1324263810701e6108c63c81710cb631fc243826f215d04360698035036a06dc0b081bb021a31b403a8550821b0c9c19880c5006a06d40db816118be0cb40dd8519063e0e2c1e38121027a043427184df096620c4414864508aa192209ec29b18c50436090804505d613dc30580d3018a00d40da81b702c2317c19681bb063e04340a784c701e603e407b87570e1a20ac410839d0f6a09bc0cc85cd0bd2041c3298918821b011417580c5006a06d40db816118be31d45ad81bb03561464198831f08460434566813d0b3231e44178107057616242c586c110661c5c4108669092217a4415413d836a06dc0b0803518ea317c095c55b024f05c4091c65b00e631fa086c0c5006a06d40db816118be011428a81bb0332065c08380f301f231e4086882a8243011417584f70c16034c02f80c5006a06d40db816118be145419681bb063e139416281770d762b343a88199032e131c08380f301f203dc2118c7902e2196c243826f10c90326069805f018a00d40da81b702c2317c0228515037606e4045880b1096215440d83ad05d613dc06484e5058a05dc30586bb159a1d440cc81970992131c08380f301f2108c63c8853021b05c432d848681a7031401a81b5036e058462f8c7503760c9c28c8331173607fc0fb80d307961a6c42640d3836a06dc0b08035018a))) (q (q (ReplayFast.packedGroup 6 0x7541e98fc6844f089c01684e885d3150417444b58a4e12d2274c49b09d1146e2938fde8a2f00a47d6440d9dc2037479f416f8a1205bc28b8527005a103228bc50902de126c289c5271e1e03747ad450f8a4e142e24d8fde8a1300ac293849b096908f620c823c8a0714e411ec23d0b3105be0b7802d0a0505be0b785078a4e3f32281c16f0936149c80e44df8a7e1a0a0b7c52702de137c27dc02d1f1105be26f84fb0b4e140c2838509088e149c0b745098556130c001832f0856256c221846d1d52166c18b86e914961bec3ca86170c6213d2283c5030a0b149c7bc4503805a137a27ec59b0a8d13ee26f8529005a13e62938fc889ef110c18b44f58b3618042e144f39e2613be0148faa89d7149c7f84317a07e1e5c18b824489bf126c26f84e98a4e3aba18bc3170c2d13962938f0e89c740fc07e44e184c216c226fc4470936149c294816f1fbd132e29f859882df130c4b182ad0e7e188c35a86e720ca050c2c181e902de05b410f8643213a07e2263c01f1bc512d60148fa68937108c1ee448989820e4a1efc4c3055a193437643dd828e149c7c4801f0a4e04146f8414787ba149c0a38fbc87bb051c2938105003e386a1cbc5271f790db61d681a6862b002c0ea42bb8416160a0c4d09920c9051e0c480290312051c15d8527044e111c1ce847108521d143808abf1ef2149c01182a91cba3f340ccc541058906260a3819903120f7418a852706da041400f8de686db111c2938b5316961bfc380905506da258c29f854120490c562238527072e04141ef831501ba131a1ffc54121810f7e16283ef0a82433c23284290e8a1c0435982a91ed6037479043dd8332149c082801f1b4106260cc82bb003e06220ccc14707ba149c7bc8ed9020a03746eb8f37054e066400d8e5c8333001c65081991f8e0b141f78541219e3f3423284c30f3d0db622380070e8a1c7c3178429096211941d48369075a0db41a443dd85760e762938fca872f3b9c06e8f42828f12d40a341d1876638f20c4c527020a388a0a3c1890a52051c15d8527039e07447f08447073a2d2c5828b53003e1bfc10390550852258c23290cf031a0e5c7098a3d1c290e76082801f1c2d074608281d101ba0a8600f8dc283a3041424441cf8a4e3eca0c4c147088e0aec293835b00060e7417584c1034e0f441ff862f219e1cf439f874508ca40bc3bf86e70e02292c7bc8025003e0f7412f8a450d6606242ed8249054213f40e481d1039e158c32c873b07bd0f760828de8873b149c206839d01ba149c082849a854b3cf406e8ede828f0aec0a38ea1020a007c6cf4147828e29dc265822704be007c15281051b310a9626082a70ec229f482d42278a4e3a920a3c2a5003e0f74082c147031a078c082822689973aa400f837d1b4d132626b8034897b00a46ef44bb804a363215dc2bb096b00740798527028e00a46eb44ad830a05120d3c4c1165e069a247c029080f00746eb40fd848e03f40a242bf841607aa15dc2bb091e062c15f8527003e0df470d42bb891e05541e882bf0a4e002c20385230b42166c15d82c5004a117e2948e8c8577037429382bb0976117c4b1817f0e7e1cac25a88670496408222fc529204d101e24784810316055406e82bf0a4e0d04005851d095a12f429f83ef074200fc16384ab098e132422384cb0556130c572840708bd132e0128e8e8993009472444c7804a394225ec2bf091e12b40c581550902037425e85270a3a0f442a1857507e617cc12b84c705d6009474344c79d621d8475644bd8a4e0df424d44b59d6e219c75844ad82aa0f4400583b502e612d425644bb8a523da225ac527096a3f841758eac896b149c00182a7096a0bac599801f1c2112d67588eb30982082482644ad81ba149c0018b330937007c6e244978a4e14a478e44918a523ca2247c39d057d122600f8db2886314a4775439d8a4e051c18ac01f1b690afe293839d089e10c47de818b02aa0374293800b057e0fbc18a85230b361224223848f02fe092c7e4448f9cca0df400d8dde891314a4753431587da0fbc1d08f791f9a3f1c72e803f042e0a9c10584c314ad0afe1e8800b062a148c2cd82be862b0f4428e82bf1d4a111c1758fbb0556130c0bf86010c46092418a44758a4e3cda227c5271db10ae62948edc830f0c7c19382b9030d11362608fba857f0afc22382eb1f763edc222c24b02fd0afe7558ea11d4e130c1c9907f057d0e76293800b076a10c47de8fb31d4a3b641ce82ea8863149c206ced90817037479b4407880e1a0a188d0550621101e28e84050c020d8c16344058c0202ac29c823d15410fae00d8daa87bb364c06e8d9487933b3406e8f2a83eb11c40fa8abe876b150484a43af8c02171a1d2c15902220dca1cec3d102a90e664b1832f8e7e0cbc3a24397a0460fcc744438d8c0217aa0a3c1e306fa051c113436f898a0e420d6c601039606b42e24147828e14e21afc4010ad62d521acc3f308010d361548f3e86970fbc20042c78bde0b1c2f54335860219a2199c2530395066629f8198865f1b9c194c70114950c5e31882490b910c5631885c4862712041b5431188ca256a187cf7701be3b3217dc24b04850bde1f480a885470a8c12342ed89821d143988a850e350bae260839320fe18ba174c4d307510b7e2118202859b0df453b42c9854e40aa162c1590589) (ReplayFast.packedGroup 6 0x1f42a38549992600ac616454780fa00b40148c3e8a8b0cfc42d448780fa34440168c9688d703740af4095812a2f8c03e80271a21025603e831f024a14641fb846b012a09ce5e8802d17bd025604a83d5004a324a04ac1ed090e09cc04a8b1284e713241d685cf04e513260da81b71242025c47f4487837606d442e809d107911ae03e8549197509ce031825d88d62e7a083c327066207fc00a81bb036e021c1d6851900fa0fd42ab81ed020e152c65f420d81be098a083c1071a3a34b42a28bea820f0834083854717bd083664b802517c501f6106827f06760ac42d2907b041a0ac424c807d194e00a4627420d80fa09741068025194d0836193833109920cec2b38173064e0cc41398515041a1d642fd848715d509762af825c8acf0c9c18f82b709aa00d22afc327066213260ab805503fd0976193833104ba09ce13981fe84bb01f426481ed0abe2f5c5f1855f17ca2f6c5e881b5036e2f0c2b4825d06d216cc503829902ba051c1ba8bdc84bb11941b1856704be09745f8818b178d15a686784650ace097c12e8bf102aa2f1a2b3ca1114c62fcc51e8bee8abf06ec0da83f3016113260dd81b506620c7c10a8beb00b202ba158c327063e132203ec07d041b0c9c19881fe80fb157c106875900aa0cc418f855b042a06ec0da80af00f9055e0da81b7064e0c7c07081570561157e1068331063e156c10a81bb036a0c9c15a803509ae12640ff807d00a602ba03ec07d17a108362ad851901220fe41068155087109ce00380550abd083628c855b04e6344c1064273893216e4131c327063e0374264420d863e156c334820d0a3202441fc8331042a0cb40da81b904e6098c45f8991149203dc62b8c2d04be30da106c32d064e0cc418f820c84c70cb418f8273037606d41eb86d11a66098c528420d841608346434565837606dc00385f08ac709fc2d2855f89ae054a13fc4db04fd132615a84c88a9f009c66c40818102443221cc025004630b209ec519078d03f6193833100ee07fa03ec029178d01de07d8077027a02040da81b7064e0c7c03e80fd006a09fc0ab82b484ff143401a40fd83da0d042fd84cd099e153c258855f04fe1bac37486b9001a10e406f84330ac214a407e82a9062e31f207ed03f09620a9c18b80fd18a515865c5801d18b509fe146827f1905157e5bc801f191501f603e800d0abb03c464d802517c901f61a085fb037606d403e83f1016101f60dd81b506620c7c03e45598a4e32822aac327063e1d5415a4551856e00d22a6cc4f1866041c5e341538a2a06d41938519063e00d40a982b48a97152c68e8bdf020e32ea2a5c5470a93009c5eb45478a8a2fac5e8820907a62c4a2a2c3d5020e2c4c1038ca68a6f0ad401a452fa0aa19fc542842c85130774144452d80b602da11dc23b01b514ae02a805709b5145e19e906a8a1f015c00644218022071a120c3030481035e21080d68a171a443514289846e071a0e1c289038509d615382750519111622484448a13142428584c109864022285d00f098a401a284cf551e9e12fc7a644fb80320722279cfd11e7213147da444d889a3f1479a84c51f61113622684c3097e3cca226c44d1e7d0e561ca84da89df13bc7cb8f9d08923a72277c4ef18ca3a8a277c44b088e3f02270c48b090e12841b3435f834a02ba06bc23f01ad0cde1af8336899711e409a8114897b167c22a843c8223044485944b987660e4217fc67b05fd12d62df853882230444858449b852214e2247c27d216511a61e1835488173f641068f708807081c1058fbe876b149c6f340ef8d4a03ba1d7c67b079d0e3e29390188247100c091436180261d92174c05d05d10d760078ace868b0cec82042eb8a4e39f2166c5271c0d089e35c8ba083eb0cf41da41ab802237420bfc3ed219d02f601580bd0a4e05fc25a82cd00523de415384e103ea13042238ea082ff089c25a817f0a4e007401481aa82ff05fc300801d097a078c1be8538844f02f4294822709dd02f601580bd0a4e123a0bfc4c302fd02f61a2852903c600440e381ed0022078c01780f300520bac60d835d031a0df405e804e86bb145c7b9826114a50d162948344869710746894345805e0cf40f18011038e0bac3008683011e14e420e823909950bae07984f300460baa166c029068a3ee400e82cd1bb90d16011801d1cc60d2c6ee42eb8052376c1a58e60844f00a41138fb68357375c51e81aa844f00a400e82cd1bb505fe0bf84430556089a12dc1e3002207220d5c40106fa10120bfc6010b360aac261896302fe1cfc3a282490f2a1c0427e82470c62095c0d58614844f166c1d784f5049218c4122825b0c2d087e19e8b1683f30fbc867416f87a60d841a2838e81e3149c078816f081605bc29385091db105be016849b0a12144c078c527093603c427d8ff081e3149c005816f0a5207e40788227005a3ecc1758fc883f3149c07882270936000c285832f0c5e130480840f18a4e03c40b78541044e111c001800703f20cbc317842909620ea41d68ba10e3a0d741a441f981e200b47bc40f182de126c00585270a1e0ed480d8fa7044e111c001832f085211a431784b9054e14240b7860b04be2d2c5a98b05003e281c37c86ff043e08140f6877f0d4a072c124904f01e203bc0b681f90dde1bd43d58b5d0cb204a414385d689d3094417942eb85d6)) (q (ReplayFast.packedGroup 6 0x64a018c031006e061c6238bf7036a06dc0dc8c370496029c10680e7115204e4460420d836e249c0cac037186e30cc09082a7184d029e00c8554806300dc0c38c4717ee06e40ca80a7178e02ec462820d0aaa00c40098b6a841b06d44d081b7125600dc54481398272309c07080e580b2057205dc03717ee092c61b40a7806e2fdc10680e5037206ec1b08b6b032a02ec5cb8017014d083601b81bb036e01d45cb8037037206ec5fb81950176064e5b58361004e30fa0c3c03717ee169c28a8423089211740c3819503262c0c5b540e5806e30fc04881b70a3206e462183f707aa23744ae80e5152d064e2248037037606dc05d8b9700ea005c0c98c2700fa42a20cac1bb036e06e4431882901ca204a0c3c037030e30da0c9c137084600dc0dd81b91886135c26088850062237a0c3c03717ee11242d38515084611740dc824b118a151c0dd8863036a268427d83570a622a6c24e8287049611240c387450e020bec122803105ce04a41658192830f12741438429085613c40ca86cb0d5600c40944153806e2f740118c3a822703ec01b854881f700a401b802d187d03260788cde80ab06ec0db800f010d00de0dd81b9019206d40db8113041a015401b815f01f500de00080090226083402a8035006e06ec193851906620c7c65982b519ba054c64585b916f21de45d383f719b22f6c10983d5040e02ec42e411380aa00d40da81b7064e0c7c15a811308d5026e0dd81b5036e098c342809b1406018448f409b812e026c4e34055806e03ec06e80ff00aa335419c8cdd00fa32cc0dd81b70a3200643bc90a9174e08a41e581bb19c607dc0c3884c84530edc671418789620e44398868103ce1c9c34781bb036a06e45ed8ab502922de404d898106c210d44c140ff899e134c2644055806e03ec06e8055174e12c40da81b919ba0ecc1c8872d0e8203fc02c811717b611940c380370932153a0c3ccdf180e111c21340ff80aa33745d38cb3096206d40db815d05321b1c671405580aa01de00a807681f700dc0dd81b701fe0ac407d805f00ae01d466a847d00ef06ec0db822500ee021a07dc0370452336407d8186845300dc1148cd501fe337c07885b8845303fc193833103fe00641968327039604ec12a418780422de20abc327063e133401a82b50226055a090c05902ad03fe06f80fe82270c9c18f805d056903fe19681b5063e06e407f8116806f00dc06f81b50372044c23f8116822700dc06f832d036a0c7c0dc8b2481ff045423f826c81270d4421f4037806e024c09040c9802208a2049c0c9012603740c381f50561024e07f8093006e00b45ff40ff81fe00dc0168caa81ff00dc1ad80ff01ba0a0c07f80dd099203fc01b8113024300b464d4113836a06e406e8115022e119412b85190662090c000800900aa01740b9807d0b320f2c05581212162110c0898249039504861ad8515037614640dc8229071103fe09d80fe819300dc1ad80c881ff00dc0168559191d032628a832d036a0c7c0dc848304da046a01bc515006e032400580dd030e04841398481090e116c27a860101fe429a139c12104e6032406e8037027603c40c38d0918ce323c51e8d0116a632da090c0c901ba09cc0788037027633ca064c1b503720454090833d019200dc13981b50372095c08b846504860ffc0c342838a2a06d40dc8b3c82430a0c12b8120850706d40dc8114824316e40648273036a06e42c88d11048631a426b84c10de600d2064c5b9181e00dc28a81b50372132408a81170906032468882831a3103266498001036e0c9c198831f0a2e016c02b8c6917be32ec15a8121175a0a9c10380c885070a0c2938cf28507002409d817300b232ec68e8c7117bd090e0da81b702ba057c14c82828277121c0c34113836a06e408a811704ae119455e40378a2a117401b8c0f183a04ec2948c0a806f00dc06e8113049616e4690411381ba09cc0dd81b5036e06e40898d21022a045c12b846504861bfc82a8429085a111c2588d0502be0d842a28b8700362fba089c0dd012706d40dc81150b5e045a01bc327065a095428a845d04e606ec0da803718d231f4125844910c626841588159022500de28a845d04e606d4193831f037200dc1258d210126039407588ad02720ad446740938496145422e8327063e153404984b10a6d024e0db81b5120206ec414896109ae05640498bee8a9b145422e84471a0a04ee1ba8356806f0c9c19682550a2a11740dd81b70372151c22384491a0a34841b08b870276226440f803706ea24a209dc1bb036a06dc0dc80e702d622a45dc813b00ea135c4634547836a06dc49589a1027604e482f427384e634522a2c15900b20ac2264c187036a06dc193831f0ace0adc02e815c890f25c42a082b084e716e40a38cf9193606e40dd8361003e2dfa131c1bb036a098c139848700ce20d404f8846890f06ec0da81b7103a027c40c4273836a06dc032809900c623c2131c26300c61322131c1bb036e213c0338826820f15346214095803a2de203ec07d012a00240038327066207fc02a827f0ac641ea03ec07d020e06ec0da851907ea0cc418f8215016a09ca083c025004e324a04ac107037606d404a8547015e155c2bc83d10402121c03e832d036e0c9c198831f0a96151413182b102ba057c14c84b1209a321c0168cba8a9709fc0ab85668a8f) (ReplayFast.packedGroup 6 0x32e00282fe8193001413e40c7800a070a060c00505ed02fe0028456817700140fd40a9800a05da053c00502e900e60028038814b00140a8409b800a053204ac0050215024e00280d881170014054407d800a029203bc3c100ee00041d3407786e20f041aa4075800a09f41b2406780b602fa032c19d0f0e018e08b8031851604d2002c005003a00a401881bb0372044c1b08b7280c309243c04055897e0e4201bc003012500d623d8aea806300dc01880350a320f3c02b8076806f04f40184035800a00a464740318062054c0188035006200140dd81b7037201f40458037175203d4030805500c6019c4054055837606dc0dc8061112e01944044037806206ec0db808b006e2ea2018c005004600c402a82e9000a01d45e58159018101d60188055000a025402d815700ea2f9204ac005006201540ad809517ca0564064409580aa001405e811302b22f6a03ac0bd17b5015602a81bb036e01f404585271765015603a83b300a901d6002807d00c203d401bc075006d01860db81b9113e06ec0dc88b700c2203a03ac1bb036a06dc03a88fd00c220ea03ac1bb036a06dc0338065103101560028029192d011600880ca806f06ec0da81b7130223c40318834806b00140ac80fa8063145419681b7064e0cc418f82b7012a01d412a8463006200d401b805519a2317c8438ccb0556011202ac1b7037203942948c7d183a05ac4a0889d01d2249a022c16b0896250201bc1b71a0a32dc6338c0b049603940b58926806b00c413f80c7006209fc04a851508c60c9c196825500ea0c7c15b8037006a016c2e7809b177100de0dd81b717f62e4c6118c0301160aa40f680f8806b09fc1938005063e0adc01b81bb036e039c02b808b00aa07b400e856116ee2dbc15480f88063025428a8463064e0cb412a80750062132418f82b7006a06d40db815d014e0484295804517262ee45d4809b977e03f45d14075812a1632018c095064e0c7c15b8035065a000c2b2809b01c210dc2198255017600c46748cef19662e9c6318c0708960ab403a8ad2806300c4072813b17f6308c52080f8806300c45d1413b806a12c400281b5037203940d8824b18fa2ee409cc22720c902ee193832d0136095418f82b7006a10dc0708005036a06e466a8d05196e302c072824b0361026e193831f056e145419684590136095409c8d05196e343467c8c0b0552112405d413981e234fc6a28cc1182a03f6154844b0177092c5444095812a13242b38007037606d4198831f017602bc05883f1042903ee0158cf2819300ac68a40bb800a15740118bdc8137032466a4095864e0c7c15b8035000a06d40db809b012a057405381210a56039c022802317b5011603e8005008a008c5eb4045800a01140118bf2808b06ec0db82a901762f745f183b3142a011443440e7800a008c5c74095864e0c7c15b81bb036e09fc073809501f603f45d140fb800a039407d8b9b18ce015c02a801d16dd031e0638ba881f706ec0db80fb177e03f602b847d010d03ee0028035096206ec0db80f903da022c07d81eb040203f437f8799157e091430b8bbb0492041e31884fc81fb12c400281bb036a1ae42568b8f00b602ba07dc005006a12c407e40f9800a00d42588106812b09fc0028cd5174e015c02a809481cf09fc193831f056e0014073802317b605640158cd881cf09fc00280e700462f5c0ac802b1975039e07280e718ce017c193833103fe03e463a40e781ca00d425880fb1a1a039c0f681010dd6302c35c906481f709fc07280fa820f040407ec6eb0dd21ae427140fb800a008c02f8327066207fc07c8be702b200ac68c40f9877607dc50a40e7800a06d40dc8cfd03ee281c4bf80f71169026e003854b064e0c7c15b8035086e15942cf833f000a0cc4291853f074207fc2ab90cf0432097404d802b17bd039615382a9190501d60dd81b710da018c4a04031800a0cb40da81b7064e0cc418f81b919a2421c62f82ab02d6227447c80f91285001601b8005075a00c42b28b9701f600dc0738bc700ea0392018c03101cb00dc6218005075a06ec0db807d01162e5c1db8c4a8063039401b8005075a00c462980fd01ff11543c440fd806e00c462980e5014e04ea072c03701ca2e5c00280fb98760eec62540e5800a0eb4063c0570b9d001601b80ff006e0014621807582b203ea02ac00f00ea0152002c0370062314c0dd81b70a320e2c03e80e5018e022c00290c10a7a0f1c00b822500a603f4310861f0069001600480050449031e0638107006e2f1c1c5807d186606ec0da8331063e30b41098207108e05244be40c7820e00dc61b8c33037606d409c803509620e4434f8731054e1a0461381e700b2031a09cc1bb036a0c9c18f8299056a293402c8494820f00dc5cb8c3303ee312a072c327063e15441c5827f006e1354070850d01ca03fe05d8bc681fb00dc6258c43178e30cc28c8331063e313c08383f90b3208641eb820b11d903ee01b80fb185902ee01b8438814f06d40db805d01fe057a018c0310b4e0cb41938254806300dc018856c80eb03f41124031806e00c403a8b96806300dc0738bc70062110c0c38c4717ee02ec0538035096210cc0728c27032a1a82072c1b5036e0392053c03701ce2f1c0c380a7188d01d600b81b7037601d403e81ca806300dc0188bc701cf00dc0dd81b90036)))) (q (q (q (ReplayFast.packedGroup 6 0x28e20a80a28183167c0db84770181057e0af823b15420cac30443e389f23e721edc01d1b950f3e2938e5c878f00746e7426f8a523c8a120c3e91645046623f81c10232110c137418189a2060201dc24100750eee02c836487571154581434b87060d72047c4ed0696023a01dc19d00750e9e14c8aec874b413c285904687470e0c00980aa86cb0ce420442c39dce149c77240779cd6149c73740358b4a420c01a853d00ee1154228815f0116165c550862a827714f432d82c302750b9e2758fe2846b15fc11a8584836305f40d88b02837314f4841415b84ae06e20a9c5a5099a1504003800302b60eac064843b012a42ca03fc77900fe054a049c0170126089a167c02500523932065c00101b103261e084cd0192001c06540c981920b3a054c01f004a360a037c3ef00de02a41b2425d803e0972114c3c304520b9a1d0c01f1b090e560128e82872700a4787438d804a39f21bec0251cd90de60128e7086d3146c7eb435f80523bfa1a9c0251cd10bae1758e70866f037c51b42d3805a2ec2150c5271eb508d62c983f682ab1cbc1c940c181160de4060404f8706013a07ac6010b3603d42cd83db02aa12042ba82d281eb120416340e996060d7c0be40a586ea115411a862b072a0d4a03bc077014903060608368809f004c027812d0659035e1508f3301ae04ac1be40d79e663d34150837d0676004419b80f10143003400881e3080203d45aa80e90142035a150c2a11e650cde19b8f57005a3cca1c3c3850b2614ea060c0c106cd0cde19b8f4d06ff006406c43379eca14a47b38679066e00e46e1801d1d890df60168f56827f04fc02540cb8b4a0f3c1e5845508a21504065867486ef113c76843739aee37e41d98e1086e30e1c04541318a2204c21b6cf1f0a4e3c221b1cf090a523c9a060c47701810c9e1938f94869b0a9c1a64361804237321afc3ad08860e441abd07f21a50d5629f8355074508fe155824481b70dfc1a940b5816e02d4029823f0802036a1aac3e30115018e031811c8063037c018433580261d52088c11105b30b640ff42ff88aa167c21d42d7802a0bfa067c4251e9501de1b88353081e2c8a03ac2d7066a2ce2037c54100ee016c03783ef06e60e9403a84d3193a0d541bb80ce84770dd4158423586ea00da117c693208d033e11780db16420c74067414b81b608ec0a5832b165108a602d822880771de402c8737016208d401d435587de0f041b2847901150d460a78264852f149c77a4239838e0b8411c428d83ee0a3207dc29706a20ab407d4351a12e3d020bfc3ed02fe0d9c25083e7011508e685f81ff04721602129c25300f90cc61ba82d0865b117485943279f4212fc7cb431f80f63002180c059016d0bfe19e850e85f70edc036c16b00d90be6833822703fa0dc404542e7a0ce0b9c11342bf85f200a415f42f985f2392c00f8d7c85f3009401183ea857f008c00e8d7e836706cc15382bf0df50b2616486fd03650afe37382be847b14e411e85328563140c2994207840e0ac472a42078816081c1058f9a85ef132c08e42f58b2a14d2173c4a7011509ee11882350455064e0098192821b09ec086406581ba019203ac3ef00e90b5619e84de85730be415c42d38b360e320c3c5a5030d0b461f98366856b000c06c40ab81560d52112c003000e02dc05882d1044a2c82132c5f30bda099415a42d1800e090459d42cb86120c0c08a4117854e045c0f542c38826161215cc50103350ac61588e76856f128c25285ed022a138215ac4a301150ac61048e66824304841588fad08de3f0a158c47108e63e92091c4ff024504ce38382ef02650a56257808a8517082c16142878b4611020c4c4c30312258a142c101055a045a141c44f1da201460be8b030706011412d81e300f6348c028427f83da011213ec2b91da109e602980cd06bd03661ba80d8845f02c411780b284e7001c00080f884cf139c32140a386760cf405183f684cb144424242638782022a12ec0251b0101de1f08076848717b41808666837f1cb435b84e2810f06fc04342418822107c05840aba16602ac20c80be84530f941d340d986d203641b34227802e11a201bc4550b3e0d4c01b90b28303054c0c089ae844b106c1aa414d80ae053210cc46d08510636232818c84270b840ff420d8a4e14a471041fb8a4e386a0e6c2a91699070e70385251c1506ee2938ec68373060c232811c80df016c03741b7887a1a240fe808a818f0b4c063412b802606345818401093e04ac04541b58c02166c16383630809034e14280d28363110c1b641a58a8225c20cac319064a084a0c0c2d50301064e0278d1f06ad061e266843e82ef0c340d2413b8cb614f42bf413384f207341334043808604ca091c123013e0bd409d41758c56065c1f0808a82c7007c701415fa07617fc14a8adf15d5056619f833d09a9034e16880d282af40141548fd682a719dc3bc41519cb6100c7bb414d8a7e05261e180a6827b099455f413b8ee2066a09ac2ab054e37aa090ced31dbe11b476b4089881e022208bc6eb02271ae40a14111864a0cac12a4031822e047425480308217193415682090dd903f61bf835481b30d5420780d881f70aa47a240f98b3e115400240f58676003c02281e3020a21f4074c37d00990016002843c81cf104420e8162800b001408840e5800a090206cc005091d) (ReplayFast.packedGroup 6 0x7c16680d70052149c2948e25055238840dd82710412280412f8e2284e305fc70f41bb81ea36d206bc02d003e0b3401a834101ae35d46b28d791ae60d5c293837281af07ec29480d71b52367c6d2802504e212fc0148d7b08ca364c867836b01ea0f446d181bb1b4d035e294839d07220e8470c8e170552034c012825f0052280406b8d871b66082402c803b1c250e86223814707660d5c0d38e2d1b92097c01280291b2236e402c819d032e00ec0318e2908ca08244b983a714010e7670a83931c550e4607a8391005236cc1c9c3b306ad0e460148db883f700d40fd4357888e0d5c02a42d1899a074201dc19d06760b441f9803a870307441c9437b86f60192024c1c705c20e7c0244163805a058a1a3c44307310ca61948ba109820d1c53840758a8201d2143c2871fc50db673f87791e210d8e260852f17410d666fd8dff16a636fa1a6c0bb038d0cc600f8e031c0e0b7c702432d8422068c0574329865e3382192c025077905262a08148862f013c0c942cf805a0b3a114c02504510be63bc8d6685871cb415583168327078c1c18192858319fc82a8391139e434a114c02d0741013e0f1804e831b14440c64169802e05a2059c3410165024e1148092857f00d41ee4147806a051a08cc0df02310af61a390d281d312fc07442bb81c2145a151c53f0cf10a5e2629064850f14a47fa415b8d6e40fc0ad424788aa419a0adc7410556130c4ad815b048d09f62938e7084f7150426982e900ba0eba049c007193a0f0c04983a882d3058404540db8736036c04541018006001c156810102d2050a138c3b3144905561e9815484df19fc82a82c10911090e066800f04990906066800f009108961f7812b05f208920e8c0df03a106be26081ae822f130c15d820b0dd61ba408b9055207e10ac075823e847b0f0c5a24105820a1cda102c33f01be2c5a07ec3c501f9055632684c502a9060619f818082df11b40b7415b82b605120b7c4290e7a1cfc390872b02dd01fe19e82e909a601fa0bdc17b1289074623f828682ab0ab40aa41bb855219340aa41af82d6045a0cdc5110702063630382b082bf0aac0a5c4c320c904f627b89628247004c1c1817d074608f4302832c821718041214105964227da07dc20904be34d436b40d3888e03061558188816b1a041944039803e37fa01ac039006902ce62081d0806b00d423d8689035e022a039c4c5055a419201ac03500e63bec0148f8e806b01cc15f80b3006a0cc414b403580e602cc77183e11de63b3c77b80351dfa02d477785291df203040858ebe806b00d414b40b5857e06bc120808a816700a4039801d01423732052c5271f0501ce15f80730662029405a836c814b0afc039833107c202d41f682bf00e60cc405280b5175e0b0c13881bb04be00fc06980fb0a4e3c840598ec681f70aa41538eca81a700fc19880fb1d823c2c059c4c5016502d601480a5857e01cc198827b057e01cc19880a506ed02ce1f383f314022a8c15182010246060c05a8aa6814b0afc039835907c202945d780b3003a374a059c261057e0d6419883e707e606bc069805901820f1c082814b0166080450082a90a0d034e1a68abf0dfe1bec33f80d3003a377c6dd83b11bad034e7978fa11f3213142e9836e814b0afc1ac83da80e701cc0c680d3014a03040af8362814b02941b640d3806a0db2039c13d04be063413e807301a603040af819b041209bc782419b9972124478540d3857e04f40c6827d00e6198c1f0825f04e2024401f80a5057a0c947648f25054e2d2c58285270a522aac37f86fb040a193c35c879501a6131478c40d38546066c0a180d30c2d0c9612f8b531d960aa43268aaa80e700d403981bb81820e72039c3e100e63c645a980d680e700d415e81bb00e63c6a0ddcb5303750af67828b531d8109f60c6813d04be09c4774827d0cc63bb432682bd0182057c20042bd9dda102c75e427d806a0b0a0c6c029027b04f476f80a1003a3772052c0a502bd04f609e8edb031a198c15e80c102be09f215ececd07c23b540c68ee10c9a3aec153803f057a1a34262879907a22bd433f862b219e10bc1b78ed1068e2b9a0c6c03506ed04f6192840507d203040af818d0279057e15f81af02bd063606080a10a5200746ed413d9f363e841e382a9031a04f21f4c325080a198c13083e104e20d3401f8aab07d210220afc24102be18aa204cfb50c9a3eea1f4c34d157e1bfc33f801d07d219340508dde87d30e2c6ec84f307d1101e2938dd6880b00d419a85270142101a19ac01d0142373a192c26104e23dec1928f810c9a10247be86630832101415f833507b510667c08f2b081700fc1558aaa88133dec1928f810c9a09840608f2b007e0aac3318aaa864b00d419243b187620dba202c5291ee10af632682bc83b7076c21043e1835e0f8404544038342059a200c4311dc9030607080c1057d06fe0df84b8827b193409e43e187c22d421fcc25710ed0fb678085271e2d0fae2928f988217131408543e98e6a10021f2c20d1bf214946fe42bf8072028415f43bd877a39d42928e78877b149c22f439d892e3c1c2928f02852f0a5c7774105802a0ef2030c6ff0dd60aa40f4824503da0182050c1050676004405043259ef2149c7b8427b873a3e7a11dc5271ca906b62cd81ac836f0c9413d4035856a00d2064c3c30191)) (q (ReplayFast.packedGroup 6 0x20401e859d0a7a07fc00a8c29025e069c02281e304b607b405d82490cbe2d3414c86270b7a14e41c38370834f00b401e8213010216740dc811882d302ec0ed8214825f07fc01e802d05ce02042ce8015037203f43948065808a078c12d8b030706344c0fd403d805a019409781ff002a00f4114806583fe014c0168239002a02040328c2902d201140f180cd045e096c0f680bb048609240d180af06d2135417e8275135e04da0b4c02d034e0196016823903fe005404081690a8619e403281e3069505a60408015185208940b4806586720244014801f0296019408f4169802a03f40b44065978a019211cc239005e00b47fb824d1fde03a427581c4849b00b411c81ff01020df4117c01503d6078c1174239805a1ca2117c1350485089602280bb00a60124066832c807b05f402281e3070600f2109c01f0599033e01680cf05cd083600f8e0c83ff033c016803b05cd05ee128817a83f716fc29d41eb83be306a0f0c1e304b60e0c24d8316838b3f8c0508dec83870e0c0f1804502fa0c7c59341af857e0d1209ac33f026906a67aa87671e1504d606f8b7c810306a400a81350102096c0f182e104aa0a3c1208324826f0a847a540818352020409b8135835e06a400a802d003e03640e1408580a60212040c135035201441928135067e06a482180df04b6078c024828f0481014619f8051008a05f406f8080826b06a409a81af803e0f9209ac01f006a04d401381c2826b06bc29281351b1906be6c4813580520cdc09a41a98352000605080008353000401d804d005a0a1a0d3c01f059a04620c8c0150699063e70885271be901260f182430091062e00f802d066238320bdc1e10389019e26c806682b7007c6f0414b805a2aea09cc02d12f104de0278050826b36d42928db6825f0094175411f805a131a08cc02d153d044e17e807d80fa02ec0ed411196fa08a2087c01103c6084c022403b8002028401d40498022078c022825b05c201241cf828f025d03ee0f1808f008900ee000804d005a00ec1b440ef888e069a067c04d0001029e02c80af033a0932037c02d06a5018e0168fd68077000401d804d8022078c022838305c20e7c026403f84fe281a01dc001014200b4000825b049201140f6801103c60b8401d80291dfe00945a682751ce20a64067403b805a018c000803b0022078c022825b03da09245d7833f0052009413a820d0a4e08248318ae30dd6095c12f86a5007e1d542688381072900fe74b8ec302323d8201dc0630002004401481e3008a096c0f68249004a00ec5a68275053201bc01f82a080df07b473d8e471cfe0fec2239063023e03bc375403f85c21094272403b84b6092402281ed0022078c170853d007e00ec8608c29062a0cf411c82d900920e7c13a831d05ea04bc026826d09560e14241811d07ee0674150403b807600fa031c001005a096c124804503da00440f182e10052009413a8b4d05320aa478a8f63084a3a1201fc0450222096a01dc01103c6011430082e105ea07fa000c01f00c600046f6837f003e00040168dee8003007c03180011bc20dfc0ad4001807e007c0318001027200a401a801902a60cfc012803b005a2ebc704403b805a367470582c900c9000601f801f00c6000401d8d75005a35c4053806f1ae5029e00c8339178a00940148d6905f2358a01dc37f007501be00c817f03ea01bc0fd802501f6363a01dc03b005a367201dc02d0076043c0148e030a82044c6e082290032016c0538e07075a07dc1178ba08227006419c8137004a0192087c02900320ce45e28025005a01966d88dc10ef2361201dc02d1c0900066b78df7000200a46d7802d1be60cec01d8df502fe07d40dd8358807700a46d78d9b004a360c3bc8dbf054e2e840b584c102250006001802d1be600046fa817f03ea37ec6ff8209005200945a98daf1b0601946df40019b3635bc0168df30006000401d8dfb041200a40128daf1b0601940d78dbe80cb067406b8dff04be280414c842506320c8c13682f68077366c51e8dfd0496112401280290352360c6d7803b1b7d00fe00f814b007e00d40ad403f803e018c032814b02b600640148dad04ba37946b68d991bd60ce43bc810f1b7a00fc26e8135098605ac0bd415b805a378a0a5c063003e01940a5803502b600d4014818b005a383a0c5c03500320aa403086b9005a08a46ce8db10eaa08146e082971c05052e00f806300ca0dfc0a5410f843e089408781f88297052c0adc02d1ae1052e0328029005a006419c8d9d1c1e38146d882a9004a01846c286b90ef2052c6e040659bc2019409cc035005a37ca032cd6f1c020aa40148daf1b3600946c18df7005a37cc19d80650ef236fc261813880cb37dc70080251b060aa40148daf0002000c0c78dfb041228040f5825704be1ba46ff815b031612046df819100c9063e6fb817f062600ec1b58dff0a1211940c7420d86da3d720ddc0dd0a2d02ae1ba80aa82a7115407c8b412166054c20b83ca832f006407c40d789020dec0c54063803e06ec06b801f005a0b341da819700c507ee0128d8a832f150416288590a5212ea031c0630a4e3682031c1fb088e149c0a383411c220dcc10681a7147a371470f8209004a00a46c48db5033a065c0318465090225cc71184b104be1e8c4d740d7803e035c0ddc5271be1035e00f83b5005a) (ReplayFast.packedGroup 6 0xc24063815902ce113430080d081d3065408940e781ce03a407a8195061201f2074c33d0002004c19d80e881cf0cf400080130676039c07a83fd013b038c3e9809d0fc503d619d851f067a196c09d83f70b09039e0058521001e085c0ca807d018e0b2c14a80d501ce040a061c30701860c341838114818704740968482810f0cec004833d001e0fdc20a840f010d02b619f833b091604843df87eb0446030c177820f0d29028e2bf841307ed022619d8009067a0c2405180ad024a02241fb40b186760cf41fe80cd0012003c1fa8511081e10441278ab7027d015e004800f019a19f40588309042a06dc4fb805681d30ff410b80e30fc6009c10d8fa881c7038c7d183d71f51038e1ec83d51f6902a619f8339067602a2068c33f067213bc230880081930cfc005833b09060472060c33f0a420cec00480cd04f202bc055817704c9021616d8084815700241818305015d023e19f833b067a0ff40a887e280cb3a647ba8f731ee23dec07a8f7e8047008c0148013811e004c6bf801901b20202029c065079e014c72a4065879e39540958d7f02ea038a029c493002704ac0be801300a602ac06480d101820f0403240c182163962055c01300a602ac0914013818239940098e52818304ac25b40538672075402940138156396c0098b0301d2110c72c81bb00e2393c72280c11c5d042e72b80ab1cb6398c72f8e4501ea3954581817d08860eb410c907f043903d6223816e81c7007472540d19cc203441de8e610256007c6c640d1805a3a02067c25b008a09240f681cc8193149472e407581be169426682d1030e0324228835500e902f600080ab811e000401a8e570056392c06f819700a7014c72e40818042020202cc059015608dc55b40b7851e0a4c0e440ab8e6e0d3c55b40a988c2122c27781210ffd023e11d8e5c80c3018425f82c0811b36ac3bc8dba8103006c72b407f9da600840268daa80ef3b4c1bf837680df007476c406782e235fa031cf2b1d9a02f47b84039804e00e202bc32b0466090a029c5251cc100f60108dd68073008c7694031838211fc0e88031033a136a000c049014200e412e803900920004050801501b206bc0ad403980ae012401e80010072051c16b4039807a000400a8049007208f405080a88073015c01e80010092005406c81af033200e412f805304122d4c65c80010092005401481a880a7012401e8001002a03640d7817f0142322201cc049007a000400a81af01b2020402980a10071015e01e80490002005402b823d004a01da02bc081007a00040248053002a03640d78199019d014e050817f006a06e418e8057002a166c300808f018e07d405581b5035a03d40de8053011a0b8c27a85d908b5014e01a8345016e06840714049809201bc0248081007a000419e80d1017e014c016810b1fb9014e0318049809201fc016852707190126029807f0002020401e833d01a2019c0ea804880cf0344029807f010200040dc803d067a019c024c111005a046402480f316fa03c42898b53202d01260008081002a30a40244111807a0004068807f067a00b40858fee81a302040008015185204d4024c0490271014e03f8341010200040dc831d063200f402b8015067a0b5434180fb011e15040d681bd00a6023417184f521920aec22d84a70319014e040803d05aa000400a808f067a1a0c2a081ad037a06e418e805301f601fc1a080d1022203c40a54119800200f419e9013021703c45be40d1867a1a0c2a0860105aa0c6402b81190456034415883890c8e042a08cc4cf01c2100a03fc07f023200b41bc4119800200f4038822880ff04640978081000200f419e80bf026e075401690031ffe2d4c7a5807f06bd04de09b8119010200f400080bf025e06e4033802d20063ffc0ab825f04122802033c3f10422019c0d08300817f005405f41198102000401e8015017e00f404082d5023104de0978001007a0cf40408247054604dc01690031ffe2d4c7a5802501c22df47384137810200f41518001048e046607d8118825f02040008015007a00b47f180bfa0ce03f405f411f802a07ac05d833300f9033e0148025007a05fc01a8feb1fce3f947ea8fed1cd63bbc104821f03760f7c08f403b8556130c3a0813c800300ec00080ce823f3d240788f448217166c30184530b8500f601e810b023e028400f818e823f0dfc01e410b825e047c01e80a1026e007c00a80350052149c08587671b6904de1bf801f006a00546f08df70e861d641b18dbe825f000401e411f807a028400f835b1be2149c1bf81c48217379c70d8dc506522f146fc403d807a00b4808810b007a02040b181e304b62c0c1c184b48217149c7fd40f980f62c9a063c30303b1014e2cd80c7021500f601e805303b5023e04781c680a702040ff81a7007a005407e8065023d00f604081ff03720054614812f005a03e401e804503c6096c0f68249004a062c0298049019a0d740d180b1015e09d418180950f0e04da0c5c27d071900f607c802d010207fc0dc81a7025e00f400a8119031608341c7801f04522d4c19887551b81062e0fd808081f3069c01e81ff002a020407e80650426062c04080f901be04e2109c0810372005407e806503f71674300865d0bda09a409c41b9802a30a405d81910396077412941a7810200f42ce81b9034e076e0168368834f))) (q (q (ReplayFast.packedGroup 6 0x3c40238053000e0524078800300d30a9c5648ca880a701b40298e3900d207b413a824b034a010a034c0451611014e0018ba10d721a4c153800702d6419401381410962014c0c1822d075a411c03481ed0172072c0578249040227fc122406d800e3a740a48021009a365a023c04f00062e8435c82a719520cbc01680f100be01b474e8eab09860e644ad8ea5028a110c2328183024e419c0238e31023607dc1fc406d8006013c1538ca917421a4c197802d01e202a47d08fcd00da110c214821908ca119c7e980bd1c7e053404982270a3a14c416340bd8d721a9415381f702d6281c01080ed02820bc4086406d800642c483383ad00da38fa054c07f0f36000c5d086b9054e130c1cc84450c32185c0a18145004e0ae40b680eb0d9209d487b855304cd013e016805f01ba037c0448f2d1d363e240278f91098602f42219067015238da05ec2ad098610ac0c4873f1c6e1ad437383c30201013e016805f01be02240108dcd034a013a05dc0b7005a02ec017805f01ba00b479680df011200840d88dcc817702dc016802f00be037407880bb1e5e018420680bd0182017c06e802f0186037c79b820301f63cf2061c05f01ba0b4a060c05f01ba037c0f082d2817b00b405d80f100be03747978061081a002c0b982a505be3cda05dc00304de2e8205bc001017602b403d80f1016e000c7d18bc51f2502ee056807b016e0a9c001800700022e8474f86930d723e9c05d8e3b03ee057c83290471f5e12c41d681f0817703c40008f9300f6000c003814920ce0d1c7d740b780be03740008f30816b00047c940ad80023dca03fc0030169017e02f8001015a0ad47698e330506021202fc001015a017c15a807e815b02b4058c00100ed02b6016837681570a9c65440a982d607dc14240a3856a3e5a01dcf83098602a4017817f0a4a3e6c021803b05561ad435c86fb0f3208fc43a86170492041c7cf403b89860aac0a281831ee200ec18880a280771494021817f1f363dc40558f9f0b3600ec0fc86e90516004a055cf7102fe3e6c1ef8201040e0fbc29640a99f06130c2978f7101471bac1468ba1002a38e204fc2ed005d027602180958a4a3e9a044cf8701e23e0a043c03700ad00c606f833916fa01340184037806a00dc000819701be0a7a01bc455160603fc1d68037010e167c22a80350002065c070802f18d6131404e40858272022201bc6790a7e00dc04a80c4806f19e4042839b006e128413140858b3e115417f8b35010a0bfc043860b097a038426d409d85860dba04bc001005d02560cd8096810f021c0008273006a3ebc04a80df06ca02660108dde812f115406d8678812b000404380351f5e00ac770408780020eac04380bd006a05c2043c087066e00d412c408f97d23742044c02b160d021e00c8152810b0e6c33c407b80023e1203cc04300c714a41f540578a4a010e02183e280a300d41014043808600846ed81e10042376c0288021009a376a025c1f7076e0e92021c37f1f5500be01781cf1f2900be00c80d9005e0106026838302fa01140f180f8805f0a047d1402383c632a2007c01b00250026821800f005e0ce419f800100120c6c13b81df016e0c840f582f3048211842778291024a1f943e287df1006088424e81d30dbe2d7401181288013000419f833b0a3e0cf40258063010a122c0908057002600240a7830901460cec28f833d0ff21614071400980020cfc02b80130676012c04281210916018c141800b0672002400787d5030a021c3fc809f01321f9c3df80e906061fac07b87c7008601043f981c9038e348c03c807b0ffe05743fa83431e5d021e02b833b067a003c1fb83b901aa040a02bc33b00960cfc00080850242122c14180cd00c602ac3f5808706121f5407b87c70422015c19e813107e9021e06680630156024419d804b067e000404281210916017c017867d0fce02b42ad80b0810b018c0258009010a033404380af03420302043c085019a018c055852104220c2c02b80950be50216000804b00460a0a03ec5271f4d0196013801280c7012c000833f00160ce4290833b0012003c08f80bb00fa034404281cb032a0b6c054846109de09ac3f287ef0fc20d440f2815d1ede018c7bb404b81ea022428f800106720cec19e802f05ca031c009804b033e0c24182830d012e021c2c280e3011e1f8c3fe87e90ff201942ea820b1f9d025e00980f3067e0cec28f833d077e04242418585091a128c07187fb0ffa1fa43e185d10219012e044833f00160cec06180970096000419f8089018e002c290833b013a047415b8482813b0cf400983190676147c07285850139025e02580d50112031c19d833d07ed012e0008089018e004c005833b0a3e0cf4025811d06060c1c04b80a381460ff204bc33b0a3e0cf42c280968097022400780c9025a128402540c9867e0cec241409781c61f8c3de80970fa5031e00580cd034602ac08e80c9094a0452044c009018e0334044832d010b003c05d807d010a072a044c0c700ae02c40638057019a002c007808902d202ac08e8095812a078c1ae40c786760cf406383fd042e000400980e30fc61734079802f03c606443ee82690442075c3f481330db1031e06380e701eb078c0c840e78676147c19e86610469034600780bb05ba01f2063c0e700020cfc005852100120cf40ca80e900fa) (ReplayFast.packedGroup 6 0xb8414c84251e5d003e0008f99001e001400380010142373c1c58fa1064e0aa436380311c71003e00380010142373c19d8f99147a3e6c638805100263e7c038809f01ae1daa004c0010a4e14a4021801f005e00240228dd7001e001400380010a52010c293801f005e00542838fbd001201146eb80210006216419d8ea5088e05ec03883cd016638f40778f37004e07cc0f78025005212c4840862e805300140008f89193e328c7de8b0d096600a44d7806e8053000402182b3013618840ee8b1109ea27ec31e826d0f5205e45564025800a0092013c00500023ef47528447144600960fe845a8013000401380130066000c0108dd700520024012403380020cec03880251d49009e0008027000602840424025800a00047de80b301de3cdc012801109d2078c050810f00060a241188027014e004a012c005000e38f47de844703da375c00d8013004a1bac0f3820100b201ba012c6930e3a01ac0198348802b001c000801503da00dc1548f88802b00140008fbd008a3a946eb8393004a38f400a80351f1100de00280071f7a00940f44035800e0aa425f8a4700421bfc297800280530004752401f8052020400280010a4e38f47de8f891d4a034c23a807f0022375c00ec021003600740018013003e01da014c0010a52010c0148506804b1bac33f9055057a0152003c0010a0a001c0008f70800f00941bf8049002601240018007009a014a012c0910386000400d8dca803f0fbc023400b84f63cba001c00300023e9a001c0030a4e02d2001c0030002002c0174003800a00047d2807b004a00640568001178a3cc400f8019067200040018779011d00960058001005e01ec00280ad000200947d2401f802631c402b8fa880170e2c0058001006a007c6e8403580b6022403e400b800200bc03d8f73002201140f18ca905320aa4153800b1e620174269804f05d100c600a806d001d00a619e83fe804b0184005401780d23dc2002c0050002005c0008063004a00040098035038605c2012c0010052001405180430a4a00d47d38025000a028c03c4029867e01c2012c04d007900160008025000a3e240528025000a00040438f88804b00940008092804b000401a809c802f028c021400d80121c4a002c001000a005c7bd8053002201140f68025005e0cfc008800d004e004c03887791c6a3cac1d9821d0e4e1a3c8238e98802f00140108017004e004c014805e804b017c0324017867e00340138013004200140178017004a00a60088406804b003419f801300e203cc3bc80251ad602341d98b6904390096022825b03da092429382751e6d005e6ec8011008a096c3bc81ed049209d479c4005801a0cfc00080050022011412d81ed049202640388779009a3cbc13a8f70800b00040298001001a0cfc01280370032058402180290b4a01d40458005005e005c22180650302008404182d31b2e375c125804a80530004032800100160064006833f040a1de4018802f004236ec6ee81551bb100960008712801b00a401c802b006a00ec01c833f004a007402d8dd10022003201dc039006a02a40558029005e02bc01d8f31004a00740d587548077007401a8dd1002238ec01d85a51742002c35c80731d3d00ee01a8dd100220a9c71d80b11f2600ec7d68261007d02c601a8037000a010c5d08e9f08861a94157403b806a37441538e3b067e0d040df84c51f5e00ec03c40af806a0cfc0388024805300a401c40ab815200d405640a9805600e204cc0270002004a01cc0011d9a02c401c80990022078c0558eba81470cfc0ea8001006e00d400580a31f063dc47c980cf0e25028e19f81d50002002c2938001006a3de47d38f89019e00f204fcf831ee23a7471c8f991e5e0bec535828c813300d401c802500221d5204ac0011f05024e01b803500f9009601282cf0025015e596805681130ce400c800c80fb01f47c94083804201c46b5404f8106013a042c01b1bad000e00183ba8103000c16b40058006001203fc0030a2d01c60018b7c80db000c1a2405f8006087a004c00300110036001800c809f000c0b2400b809e002c1bf8fae8017013c0058098809f141c7d0404793ee041420f83668077075407d403986b6021200fc01f010100960128038802f005c07e400b801604ac7d7400b8006009c00980090099001e51b80038076002c00380430006011c06c8094800f001c00e80070016000c02380d901e630a40c9802b1ba1011e003802b0016011c0788f93066a001a023c00b000e011c01580351f0a013c07080351e620a9c0038003195200740f18dd0809f00d47b94047808e00ec027814700023e92027c00b01463e92023c0011f0d00ee0158006801700a4003c00100be037c003800b072e3e5a005c00100be037c00382b51f4a0a74187800700be037c7c380dd1e6a0a9c0018022800f000c00380d9000203c47b880f100be037c0448e9d01ba3cbc003807f001605fc04f400b80fe027c0788f9b01e2002c0168013022e06cc7d083ff008500b60cc8f9900763e82003c02d008e001c05b80f1009e00bc7b881b100a5013e0168007016e013c029c0211b95013e0788f7100e203c40268f70805b00b405b4047816e00b41e48007817602dc01680f100be03740038f2f1e6e011c29280bf1e75011e02f80dd016e00b40788f2f009a31aa003c04f005a)) (q (ReplayFast.packedGroup 2 0x2f14017400b86b600840334009800e00240008f99001a025c0408e3903ee001400380011f2e3e0c0058b4d0492096c6e7801d0042006c7978003005a004a005c00705520a9c0058fa0801b002404a8001001201e4000800f0006004403280010019004614d8007000200840158dcf1da200440f18023002e) (ReplayFast.packedGroup 1 0x480890012000406580028003002402080050002002414e800b000d00060008360801700640008339001600ac010808d00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28606 : (runProg 6 (evenMask 217) (s28606,get4 s28606 0) p28606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h82 h83 h85 h89 h110 h111 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s28606 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4656,Z7738,(R u65 Z20 65)⟩,⟨Z1148,Z5417,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z6184 u74 74) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3080 116),Z6847,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z292,Z4879,Z292,Z292⟩,⟨(R u32 Z1426 32),Z5592,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6344,Z2235,Z2235⟩,⟨Z3328,Z7142,Z3328,Z3328⟩⟩,⟨⟨Z539,Z5066,Z539,Z539⟩,⟨(R u96 Z1602 96),Z5752,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),Z6554,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3561,Z7354,Z3561,Z3561⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5213,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u116 Z1858 116),Z6004,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2836 u115 115),(R Z6736 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3854,(R (R Z7577 u83 83) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4756,(R Z7809 u118 118),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1206 32),Z5473,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),(R Z6228 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3140,(R Z6875 u118 118),Z3140,Z3140⟩⟩,⟨⟨Z330,Z4915,Z330,Z330⟩,⟨Z1478,Z5652,Z1478,Z1478⟩,⟨(R u112 Z2273 112),(R (R Z6430 u83 83) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3412,(R (R Z7219 u74 74) u83 83),Z3412,Z3412⟩⟩,⟨⟨Z567,Z5107,Z567,Z567⟩,⟨(R u96 Z1647 96),Z5816,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2518 113),Z6590,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,(R Z7391 u118 118),Z3644,Z3644⟩⟩,⟨⟨Z764,Z5240,Z764,Z764⟩,⟨Z1911,(R Z6052 u83 83),Z1911,Z1911⟩,⟨(R u113 Z2930 113),(R (R Z6759 u74 74) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3875,(R Z7596 u83 83),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z184,Z4781,Z184,Z184⟩,⟨Z1250,Z5505,Z1250,Z1250⟩,⟨Z2135,Z6260,Z2135,Z2135⟩,⟨Z3182,Z6992,Z3182,Z3182⟩⟩,⟨⟨Z372,Z4980,Z372,Z372⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R Z6466 u85 85),Z2313,Z2313⟩,⟨Z3455,Z7297,Z3455,Z3455⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5141,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u113 Z2724 113),Z6644,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3703,(R Z7424 u85 85),Z3703,Z3703⟩⟩,⟨⟨(R u82 Z923 82),Z5266,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1951,Z6100,Z1951,Z1951⟩,⟨Z2991,Z6784,Z2991,Z2991⟩,⟨Z4032,(R Z7615 u83 83),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z261,Z4825,Z261,Z261⟩,⟨Z1376,Z5555,Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6304 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3255,(R Z7104 u83 83),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z450 65),Z5045,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1560 96),Z5730,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6508 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3515,(R Z7331 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z667,Z5173,Z667,Z667⟩,⟨(R (R Z1786 u33 33) u51 51),Z5950,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2797,Z6712,Z2797,Z2797⟩,⟨Z3761,Z7459,Z3761,Z3761⟩⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5299,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z2004,Z6136,Z2004,Z2004⟩,⟨Z3032,(R Z6819 u85 85),Z3032,Z3032⟩,⟨Z4344,(R (R Z7662 u85 85) u118 118),Z4344,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4733,Z7747,(R u65 Z30 65)⟩,⟨Z1161,Z5429,Z1161,Z1161⟩,⟨(R u48 Z2045 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3101,Z6852,Z3101,Z3101⟩⟩,⟨⟨Z296,Z4894,Z296,Z296⟩,⟨(R u96 Z1440 96),Z5601,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u111 111),(R (R Z6404 u83 83) u85 85),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3337,Z7151,Z3337,Z3337⟩⟩,⟨⟨Z545,Z5070,Z545,Z545⟩,⟨(R u96 Z1606 96),Z5794,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),Z6562,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3579,Z7360,Z3579,Z3579⟩⟩,⟨⟨Z737,Z5220,Z737,Z737⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨Z2843,(R Z6743 u118 118),Z2843,Z2843⟩,⟨Z3861,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4761,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1216 32),Z5477,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6236,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3154,Z6880,Z3154,Z3154⟩⟩,⟨⟨Z341,Z4924,Z341,Z341⟩,⟨Z1484,Z5661,Z1484,Z1484⟩,⟨(R u112 Z2281 112),(R Z6436 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3433,(R (R Z7225 u74 74) u83 83),Z3433,Z3433⟩⟩,⟨⟨Z590,Z5117,Z590,Z590⟩,⟨(R u96 Z1651 96),Z5831,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6602,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3663,Z7396,Z3663,Z3663⟩⟩,⟨⟨(R Z775 u111 111),Z5253,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1922,Z6062,Z1922,Z1922⟩,⟨(R u50 Z2957 50),(R Z6763 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3879,(R Z7601 u83 83),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4800,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1307,Z5524,Z1307,Z1307⟩,⟨Z2146,Z6268,Z2146,Z2146⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7048 u74 74) u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z378,Z4996,Z378,Z378⟩,⟨(R u32 Z1531 32),Z5704,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2319,(R Z6480 u85 85),Z2319,Z2319⟩,⟨Z3462,Z7303,Z3462,Z3462⟩⟩,⟨⟨Z647,Z5145,Z647,Z647⟩,⟨(R (R Z1734 u2 2) u33 33),Z5864,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u50 Z2747 50),(R Z6676 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3710,(R Z7437 u89 89),Z3710,Z3710⟩⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5278,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨(R Z1972 u110 110),Z6108,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2997 u114 114),Z6792,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4124,(R (R Z7624 u83 83) u118 118),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4850,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1405,Z5564,Z1405,Z1405⟩,⟨Z2192,Z6314,Z2192,Z2192⟩,⟨(R Z3262 u111 111),(R Z7109 u85 85),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z475,Z5054,Z475,Z475⟩,⟨(R u32 Z1574 32),Z5738,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z6522 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3522,(R Z7339 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5964 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2815,Z6716,Z2815,Z2815⟩,⟨Z3810,(R Z7480 u118 118),Z3810,Z3810⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5305,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2010,(R Z6152 u118 118),Z2010,Z2010⟩,⟨Z3044,(R Z6827 u85 85),Z3044,Z3044⟩,⟨Z4484,(R Z7694 u89 89),Z4484,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4743,(R Z7771 u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1194,Z5453,Z1194,Z1194⟩,⟨(R u112 Z2061 112),(R Z6200 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R Z6858 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z300,Z4901,Z300,Z300⟩,⟨(R u96 Z1452 96),Z5618,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z6412 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,Z7167,Z3375,Z3375⟩⟩,⟨⟨Z554,Z5083,Z554,Z554⟩,⟨(R u32 Z1629 32),Z5800,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z6570,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,Z7366,Z3615,Z3615⟩⟩,⟨⟨Z741,Z5227,Z741,Z741⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6032,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2866 u52 52),Z6747,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3866,(R (R Z7587 u83 83) u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4766,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1229 96),Z5484,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,(R Z6244 u83 83),Z2113,Z2113⟩,⟨Z3158,(R (R Z6904 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨(R Z348 u67 67),Z4933,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1502,Z5676,Z1502,Z1502⟩,⟨Z2295,(R Z6448 u83 83),Z2295,Z2295⟩,⟨Z3439,(R (R Z7267 u74 74) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z614 u74 74),Z5127,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),Z5836,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2674 116),Z6620,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3670,(R Z7414 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1930,Z6076,Z1930,Z1930⟩,⟨Z2962,Z6770,Z2962,Z2962⟩,⟨Z3883,(R Z7605 u83 83),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4806,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u82 Z1348 82),Z5531,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2164,Z6280,Z2164,Z2164⟩,⟨Z3228,(R Z7077 u118 118),Z3228,Z3228⟩⟩,⟨⟨Z383,Z5007,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,(R Z6490 u85 85),Z2340,Z2340⟩,⟨Z3467,(R Z7322 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z652,Z5158,Z652,Z652⟩,⟨Z1756,Z5870,Z1756,Z1756⟩,⟨(R u50 Z2751 50),(R Z6688 u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3733,Z7449,Z3733,Z3733⟩⟩,⟨⟨Z989,Z5284,Z989,Z989⟩,⟨Z1977,(R Z6118 u83 83),Z1977,Z1977⟩,⟨Z3006,(R Z6809 u83 83),Z3006,Z3006⟩,⟨Z4212,(R Z7629 u83 83),Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z277,Z4857,Z277,Z277⟩,⟨(R (R Z1410 u83 83) u89 89),Z5579,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2205,Z6322,Z2205,Z2205⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7128,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5058,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1578 32),Z5744,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6532 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3528,(R Z7344 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z679,Z5189,Z679,Z679⟩,⟨Z1845,Z5972,Z1845,Z1845⟩,⟨Z2822,Z6722,Z2822,Z2822⟩,⟨Z3826,(R (R Z7568 u83 83) u85 85),Z3826,Z3826⟩⟩,⟨⟨Z1099,Z5309,Z1099,Z1099⟩,⟨Z2019,Z6162,Z2019,Z2019⟩,⟨(R Z3050 u115 115),(R (R Z6834 u89 89) u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4536,(R (R Z7700 u89 89) u118 118),Z4536,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4751,(R Z7787 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1198 u85 85),Z5460,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2070 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6862,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z309,Z4908,Z309,Z309⟩,⟨Z1466,Z5634,Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R Z6420 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z562 u67 67),Z5101,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),Z5811,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R Z6582 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3619,Z7373,Z3619,Z3619⟩⟩,⟨⟨Z748,Z5233,Z748,Z748⟩,⟨Z1901,Z6040,Z1901,Z1901⟩,⟨(R Z2890 u118 118),(R (R Z6752 u74 74) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3871,(R (R Z7592 u83 83) u118 118),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z178,Z4773,Z178,Z178⟩,⟨(R u96 Z1242 96),Z5499,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2128,(R Z6252 u89 89),Z2128,Z2128⟩,⟨Z3175,(R Z6961 u83 83),Z3175,Z3175⟩⟩,⟨⟨Z353,Z4961,Z353,Z353⟩,⟨(R Z1515 u89 89),Z5684,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2308,(R Z6456 u85 85),Z2308,Z2308⟩,⟨Z3447,(R Z7287 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z621,Z5137,Z621,Z621⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5852,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6636 u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3680,(R Z7419 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5262,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨Z2979,Z6778,Z2979,Z2979⟩,⟨Z3984,(R Z7610 u83 83),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4812,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1364,Z5538,Z1364,Z1364⟩,⟨(R Z2183 u110 110),Z6288,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3235,(R Z7099 u83 83),Z3235,Z3235⟩⟩,⟨⟨Z404,Z5027,Z404,Z404⟩,⟨(R u96 Z1556 96),Z5723,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6498 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3508,(R (R Z7327 u83 83) u118 118),Z3508,Z3508⟩⟩,⟨⟨Z658,Z5163,Z658,Z658⟩,⟨(R Z1763 u114 114),(R Z5887 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2758 u53 53),Z6700,(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3756,Z7454,Z3756,Z3756⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5290,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1996,(R Z6124 u85 85),Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6814 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4240,(R Z7648 u85 85),Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z287,Z4871,Z287,Z287⟩,⟨(R u32 Z1418 32),Z5584,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7134,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z519,Z5062,Z519,Z519⟩,⟨(R u32 Z1582 32),Z5748,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),Z6542,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,(R Z7350 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z697,Z5202,Z697,Z697⟩,⟨(R u116 Z1850 116),(R Z5986 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2829,Z6730,Z2829,Z2829⟩,⟨Z3830,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3830,Z3830⟩⟩,⟨⟨(R Z1121 u18 18),Z5368,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z2027 u111 111),(R Z6172 u74 74),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3056,(R Z6843 u118 118),Z3056,Z3056⟩,⟨Z4628,(R Z7714 u89 89),Z4628,Z4628⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4664,Z7739,(R u65 Z21 65)⟩,⟨Z1152,Z5422,Z1152,Z1152⟩,⟨(R u48 Z2038 48),(R (R Z6186 u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3081,Z6848,Z3081,Z3081⟩⟩,⟨⟨Z293,Z4881,Z293,Z293⟩,⟨(R u32 Z1430 32),Z5594,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2236 u111 111),Z6346,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3331,Z7143,Z3331,Z3331⟩⟩,⟨⟨Z541,Z5067,Z541,Z541⟩,⟨(R u96 Z1603 96),Z5785,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),Z6556,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3564,(R Z7357 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z724,Z5214,Z724,Z724⟩,⟨(R u116 Z1860 116),(R Z6012 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2838 u115 115),Z6738,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3858,(R (R Z7578 u83 83) u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4757,Z7814,(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1209 32),Z5474,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R Z6230 u74 74),Z2083,Z2083⟩,⟨Z3151,(R Z6876 u118 118),Z3151,Z3151⟩⟩,⟨⟨Z335,Z4916,Z335,Z335⟩,⟨Z1479,Z5655,Z1479,Z1479⟩,⟨(R u112 Z2274 112),(R (R Z6431 u83 83) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3415,(R (R Z7220 u74 74) u83 83),Z3415,Z3415⟩⟩,⟨⟨Z569,Z5110,Z569,Z569⟩,⟨(R u96 Z1648 96),Z5825,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6592,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3654,Z7392,Z3654,Z3654⟩⟩,⟨⟨Z767,Z5242,Z767,Z767⟩,⟨Z1918,(R Z6054 u85 85),Z1918,Z1918⟩,⟨(R u113 Z2933 113),(R Z6760 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3876,(R Z7597 u83 83),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z185,Z4782,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5506,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,⟨Z3184,Z7031,Z3184,Z3184⟩⟩,⟨⟨Z374,Z4982,Z374,Z374⟩,⟨(R u32 Z1521 32),Z5697,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R Z6468 u85 85),Z2314,Z2314⟩,⟨Z3456,Z7298,Z3456,Z3456⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5142,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1723,Z5860,Z1723,Z1723⟩,⟨(R (R Z2731 u85 85) u118 118),Z6648,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3704,(R (R Z7429 u85 85) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u82 Z926 82),Z5267,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1957,(R Z6102 u74 74),Z1957,Z1957⟩,⟨(R Z2993 u114 114),Z6785,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4092,(R Z7616 u83 83),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z262,Z4831,Z262,Z262⟩,⟨Z1380,Z5561,Z1380,Z1380⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6306 u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3258 u111 111),(R Z7105 u83 83),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5046,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1561 96),Z5731,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3517,(R (R Z7332 u85 85) u89 89),Z3517,Z3517⟩⟩,⟨⟨Z668,Z5177,Z668,Z668⟩,⟨Z1796,Z5951,Z1796,Z1796⟩,⟨Z2807,Z6713,Z2807,Z2807⟩,⟨Z3762,Z7460,Z3762,Z3762⟩⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),Z5301,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨Z3035,(R Z6820 u85 85),Z3035,Z3035⟩,⟨Z4392,(R Z7688 u89 89),Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4736,Z7750,(R u65 Z32 65)⟩,⟨Z1164,Z5430,Z1164,Z1164⟩,⟨(R u48 Z2048 48),(R Z6194 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,Z6853,Z3105,Z3105⟩⟩,⟨⟨Z297,Z4897,Z297,Z297⟩,⟨(R u96 Z1445 96),Z5602,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u111 111),(R (R Z6406 u83 83) u89 89),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3339,Z7154,Z3339,Z3339⟩⟩,⟨⟨Z548,Z5071,Z548,Z548⟩,⟨(R u96 Z1607 96),Z5796,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),Z6564,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3589,Z7361,Z3589,Z3589⟩⟩,⟨⟨Z738,Z5221,Z738,Z738⟩,⟨Z1871,Z6026,Z1871,Z1871⟩,⟨Z2844,Z6744,Z2844,Z2844⟩,⟨Z3862,(R (R Z7584 u83 83) u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4762,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1218 32),Z5478,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6241 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3155,Z6882,Z3155,Z3155⟩⟩,⟨⟨Z342,Z4926,Z342,Z342⟩,⟨Z1485,Z5662,Z1485,Z1485⟩,⟨(R u112 Z2285 112),(R Z6438 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3434,(R (R Z7226 u74 74) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z591,Z5120,Z591,Z591⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2671 116),(R Z6612 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3665,(R (R Z7411 u83 83) u85 85),Z3665,Z3665⟩⟩,⟨⟨Z777,Z5254,Z777,Z777⟩,⟨Z1923,Z6064,Z1923,Z1923⟩,⟨Z2958,(R Z6766 u83 83),Z2958,Z2958⟩,⟨Z3880,(R Z7602 u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4802,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1317,Z5526,Z1317,Z1317⟩,⟨Z2156,(R Z6274 u118 118),Z2156,Z2156⟩,⟨Z3211,(R Z7055 u83 83),Z3211,Z3211⟩⟩,⟨⟨Z379,Z5000,Z379,Z379⟩,⟨(R u32 Z1532 32),Z5705,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2320,(R Z6482 u85 85),Z2320,Z2320⟩,⟨Z3463,Z7306,Z3463,Z3463⟩⟩,⟨⟨Z648,Z5146,Z648,Z648⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨Z2748,(R Z6680 u118 118),Z2748,Z2748⟩,⟨Z3716,Z7444,Z3716,Z3716⟩⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5280,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6110,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2998 u114 114),(R (R Z6806 u83 83) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4148,(R (R Z7625 u83 83) u118 118),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4851,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5565,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2193,Z6316,Z2193,Z2193⟩,⟨Z3264,(R Z7118 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨(R u32 Z1575 32),Z5741,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z6524 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3524,(R Z7340 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z676,Z5184,Z676,Z676⟩,⟨(R (R Z1817 u67 67) u115 115),Z5966,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2816,(R Z6718 u83 83),Z2816,Z2816⟩,⟨Z3823,(R Z7482 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5306,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2013,Z6154,Z2013,Z2013⟩,⟨(R Z3046 u115 115),(R Z6828 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4492,(R Z7695 u89 89),Z4492,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4744,Z7778,(R u65 Z65 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5454,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R Z6202 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,Z6859,Z3121,Z3121⟩⟩,⟨⟨(R u3 Z305 3),Z4903,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1456 96),Z5623,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R Z6414 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3378,(R (R Z7175 u74 74) u83 83),Z3378,Z3378⟩⟩,⟨⟨Z557,Z5093,Z557,Z557⟩,⟨(R u32 Z1633 32),Z5807,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),Z6572,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3616,Z7367,Z3616,Z3616⟩⟩,⟨⟨Z745,Z5230,Z745,Z745⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6034 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2872 116),(R Z6748 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3868,(R Z7588 u83 83),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4767,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u96 Z1232 96),Z5487,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,(R Z6246 u85 85),Z2116,Z2116⟩,⟨Z3163,(R Z6919 u83 83),Z3163,Z3163⟩⟩,⟨⟨(R Z349 u67 67),Z4935,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1508,Z5678,Z1508,Z1508⟩,⟨Z2300,(R (R Z6450 u85 85) u89 89),Z2300,Z2300⟩,⟨Z3441,(R (R Z7283 u74 74) u118 118),Z3441,Z3441⟩⟩,⟨⟨Z616,Z5129,Z616,Z616⟩,⟨(R u96 Z1656 96),Z5837,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6622,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3672,(R Z7415 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1931,(R Z6082 u118 118),Z1931,Z1931⟩,⟨(R u50 Z2964 50),Z6771,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3884,(R (R Z7607 u83 83) u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4807,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1351 82),Z5533,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2165,Z6282,Z2165,Z2165⟩,⟨Z3232,(R (R Z7096 u83 83) u89 89),Z3232,Z3232⟩⟩,⟨⟨Z385,Z5011,Z385,Z385⟩,⟨(R u96 Z1546 96),Z5718,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,(R Z6492 u85 85),Z2341,Z2341⟩,⟨Z3500,(R Z7323 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z653,Z5159,Z653,Z653⟩,⟨(R Z1759 u114 114),Z5871,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u50 Z2752 50),Z6692,(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3735,Z7450,Z3735,Z3735⟩⟩,⟨⟨(R Z1010 u18 18),Z5287,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1989,(R Z6119 u83 83),Z1989,Z1989⟩,⟨Z3009,(R Z6810 u83 83),Z3009,Z3009⟩,⟨Z4224,(R Z7632 u83 83),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z281,Z4858,Z281,Z281⟩,⟨(R Z1411 u83 83),Z5581,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2209,Z6324,Z2209,Z2209⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7130,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z512,Z5059,Z512,Z512⟩,⟨(R u32 Z1579 32),Z5745,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6534,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3531,(R Z7345 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z680,Z5191,Z680,Z680⟩,⟨Z1846,(R Z5978 u83 83),Z1846,Z1846⟩,⟨Z2823,Z6723,Z2823,Z2823⟩,⟨Z3827,(R (R Z7569 u83 83) u85 85),Z3827,Z3827⟩⟩,⟨⟨Z1103,Z5310,Z1103,Z1103⟩,⟨Z2022,Z6166,Z2022,Z2022⟩,⟨(R Z3051 u115 115),Z6839,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4568,(R Z7701 u89 89),Z4568,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4753,(R Z7789 u118 118),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5462,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3132,(R Z6864 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z310,Z4909,Z310,Z310⟩,⟨Z1471,Z5635,Z1471,Z1471⟩,⟨(R u48 Z2260 48),(R Z6422 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z563 u67 67),Z5103,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6584 u118 118),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3620,(R Z7388 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z749,Z5234,Z749,Z749⟩,⟨Z1905,Z6042,Z1905,Z1905⟩,⟨(R u113 Z2921 113),(R Z6754 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3872,(R Z7593 u83 83),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z180,Z4775,Z180,Z180⟩,⟨(R u96 Z1244 96),Z5501,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2130,Z6254,Z2130,Z2130⟩,⟨Z3176,(R Z6962 u83 83),Z3176,Z3176⟩⟩,⟨⟨Z354,Z4962,Z354,Z354⟩,⟨(R Z1516 u85 85),Z5686,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2310,(R Z6458 u85 85),Z2310,Z2310⟩,⟨Z3451,(R Z7294 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z622,Z5138,Z622,Z622⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6638,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3684,(R Z7420 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5263,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1943,Z6094,Z1943,Z1943⟩,⟨Z2984,(R Z6780 u83 83),Z2984,Z2984⟩,⟨Z4008,(R Z7611 u83 83),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,Z5540,Z1371,Z1371⟩,⟨(R (R Z2184 u74 74) u110 110),Z6290,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3248,(R Z7100 u83 83),Z3248,Z3248⟩⟩,⟨⟨Z405,Z5028,Z405,Z405⟩,⟨(R u96 Z1557 96),Z5724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6500 u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3510,(R Z7328 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z659,Z5164,Z659,Z659⟩,⟨Z1765,Z5895,Z1765,Z1765⟩,⟨Z2787,Z6704,Z2787,Z2787⟩,⟨Z3758,(R Z7456 u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u82 Z1027 82),Z5291,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1999,(R Z6126 u89 89),Z1999,Z1999⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6815 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4248,(R Z7651 u85 85),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z289,Z4874,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5585,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6336,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7138,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z522,Z5063,Z522,Z522⟩,⟨(R u96 Z1599 96),Z5749,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z6544,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3557,(R Z7351 u89 89),Z3557,Z3557⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5203,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u116 Z1852 116),Z5992,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2833,(R Z6731 u74 74),Z2833,Z2833⟩,⟨Z3831,(R (R Z7574 u83 83) u85 85),Z3831,Z3831⟩⟩,⟨⟨(R u82 Z1133 82),Z5383,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2028 u111 111),(R Z6174 u74 74),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3075,Z6844,Z3075,Z3075⟩,⟨Z4640,Z7733,Z4640,Z4640⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4720,Z7740,(R u65 Z23 65)⟩,⟨Z1159,Z5423,Z1159,Z1159⟩,⟨(R u48 Z2039 48),(R (R Z6188 u74 74) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3086 116),Z6849,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z294,Z4884,Z294,Z294⟩,⟨(R u32 Z1431 32),Z5596,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2237 u111 111),Z6348,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3333,Z7144,Z3333,Z3333⟩⟩,⟨⟨Z542,Z5068,Z542,Z542⟩,⟨(R u96 Z1604 96),Z5788,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),Z6558,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3566,Z7358,Z3566,Z3566⟩⟩,⟨⟨Z735,Z5217,Z735,Z735⟩,⟨(R u116 Z1863 116),Z6016,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2839 u115 115),Z6739,(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3859,(R (R Z7579 u83 83) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4759,(R Z7845 u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1210 32),Z5475,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z6232 u74 74),Z2084,Z2084⟩,⟨Z3152,(R Z6877 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z336,Z4919,Z336,Z336⟩,⟨Z1482,Z5658,Z1482,Z1482⟩,⟨(R u112 Z2275 112),(R (R Z6432 u83 83) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3418,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z574,Z5114,Z574,Z574⟩,⟨(R u96 Z1649 96),Z5827,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6596,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3660,Z7394,Z3660,Z3660⟩⟩,⟨⟨(R Z773 u111 111),Z5243,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1919,(R Z6056 u85 85),Z1919,Z1919⟩,⟨(R u113 Z2936 113),(R Z6761 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3877,(R Z7598 u83 83),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z186,Z4783,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5507,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z6264,Z2144,Z2144⟩,⟨Z3191,(R (R Z7040 u74 74) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z375,Z4984,Z375,Z375⟩,⟨(R u32 Z1522 32),Z5700,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R (R Z6474 u85 85) u118 118),Z2315,Z2315⟩,⟨Z3458,Z7299,Z3458,Z3458⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5143,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u50 Z1724 50),Z5861,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 Z2745 50),Z6650,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3706,(R Z7434 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5272,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1963,(R Z6104 u74 74),Z1963,Z1963⟩,⟨(R Z2994 u114 114),(R Z6788 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4096,(R Z7617 u83 83),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z263,Z4843,Z263,Z263⟩,⟨Z1383,Z5562,Z1383,Z1383⟩,⟨Z2189,(R Z6308 u89 89),Z2189,Z2189⟩,⟨(R Z3260 u111 111),(R Z7106 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z471,Z5051,Z471,Z471⟩,⟨Z1572,Z5733,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3519,(R Z7333 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z669,Z5178,Z669,Z669⟩,⟨(R Z1812 u115 115),Z5954,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6714 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3763,Z7461,Z3763,Z3763⟩⟩,⟨⟨Z1044,Z5303,Z1044,Z1044⟩,⟨Z2007,Z6142,Z2007,Z2007⟩,⟨Z3037,(R Z6822 u85 85),Z3037,Z3037⟩,⟨Z4396,(R Z7690 u89 89),Z4396,Z4396⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4740,Z7751,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨(R u48 Z2050 48),(R Z6196 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,Z6854,Z3108,Z3108⟩⟩,⟨⟨Z298,Z4898,Z298,Z298⟩,⟨(R u96 Z1446 96),Z5603,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,(R (R Z6408 u83 83) u89 89),Z2242,Z2242⟩,⟨Z3341,(R Z7164 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z550,Z5072,Z550,Z550⟩,⟨(R u96 Z1608 96),Z5797,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),Z6566,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,Z7363,Z3613,Z3613⟩⟩,⟨⟨Z739,Z5222,Z739,Z739⟩,⟨Z1873,Z6028,Z1873,Z1873⟩,⟨(R Z2862 u52 52),Z6745,(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3863,(R (R Z7585 u83 83) u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4763,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1219 32),Z5479,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6242 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3156,Z6883,Z3156,Z3156⟩⟩,⟨⟨Z346,Z4930,Z346,Z346⟩,⟨Z1486,Z5673,Z1486,Z1486⟩,⟨(R u112 Z2286 112),(R Z6440 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3436,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z600,Z5122,Z600,Z600⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2672 116),Z6614,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3666,(R (R Z7412 u83 83) u89 89),Z3666,Z3666⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5256,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2959,(R Z6767 u85 85),Z2959,Z2959⟩,⟨Z3881,(R Z7603 u83 83),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4804,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1329 u18 18),Z5528,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2159,(R Z6276 u118 118),Z2159,Z2159⟩,⟨Z3222,Z7059,Z3222,Z3222⟩⟩,⟨⟨Z380,Z5001,Z380,Z380⟩,⟨(R u32 Z1533 32),Z5706,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,(R Z6484 u85 85),Z2338,Z2338⟩,⟨Z3464,(R (R Z7320 u83 83) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z650,Z5147,Z650,Z650⟩,⟨Z1751,Z5868,Z1751,Z1751⟩,⟨Z2749,(R Z6684 u118 118),Z2749,Z2749⟩,⟨Z3719,Z7445,Z3719,Z3719⟩⟩,⟨⟨Z941,Z5281,Z941,Z941⟩,⟨(R (R Z1975 u110 110) u118 118),Z6112,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2999,(R (R Z6807 u83 83) u89 89),Z2999,Z2999⟩,⟨Z4172,(R (R Z7626 u83 83) u118 118),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4852,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5574,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2203,Z6318,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7119 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5056,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1576 32),Z5742,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z6528 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3525,(R Z7342 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z677,Z5185,Z677,Z677⟩,⟨Z1818,Z5968,Z1818,Z1818⟩,⟨Z2817,(R Z6719 u85 85),Z2817,Z2817⟩,⟨Z3824,Z7483,Z3824,Z3824⟩⟩,⟨⟨Z1095,Z5307,Z1095,Z1095⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨(R Z3047 u115 115),(R Z6829 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4512,(R Z7696 u89 89),Z4512,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4746,Z7779,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5455,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),(R Z6206 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3128 u57 57),Z6860,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u3 Z306 3),Z4904,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1457 96),Z5624,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6416 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3392,(R (R Z7189 u74 74) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R Z559 u67 67),Z5097,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1636 32),Z5809,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2483 112),Z6574,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3617,Z7369,Z3617,Z3617⟩⟩,⟨⟨Z746,Z5231,Z746,Z746⟩,⟨Z1899,(R Z6036 u74 74),Z1899,Z1899⟩,⟨(R u116 Z2873 116),(R Z6749 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3869,(R Z7589 u83 83),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z158,Z4769,Z158,Z158⟩,⟨(R u96 Z1235 96),Z5493,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2119,(R Z6248 u85 85),Z2119,Z2119⟩,⟨Z3166,(R (R Z6959 u83 83) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R Z351 u67 67),Z4955,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5679,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2305,(R (R Z6452 u85 85) u89 89),Z2305,Z2305⟩,⟨Z3445,(R (R Z7284 u74 74) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R Z617 u74 74),Z5132,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),Z5849,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6624,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3675,(R Z7416 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5260,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1932,(R Z6084 u118 118),Z1932,Z1932⟩,⟨Z2965,(R Z6774 u118 118),Z2965,Z2965⟩,⟨Z3885,(R Z7608 u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4808,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5534,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2170,Z6284,Z2170,Z2170⟩,⟨Z3233,(R Z7097 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z392,Z5022,Z392,Z392⟩,⟨(R u96 Z1548 96),Z5720,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6494 u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3501,(R Z7324 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z656,Z5160,Z656,Z656⟩,⟨(R Z1761 u114 114),Z5872,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u50 Z2753 50),Z6696,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3739,Z7452,Z3739,Z3739⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5288,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1990,(R Z6120 u83 83),Z1990,Z1990⟩,⟨Z3018,(R Z6811 u83 83),Z3018,Z3018⟩,⟨Z4232,(R (R Z7633 u85 85) u89 89),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z282,Z4868,Z282,Z282⟩,⟨(R (R Z1412 u83 83) u89 89),Z5582,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2212,(R Z6330 u118 118),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7132 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u3 Z517 3),Z5060,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1580 32),Z5746,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6536,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3533,(R (R Z7348 u89 89) u118 118),Z3533,Z3533⟩⟩,⟨⟨Z694,Z5192,Z694,Z694⟩,⟨(R u116 Z1847 116),(R Z5980 u83 83),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2827,Z6724,Z2827,Z2827⟩,⟨Z3828,(R (R Z7570 u83 83) u85 85),Z3828,Z3828⟩⟩,⟨⟨Z1104,Z5312,Z1104,Z1104⟩,⟨(R Z2024 u111 111),Z6168,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3052,Z6840,Z3052,Z3052⟩,⟨Z4600,(R Z7702 u89 89),Z4600,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4754,(R Z7790 u118 118),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1201,Z5463,Z1201,Z1201⟩,⟨(R u112 Z2073 112),(R Z6222 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3133,Z6865,Z3133,Z3133⟩⟩,⟨⟨(R u3 Z317 3),Z4910,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1476,Z5636,Z1476,Z1476⟩,⟨(R u48 Z2261 48),(R Z6424 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R (R Z7217 u74 74) u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z564 u67 67),Z5104,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),Z5814,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R Z7389 u118 118),Z3639,Z3639⟩⟩,⟨⟨Z761,Z5236,Z761,Z761⟩,⟨Z1906,Z6044,Z1906,Z1906⟩,⟨(R u113 Z2924 113),(R Z6755 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3873,(R Z7594 u83 83),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z181,Z4776,Z181,Z181⟩,⟨(R u96 Z1245 96),Z5502,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨Z3179,(R (R Z6966 u83 83) u118 118),Z3179,Z3179⟩⟩,⟨⟨Z356,Z4965,Z356,Z356⟩,⟨(R (R Z1517 u85 85) u89 89),Z5692,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2311,(R Z6460 u85 85),Z2311,Z2311⟩,⟨Z3452,(R Z7295 u85 85),Z3452,Z3452⟩⟩,⟨⟨Z628,Z5139,Z628,Z628⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5856,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2718 113),Z6640,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3699,(R Z7421 u83 83),Z3699,Z3699⟩⟩,⟨⟨(R u82 Z920 82),Z5264,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1946,Z6096,Z1946,Z1946⟩,⟨Z2985,(R Z6781 u85 85),Z2985,Z2985⟩,⟨Z4020,(R (R Z7613 u83 83) u118 118),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4818,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1374,Z5541,Z1374,Z1374⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6298 u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3250,(R (R Z7102 u83 83) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R u65 Z443 65),Z5029,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1558 96),Z5727,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2346 u110 110),(R Z6502 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3512,(R Z7329 u83 83),Z3512,Z3512⟩⟩,⟨⟨Z665,Z5165,Z665,Z665⟩,⟨(R u3 Z1774 3),(R Z5934 u118 118),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2795,Z6708,Z2795,Z2795⟩,⟨Z3759,Z7457,Z3759,Z3759⟩⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z5293,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z2001,Z6130,Z2001,Z2001⟩,⟨Z3028,(R Z6816 u83 83),Z3028,Z3028⟩,⟨Z4284,(R Z7653 u85 85),Z4284,Z4284⟩⟩⟩,⟨⟨⟨Z290,Z4875,Z290,Z290⟩,⟨(R u32 Z1420 32),Z5586,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6338,Z2230,Z2230⟩,⟨Z3320,(R Z7140 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u3 Z529 3),Z5064,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1600 96),Z5750,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z6550 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3559,(R Z7352 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5208,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u116 Z1854 116),Z5996,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2834 u115 115),Z6732,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3832,(R (R Z7575 u83 83) u85 85),Z3832,Z3832⟩⟩,⟨⟨(R u82 Z1138 82),Z5384,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z2029 u111 111),(R Z6176 u74 74),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3077 u52 52),Z6845,(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4648,Z7734,Z4648,Z4648⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4732,Z7741,(R u65 Z28 65)⟩,⟨Z1160,Z5427,Z1160,Z1160⟩,⟨(R u48 Z2044 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3092 116),(R Z6851 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z295,Z4889,Z295,Z295⟩,⟨(R u32 Z1432 32),Z5597,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2238 u111 111),(R (R Z6402 u83 83) u85 85),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3335,(R Z7147 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z544,Z5069,Z544,Z544⟩,⟨(R u96 Z1605 96),Z5792,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),Z6560,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,Z7359,Z3572,Z3572⟩⟩,⟨⟨Z736,Z5218,Z736,Z736⟩,⟨(R u116 Z1864 116),Z6018,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2840,Z6740,Z2840,Z2840⟩,⟨Z3860,(R (R Z7581 u83 83) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4760,(R Z7847 u118 118),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1215 32),Z5476,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6234,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3153,Z6878,Z3153,Z3153⟩⟩,⟨⟨Z340,Z4920,Z340,Z340⟩,⟨Z1483,Z5659,Z1483,Z1483⟩,⟨(R u112 Z2279 112),(R Z6434 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3432,(R (R Z7224 u74 74) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z588,Z5116,Z588,Z588⟩,⟨(R u96 Z1650 96),Z5830,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6600,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3661,Z7395,Z3661,Z3661⟩⟩,⟨⟨(R Z774 u111 111),Z5247,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1920,(R Z6058 u89 89),Z1920,Z1920⟩,⟨Z2946,(R Z6762 u74 74),Z2946,Z2946⟩,⟨Z3878,(R (R Z7600 u83 83) u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z187,Z4799,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5508,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z6266,Z2145,Z2145⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7044 u74 74),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z377,Z4986,Z377,Z377⟩,⟨(R u32 Z1523 32),Z5702,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2318,(R (R Z6476 u85 85) u118 118),Z2318,Z2318⟩,⟨Z3460,(R Z7302 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z645,Z5144,Z645,Z645⟩,⟨(R u50 Z1729 50),Z5862,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 Z2746 50),Z6652,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3708,(R Z7435 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5277,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6106,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2996 u114 114),Z6789,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4100,(R (R Z7623 u83 83) u118 118),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨Z1385,Z5563,Z1385,Z1385⟩,⟨Z2191,Z6310,Z2191,Z2191⟩,⟨(R Z3261 u111 111),(R Z7108 u85 85),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z472,Z5053,Z472,Z472⟩,⟨(R u32 Z1573 32),Z5737,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R Z6520 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3521,(R (R Z7338 u85 85) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z670,Z5182,Z670,Z670⟩,⟨(R (R Z1814 u67 67) u115 115),Z5956,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2811 u53 53),Z6715,(R Z2811 u53 53),(R Z2811 u53 53)⟩,⟨Z3764,Z7465,Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5304,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2009,(R Z6150 u118 118),Z2009,Z2009⟩,⟨Z3041,(R (R Z6824 u85 85) u118 118),Z3041,Z3041⟩,⟨Z4400,(R Z7693 u89 89),Z4400,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4742,Z7753,(R u65 Z62 65)⟩,⟨Z1173,Z5445,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R Z6198 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,Z6855,Z3109,Z3109⟩⟩,⟨⟨Z299,Z4900,Z299,Z299⟩,⟨(R u96 Z1451 96),Z5605,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6410 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,(R Z7166 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z551,Z5077,Z551,Z551⟩,⟨(R u32 Z1628 32),Z5798,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),Z6568,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3614,(R Z7365 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z740,Z5224,Z740,Z740⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6030,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2865 u52 52),Z6746,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3864,(R (R Z7586 u83 83) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,Z4764,Z141,Z141⟩,⟨(R u32 Z1221 32),Z5480,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6243 u83 83),Z2110,Z2110⟩,⟨Z3157,(R Z6888 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R Z347 u67 67),Z4932,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1489,Z5674,Z1489,Z1489⟩,⟨(R u112 Z2287 112),(R Z6444 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3437,(R (R Z7260 u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z612 u74 74),Z5126,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1654 96),Z5834,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2673 116),Z6616,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3668,(R Z7413 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1927,Z6074,Z1927,Z1927⟩,⟨(R u50 Z2960 50),Z6769,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3882,(R Z7604 u83 83),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4805,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1333 u18 18),Z5529,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2162,Z6278,Z2162,Z2162⟩,⟨Z3223,(R Z7069 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z382,Z5005,Z382,Z382⟩,⟨(R u32 Z1534 32),Z5707,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,(R Z6488 u85 85),Z2339,Z2339⟩,⟨Z3465,(R (R Z7321 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z651,Z5152,Z651,Z651⟩,⟨Z1753,Z5869,Z1753,Z1753⟩,⟨Z2750,(R Z6686 u118 118),Z2750,Z2750⟩,⟨Z3724,Z7446,Z3724,Z3724⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5283,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6117 u83 83),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3005,(R Z6808 u83 83),Z3005,Z3005⟩,⟨Z4200,(R Z7628 u83 83),Z4200,Z4200⟩⟩⟩,⟨⟨⟨Z276,Z4854,Z276,Z276⟩,⟨(R Z1409 u89 89),Z5576,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7123 u89 89) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5057,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1577 32),Z5743,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),(R Z6530 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3527,(R Z7343 u89 89),Z3527,Z3527⟩⟩,⟨⟨Z678,Z5186,Z678,Z678⟩,⟨(R Z1844 u52 52),Z5970,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2821,Z6721,Z2821,Z2821⟩,⟨Z3825,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3825,Z3825⟩⟩,⟨⟨Z1098,Z5308,Z1098,Z1098⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨(R Z3049 u115 115),(R Z6830 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4528,(R Z7698 u89 89),Z4528,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4750,Z7780,(R u65 Z68 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5459,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R Z6208 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6861,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z308,Z4906,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5625,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R Z6418 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R Z7193 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R Z560 u67 67),Z5100,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),Z5810,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2484 112),Z6576,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3618,(R Z7372 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z747,Z5232,Z747,Z747⟩,⟨Z1900,Z6038,Z1900,Z1900⟩,⟨(R u116 Z2885 116),(R (R Z6751 u74 74) u83 83),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3870,(R Z7590 u83 83),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z159,Z4771,Z159,Z159⟩,⟨(R u96 Z1241 96),Z5498,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2122,(R Z6250 u89 89),Z2122,Z2122⟩,⟨Z3167,(R (R Z6960 u83 83) u89 89),Z3167,Z3167⟩⟩,⟨⟨(R Z352 u67 67),Z4957,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5681,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2306,(R Z6454 u85 85),Z2306,Z2306⟩,⟨Z3446,(R (R Z7286 u74 74) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z618,Z5133,Z618,Z618⟩,⟨(R u96 Z1658 96),Z5850,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6628,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3677,(R (R Z7418 u83 83) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5261,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1934,Z6088,Z1934,Z1934⟩,⟨Z2978,Z6776,Z2978,Z2978⟩,⟨Z3886,(R Z7609 u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5537,Z1360,Z1360⟩,⟨Z2176,Z6286,Z2176,Z2176⟩,⟨Z3234,(R Z7098 u83 83),Z3234,Z3234⟩⟩,⟨⟨Z403,Z5025,Z403,Z403⟩,⟨(R u96 Z1549 96),Z5721,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6496 u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3503,(R Z7325 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z657,Z5161,Z657,Z657⟩,⟨(R Z1762 u114 114),Z5883,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2754,Z6698,Z2754,Z2754⟩,⟨Z3741,Z7453,Z3741,Z3741⟩⟩,⟨⟨(R (R Z1012 u18 18) u52 52),Z5289,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1993,(R Z6122 u85 85),Z1993,Z1993⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6813 u83 83) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4236,(R Z7643 u85 85),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z283,Z4870,Z283,Z283⟩,⟨Z1413,Z5583,Z1413,Z1413⟩,⟨Z2217,(R Z6332 u118 118),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7133,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z518,Z5061,Z518,Z518⟩,⟨(R u32 Z1581 32),Z5747,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6540,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3536,(R Z7349 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z695,Z5197,Z695,Z695⟩,⟨Z1848,(R Z5982 u85 85),Z1848,Z1848⟩,⟨Z2828,(R Z6726 u118 118),Z2828,Z2828⟩,⟨Z3829,(R (R Z7571 u83 83) u85 85),Z3829,Z3829⟩⟩,⟨⟨Z1105,Z5362,Z1105,Z1105⟩,⟨(R Z2025 u111 111),(R Z6170 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3055,Z6841,Z3055,Z3055⟩,⟨Z4620,(R Z7704 u89 89),Z4620,Z4620⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4755,Z7791,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1203 32),Z5468,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),(R Z6224 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3139,(R Z6874 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z320,Z4912,Z320,Z320⟩,⟨Z1477,Z5649,Z1477,Z1477⟩,⟨(R u112 Z2269 112),(R (R Z6429 u83 83) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,(R (R Z7218 u74 74) u83 83),Z3399,Z3399⟩⟩,⟨⟨Z565,Z5106,Z565,Z565⟩,⟨(R u96 Z1646 96),Z5815,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,(R Z7390 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z762,Z5239,Z762,Z762⟩,⟨Z1907,(R Z6050 u83 83),Z1907,Z1907⟩,⟨(R u113 Z2927 113),(R Z6756 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3874,(R Z7595 u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z182,Z4779,Z182,Z182⟩,⟨(R u96 Z1247 96),Z5503,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2134,Z6258,Z2134,Z2134⟩,⟨Z3181,(R Z6970 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z359,Z4971,Z359,Z359⟩,⟨(R (R Z1518 u85 85) u89 89),Z5694,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2312,(R Z6462 u85 85),Z2312,Z2312⟩,⟨Z3454,(R Z7296 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z634,Z5140,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5857,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),Z6642,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3701,(R Z7422 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R u82 Z921 82),Z5265,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1950,Z6098,Z1950,Z1950⟩,⟨Z2988,Z6783,Z2988,Z2988⟩,⟨Z4028,(R Z7614 u83 83),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z247,Z4822,Z247,Z247⟩,⟨Z1375,Z5551,Z1375,Z1375⟩,⟨(R Z2186 u74 74),(R Z6302 u85 85),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3252,(R Z7103 u83 83),Z3252,Z3252⟩⟩,⟨⟨(R u65 Z447 65),Z5037,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1559 96),Z5728,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z6506 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3514,(R Z7330 u83 83),Z3514,Z3514⟩⟩,⟨⟨Z666,Z5167,Z666,Z666⟩,⟨(R u3 Z1783 3),Z5946,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2796,Z6710,Z2796,Z2796⟩,⟨Z3760,Z7458,Z3760,Z3760⟩⟩,⟨⟨(R u82 Z1029 82),Z5298,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨Z3031,(R Z6817 u83 83),Z3031,Z3031⟩,⟨Z4288,(R (R Z7655 u85 85) u118 118),Z4288,Z4288⟩⟩⟩,⟨⟨⟨Z291,Z4878,Z291,Z291⟩,⟨(R u32 Z1425 32),Z5589,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z6342,Z2231,Z2231⟩,⟨Z3326,Z7141,Z3326,Z3326⟩⟩,⟨⟨Z531,Z5065,Z531,Z531⟩,⟨(R u96 Z1601 96),Z5751,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R Z6552 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3560,Z7353,Z3560,Z3560⟩⟩,⟨⟨(R Z721 u110 110),Z5211,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u116 Z1856 116),Z6002,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2835 u115 115),(R Z6735 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3852,(R (R Z7576 u83 83) u85 85),Z3852,Z3852⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5414,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R (R Z6182 u74 74) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3078 u52 52),Z6846,(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4652,Z7737,Z4652,Z4652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28606 ok28606)
