import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s36060 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359067) (lf 945840591928442906) (lf 2113540)) (node (lf 101716168335525) (lf 9371657643955939688476) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480331) (lf 9150548930943806783542) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 93466407551009) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648376964) (lf 878304192522305566) (lf 765703204037279782) (lf 918828891648376964)) (node (lf 7583703057) (lf 8043591150937750011934) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 9372081009808703979598) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 141303082811500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879239) (lf 7527109330774125920272) (lf 1062960569982206020) (lf 118207768879239)) (node (lf 12819325083) (lf 9150404808059149271080) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 1157518572655034388) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 693635714260353044) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431767) (lf 7527055291976643887128) (lf 52231030431767) (lf 52231030431767)) (node (lf 1728707) (lf 8855256906177794457646) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 88521021767706) (lf 1827033) (lf 1827033)) (node (lf 3260709) (lf 7748398205363540017174) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3309933) (lf 8560036937906308562980) (lf 1351813)) (node (lf 102816082665643) (lf 6863008536317934354460) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300559) (lf 9150566947541339553850) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 10805493828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113811198713999) (lf 1144052856904466556) (lf 945847188998209574) (lf 113811198713999)) (node (lf 12148056213) (lf 7896107270340352737310) (lf 12148056213) (lf 12148056213)) (node (lf 120960574963860) (lf 9298276037806919712880) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528305913909) (lf 7453223274187839537166) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 828750302635278484) (lf 8855364976076177129488) (lf 7919796292) (lf 828750302635278484)) (node (lf 12685107381) (lf 9298077839840896450600) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 88520619114516) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 8560054943508725055508) (lf 3285391) (lf 3285391))) (node (node (lf 1319071) (lf 7600878297068635340824) (lf 1319071) (lf 1319071)) (node (lf 127007083520135) (lf 9298077843139431333934) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876163) (lf 1157540563961659428) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 7748542320551616135190) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899282961) (lf 3375481) (lf 1062939679261229092) (lf 4899282961)) (node (lf 15906218155) (lf 9371864809538799108124) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 8855401035659521736776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 945866983227408458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090458612408334) (lf 6862891436130552741904) (lf 93466273546282) (lf 10035389090458612408334)) (node (lf 855785096552431766) (lf 9371927861033094037534) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 738678859104550926) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 8781415869095107444750) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102814874558603) (lf 6862900447727854010392) (lf 108859570946118) (lf 102814874558603)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1044923634303172630) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8781596016378737475604) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284316102788) (lf 9371846792941266337816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1044953874766045382) (lf 9371927869829187059758) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908841) (lf 1157533967026012198) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 6272631660065350516762) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13758505099) (lf 3383707) (lf 8781695104366632828964) (lf 13758505099)) (node (lf 131403384971431) (lf 7895963155152276619294) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 8855419052257054507084) (lf 16174948557) (lf 16174948557)) (node (lf 131407411798191) (lf 1071972170840522834) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 117110136283269) (lf 7379454313390888255504) (lf 945849388155682858) (lf 117110136283269)) (node (lf 16711622837) (lf 9297942731852075089960) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 1062938032275816462) (lf 5973385241) (lf 5973385241)) (node (lf 139653681987770) (lf 945833994858676238) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 10478164998020239958042) (lf 7379454317788934766616) (lf 8781713144053909782610) (lf 10478164998020239958042)) (node (lf 516153) (lf 9298086849239174463532) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 141297579491354) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 7748371183765775745046) (lf 3424537) (lf 3424537))) (node (node (lf 100617059360903) (lf 9150666008041444212760) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 9372026952319524274228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835670185) (lf 93469293445162) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 8707628899397204787226) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1044919783864991770) (lf 1138823)) (node (lf 101166412513444) (lf 6715371533333206204444) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 141300532297796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 900827139535339566) (lf 1062940778772856870) (lf 1171471)) (node (lf 1523894) (lf 9371765731446508404766) (lf 1523894) (lf 1523894)) (node (lf 64327672045637) (lf 9372026969911710318676) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011597586640) (lf 141303217045614) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118209782145159) (lf 7600959357463881646096) (lf 1044950569250865220) (lf 118209782145159)) (node (lf 12550758555) (lf 7896044225443127574568) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439179) (lf 1157533965818052628) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 738671707312914452) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550765582) (lf 8043564126041450856472) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463588810756) (lf 7527172397661583638574) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810649) (lf 1157516374705487908) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 891795194289618966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 747687706016137252) (lf 13355835527)) (node (lf 1053937981860438154) (lf 7527109337371195686940) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122609439695047) (lf 9372080998813587701818) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 945864784204152902) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198697607) (lf 6420151563962208682000) (lf 1044926380934758438) (lf 113811198697607)) (node (lf 31339772698647) (lf 8043699237328807100446) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 141296773898254) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 747675608032788494) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 909835984299442246) (lf 1269787)) (node (lf 12685058221) (lf 9150512894450206359592) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 747686058896179222) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 909808493555908628) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 8043708253324154880046) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128658297356482) (lf 1157554857613033508) (lf 128658297356482) (lf 128658297356482)) (node (lf 3522861) (lf 8707809041183276679190) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188989886728962052) (lf 3506553) (lf 7453376408669798318116) (lf 1188989886728962052)) (node (lf 15906349229) (lf 9371927859933582409756) (lf 15906349229) (lf 15906349229)) (node (lf 5436465169) (lf 9372062992111659581512) (lf 5436465169) (lf 5436465169)) (node (lf 1648386740367253582) (lf 1157554860163170378) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 15944596496389) (lf 7895909104260166680592) (lf 8781541985277836836906) (lf 15944596496389)) (node (lf 8120639543) (lf 9298275992726942973982) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 765700456868823054) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058409375531192) (lf 945833992576860174) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073901723) (lf 7822131139562495524888) (lf 945866980341727306) (lf 120409073901723)) (node (lf 12819325111) (lf 7379535393577343860780) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1157555956185153558) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 1044916485195890708) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 9371864807339775852568) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045382) (lf 9298276001523035996206) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500509225) (lf 1157540564095877158) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522881) (lf 738675009069023258) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10537279621) (lf 900827137522073616) (lf 1062939679932645412) (lf 10537279621)) (node (lf 131404458745999) (lf 7379472335485979164702) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948497) (lf 9372026965513663807564) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 115459526410322) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519248516) (lf 6862963493724590800912) (lf 8781713122063677227050) (lf 954862087519248516)) (node (lf 1531963) (lf 7600869298665473605672) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 88520216444942) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498824769596) (lf 1044913186795225102) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12684861595) (lf 7895963151853741735960) (lf 1071972167954841682) (lf 12684861595)) (node (lf 1564861) (lf 9150548925446248644652) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1157536165243994138) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 738672810045767702) (lf 3277083) (lf 3277083))) (node (node (lf 1035923583082487942) (lf 9372080980121890029592) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 8043681236124437119030) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 909820594022334506) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260747) (lf 945840589646626842) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1071941381495046170) (lf 1089541)) (node (lf 127555698237604) (lf 7895963154052764991516) (lf 127555698237604) (lf 127555698237604)) (node (lf 61029271330891) (lf 7896107285733515526202) (lf 61029271330891) (lf 61029271330891)) (node (lf 1639371844329504812) (lf 141301337702468) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 43433863667727) (lf 981891933633462330) (lf 7748524314949199642662) (lf 43433863667727)) (node (lf 11363464596172608667668) (lf 8043618172535514284062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 102762974726246480931749908) (lf 9372026971011221946454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389599349) (lf 666610817961197582) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870386017198214) (lf 9150485859658302554128) (lf 115456640434244) (lf 963870386017198214)) (node (lf 4094124061) (lf 7822320299542938452008) (lf 4094124061) (lf 4094124061)) (node (lf 14967070931) (lf 1157540562887917588) (lf 14967070931) (lf 14967070931)) (node (lf 2105585) (lf 747678906567671828) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104918) (lf 6715425574329711493144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179225630408775) (lf 8043681231726390607918) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 90168611078180) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 1062931982679834646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 891803995751956615) (lf 3375473) (lf 7748398213060121411620) (lf 891803995751956615)) (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 8855355999663247949896) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 1062958374515998790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842263877932630150) (lf 7526956208386795044880) (lf 1071947978564812838) (lf 7600842263877932630150)) (node (lf 65424633159703) (lf 8043708244528061857822) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 141303082745889) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 747675611254013966) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 7379400274593406222360) (lf 8707908146763358076998) (lf 50031738740763)) (node (lf 16980091037) (lf 9371909852132142661672) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 88520752922646) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 1071938082557165588) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681179164676) (lf 7600896311467144855576) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1646665) (lf 9371873826633658515502) (lf 1646665) (lf 1646665)) (node (lf 129757943210148) (lf 141298250973220) (lf 129757943210148) (lf 129757943210148)) (node (lf 3424565) (lf 1044917584707518486) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1663115) (lf 3375485) (lf 891802894092255268) (lf 1663115)) (node (lf 61026049810471) (lf 6420223629252828135454) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 8043735291414593568844) (lf 7583965257) (lf 7583965257)) (node (lf 1648386740299874350) (lf 141300801110090) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46732801187861) (lf 6420178585559972954128) (lf 8560199070791429079082) (lf 46732801187861)) (node (lf 8120639529) (lf 6641611585233067819048) (lf 8120639529) (lf 8120639529)) (node (lf 972895731106496662) (lf 891801246435426318) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980467899) (lf 8560181040999756775438) (lf 16980467899) (lf 16980467899))) (node (node (lf 981886983952629915) (lf 9150296712871999160344) (lf 1062960570653573194) (lf 981886983952629915)) (node (lf 12819292335) (lf 9150485875051465343020) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 141297311465494) (lf 6376087583) (lf 6376087583)) (node (lf 3277077) (lf 6272586621870053474326) (lf 3277077) (lf 3277077))) (node (node (lf 161631833489447) (lf 8855364980474223640600) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 7527172400960118521908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789404841) (lf 1071947981584711718) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 7748380193164053757978) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13758603409) (lf 878300893584719896) (lf 765703200681836582) (lf 13758603409)) (node (lf 1071961176664260750) (lf 7379481342685233922078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6107619411) (lf 8855401038958056620110) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762365821102) (lf 1071984265468428392) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 1071950177722286122) (lf 47832447000599)) (node (lf 12685107371) (lf 9150395800859894513704) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 725162013311025172) (lf 16711885013) (lf 16711885013)) (node (lf 1153060608667254972) (lf 1071934784425279502) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117414157133615939732) (lf 9297915701458217795608) (lf 1071984262448529512) (lf 8117414157133615939732)) (node (lf 1548449) (lf 9150666019036560490540) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 1157552657918656538) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 7305658333195195957270) (lf 3440925) (lf 3440925))) (node (node (lf 2751782949) (lf 6862900449926877265948) (lf 2751782949) (lf 2751782949)) (node (lf 59928551710789) (lf 9298077847537477845046) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941739) (lf 1044928582843695146) (lf 1941739) (lf 1941739)) (node (lf 3457357) (lf 8707755000186771390490) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 2483200005) (lf 3309929) (lf 747687702660694052) (lf 2483200005)) (node (lf 1342104577880981547) (lf 7379472334386467536924) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61029271330831) (lf 9371864826031473524794) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057873069) (lf 130852689133636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1216014783430770703) (lf 1117004870861127756) (lf 8560199068592405823526) (lf 1216014783430770703)) (node (lf 12416622757) (lf 9371783745845017919518) (lf 12416622757) (lf 12416622757)) (node (lf 120960776315090) (lf 9150666044325327929434) (lf 120960776315090) (lf 120960776315090)) (node (lf 8389566517) (lf 693632412504244238) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 9298077826646756917264) (lf 129750157590596) (lf 3825410071)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 14698569883) (lf 1071945231933227028) (lf 14698569883) (lf 14698569883)) (node (lf 3219847) (lf 747678909923115028) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 7896017195049270280216) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 9371846805035894243374) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 909817295487451172) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 7748524306153106620438) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751668229) (lf 3482023) (lf 765702104525652004) (lf 2751668229)) (node (lf 11068532865974057410596) (lf 8043681221830785957916) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 131406606491791) (lf 8855365006862502707272) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298240007368015970476) (lf 108862456627270) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1187857) (lf 5829873768000938803216) (lf 909820588183814186) (lf 1187857)) (node (lf 12416639127) (lf 9371873817837565493278) (lf 12416639127) (lf 12416639127)) (node (lf 103367511432038939215151174) (lf 725162012908371982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393833) (lf 7453250295785603809294) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064576834289691) (lf 6346391613663047041048) (lf 1062958371496099910) (lf 1270064576834289691)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 909815645481811990) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 8707754996888236507156) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 7822320290746845429784) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745221) (lf 8855401021365870575662) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1157518573862993958) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1071939182471790614) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476885643) (lf 3473789) (lf 909817292601770020) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 7379454321087469649950) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 9371900864724097204300) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 1157552661676752978) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525703317) (lf 7895918111459421437968) (lf 8560235099588448108586) (lf 117108525703317)) (node (lf 12416639129) (lf 7822203205952626606120) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 945844441963970574) (lf 5973401685) (lf 5973401685)) (node (lf 139654890078426) (lf 8707773007988211138574) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 33537051025429) (lf 6420223625954293252120) (lf 8707908153360427843666) (lf 33537051025429)) (node (lf 17114325167) (lf 9150503889449974857772) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 1157516374034399258) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 693636813906198550) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 7896161310237346398232) (lf 127005338443943) (lf 127005338443943)) (node (lf 181425459019851) (lf 7822338320538517733428) (lf 181425459019851) (lf 181425459019851)) (node (lf 128108474212521) (lf 141298385190950) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211591) (lf 765696603612069914) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13758734469) (lf 878294296783290396) (lf 8560054953404329705510) (lf 13758734469)) (node (lf 3288702993) (lf 9150368773764572102686) (lf 3288702993) (lf 3288702993)) (node (lf 119860996235458) (lf 9298239990318203011150) (lf 119860996235458) (lf 119860996235458)) (node (lf 62129856946281) (lf 127554154315880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252047979033067543) (lf 8855220860888101011472) (lf 1062958370958917700) (lf 1252047979033067543)) (node (lf 12819325099) (lf 7822239234749645635624) (lf 12819325099) (lf 12819325099)) (node (lf 16711884953) (lf 1157515274120101908) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 7748308132271480815636) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915343) (lf 6641611576436974796824) (lf 1071986461606002796) (lf 52228882915343)) (node (lf 2105505) (lf 9372080991117006307372) (lf 2105505) (lf 2105505)) (node (lf 1056861) (lf 1157555956453589018) (lf 1056861) (lf 1056861)) (node (lf 3408159) (lf 747680009300525078) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128485) (lf 7895918118056491204636) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504260) (lf 9150512902146787754038) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 1157555957527330858) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 909811795043631130) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 945840592062660634) (lf 1106053)) (node (lf 128104447402149) (lf 6346436651858344083484) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513101) (lf 9298122883533751631926) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 93469293854762) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453732490) (lf 900827138461597726) (lf 891803990382641190) (lf 918828892453732490)) (node (lf 12550856885) (lf 7896026205547059920926) (lf 12550856885) (lf 12550856885)) (node (lf 64327135158293) (lf 9150548947436481200212) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107217) (lf 141303082827884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782161559) (lf 7600896307069098344464) (lf 1071967769371164740) (lf 118209782161559)) (node (lf 12550758555) (lf 9371765736944066543656) (lf 12550758555) (lf 12550758555)) (node (lf 12765570287955625001034) (lf 88520618704916) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1056895) (lf 693635714394570772) (lf 1056895) (lf 1056895))) (node (node (lf 86441664234464075638292494) (lf 7600842268271616311320) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 84671053348890) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 8781415873493153955862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3342701) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 102816082649227) (lf 7379517370382741323804) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967751) (lf 9298140900131284402234) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 17247944772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113811198697611) (lf 5756068777307456864272) (lf 945847189132427302) (lf 113811198697611)) (node (lf 103915996881045) (lf 8043681222930297585694) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960776315028) (lf 9372063014101892137072) (lf 120960776315028) (lf 120960776315028)) (node (lf 68727329169461) (lf 8707601871202370748430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972865490711134356) (lf 9372026932528314974224) (lf 8560199086184591867974) (lf 972865490711134356)) (node (lf 12685107373) (lf 9371864816135868874792) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 141297177247764) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 765693308298412052) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 7822239225953552613400) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 9371864819434403758126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 1044925284308811812) (lf 1925351) (lf 1925351)) (node (lf 3440941) (lf 8781559988681230073878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899282969) (lf 3408249) (lf 1071946878650187812) (lf 4899282969)) (node (lf 12684992677) (lf 8855419025868775440412) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 9150548940839411433544) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574767) (lf 1157540566511796298) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026940559) (lf 7379400270195359711248) (lf 93466407764010) (lf 14026940559)) (node (lf 1515577) (lf 9150666011339979096094) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1157515273717448718) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 765690009763528718) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120407060603019) (lf 7379409281792660979736) (lf 8707809069770579001418) (lf 120407060603019)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1157552657650221078) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 945837293393559572) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682362613892) (lf 7600977376260437671960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118761216090310) (lf 9150666020136072118318) (lf 118761216090310) (lf 118761216090310)) (node (lf 66528037642313) (lf 909818394999078950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440961) (lf 738675005847797786) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11611119755) (lf 3441023) (lf 1044925281288912932) (lf 11611119755)) (node (lf 131404458746027) (lf 8043537107742221467678) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432081) (lf 9298140910026889052236) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452495) (lf 1157555960211685458) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810733705035423876) (lf 7527028265980833103888) (lf 8781695107665167712298) (lf 810733705035423876)) (node (lf 12416524441) (lf 9371729708147047514152) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 1157554856136638478) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 945833994992893966) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958036) (lf 7527028270378879615000) (lf 1062964968565866578) (lf 10478164998020239958036)) (node (lf 516145) (lf 9371873825534146887724) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 891801247240732698) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 8560027923010472411158) (lf 3490073) (lf 3490073))) (node (node (lf 127005875364007) (lf 9372026936926361485336) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 9372080995515052818484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 141298653233194) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162443) (lf 8781415875692177211418) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 8781713113267584204826) (lf 1597575)) (node (lf 1044936279962468516) (lf 6862945485923151052828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806795) (lf 9372062982216054931510) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792233005) (lf 111061479538756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 963877534318641198) (lf 1071947978161815590) (lf 25840603766799)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 974965) (lf 17247944820) (lf 974965) (lf 974965))) (node (node (lf 819742003801809030) (lf 7822320286348798918672) (lf 1062964968028782660) (lf 819742003801809030)) (node (lf 1548349) (lf 8043618178033072422952) (lf 1548349) (lf 1548349)) (node (lf 14832853203) (lf 909815645347594260) (lf 14832853203) (lf 14832853203)) (node (lf 2105599) (lf 738671710534139924) (lf 2105599) (lf 2105599))) (node (node (lf 87421577519247) (lf 9150368770466037219352) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463857246212) (lf 7600959373956556062766) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810641) (lf 765702107411333156) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 909809593067536406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 765702101170208804) (lf 11208417415)) (node (lf 1053944578930204810) (lf 7600896313666168111132) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131405532717255) (lf 7600977402648716738632) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590605) (lf 1157540566243360838) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113811198828687) (lf 6715299469142098378768) (lf 8781713119864653971494) (lf 113811198828687)) (node (lf 65424767508503) (lf 9298077834343338311710) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 88520619204628) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511255) (lf 7453232281387094294542) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 6198808653873847435288) (lf 8560235114981610897478) (lf 32437673631771)) (node (lf 12685058205) (lf 8855392010868080934952) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1157516373765963798) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 945837291111743508) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 9297978751853001097240) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 8855364992568851546158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 1071946882073083940) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 945838392905187350) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171595) (lf 3539321) (lf 7748524313849688014884) (lf 1171595)) (node (lf 1062952877763674276) (lf 9372026939125384740892) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448841) (lf 9372081006510169096264) (lf 5436448841) (lf 5436448841)) (node (lf 1648386740367253550) (lf 1071967772794011722) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 29139004497941) (lf 8043483056850111528976) (lf 891806192492920874) (lf 29139004497941)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176198) (lf 1157518572252381198) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153058409375531192) (lf 1071934784022282254) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073868939) (lf 7895918115857467949080) (lf 1044946172009840714) (lf 120409073868939)) (node (lf 12819325103) (lf 7527172396562072010796) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 88520753315862) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 1062930883705405460) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 7822347312344609701912) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127557846040777) (lf 9372062977818008420398) (lf 127557846040777) (lf 127557846040777)) (node (lf 1621361844068098088) (lf 1157552658723962918) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3547567) (lf 738675009203240986) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611021445) (lf 878288798956634136) (lf 1071946879053185060) (lf 11611021445)) (node (lf 855780147877691534) (lf 7895981169550786134046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 9298276018015710412876) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 141301337997394) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 1062942978333311018) (lf 1237015)) (node (lf 34638576050203) (lf 7822230227550390878248) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 141296774578190) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025498287898684) (lf 8781713106670514438158) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14832345243) (lf 8043537104443686584344) (lf 115456640712786) (lf 14832345243)) (node (lf 1564857) (lf 9371909854331165917228) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 945840589646340122) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 738672810179985430) (lf 3293467) (lf 3293467))) (node (node (lf 1035927981128999046) (lf 6198817663272125448220) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388921925) (lf 8855337975369133785142) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 1157536166317735978) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293515) (lf 84670180524058) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 172037) (lf 3514795) (lf 1071941381629263898) (lf 172037)) (node (lf 1400875) (lf 8043537106642709839900) (lf 1400875) (lf 1400875)) (node (lf 52232104534031) (lf 8043681238323460374586) (lf 52232104534031) (lf 52232104534031)) (node (lf 13429788193594314162220) (lf 127554154201156) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1215997190170869775) (lf 918844288233209928) (lf 8781541983078813581350) (lf 1215997190170869775)) (node (lf 11363716799950966136868) (lf 8855274911780210950174) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400518164) (lf 9298276023513268551766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131093) (lf 666610818095415310) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870386419851398) (lf 9298059812248247402512) (lf 1062977062656868420) (lf 963870386419851398)) (node (lf 8389107771) (lf 7896107275837910876200) (lf 8389107771) (lf 8389107771)) (node (lf 14967070923) (lf 1044923634168954900) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 7748380189865518874644) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104910) (lf 7379508360984463310872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167279687) (lf 8855337970971087274030) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 141298250580004) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 1071939182068793366) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860869) (lf 3408241) (lf 8560054952304818077732) (lf 1677860869)) (node (lf 59926403964965) (lf 9297996768450533867548) (lf 59926403964965) (lf 59926403964965)) (node (lf 131406606491847) (lf 9150503904843137646664) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007368016167116) (lf 1157554859894734918) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7600842271574581174410) (lf 7600743184681767469072) (lf 1071947978699030566) (lf 7600842271574581174410)) (node (lf 11437260579666835849238) (lf 8855364983772758523934) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426781003799) (lf 17247928353) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523800631) (lf 747675611388231694) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270046982769180699) (lf 7600761203478323494936) (lf 1044943972986585158) (lf 1270046982769180699)) (node (lf 1564735) (lf 9150666016837537234984) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 141297311055894) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 81371645640724) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447600132) (lf 7896044216647034552344) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 7896161322331974303790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 90170758971428) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1044917584841736214) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403045515) (lf 3391869) (lf 8560199067492894195748) (lf 10403045515)) (node (lf 34637770743823) (lf 6641584558137745408030) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436416017) (lf 8855392030659290234956) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090799) (lf 111061479899210) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182836931263069331460) (lf 6862900443329807499280) (lf 8781559999676346351658) (lf 10182836931263069331460)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962077846) (lf 1157533965415399438) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980336827) (lf 891790799330131982) (lf 16980336827) (lf 16980336827))) (node (node (lf 981886983818403978) (lf 9297870665461944008728) (lf 1071967769774112842) (lf 981886983818403978)) (node (lf 12819292319) (lf 7600977387255553949740) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 738678859909857306) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 693636810550755350) (lf 3326229) (lf 3326229))) (node (node (lf 161631833538599) (lf 9150512885654113337368) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486237360290627659) (lf 7822320306140008218676) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 1157555957258895398) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 8707610884998695272474) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13758734481) (lf 900827138058944536) (lf 7305676356389798494246) (lf 13758734481)) (node (lf 1071961176664227982) (lf 7600842271570151194654) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1522266157846528083) (lf 9150548944137946316878) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372026984762097385646) (lf 1157555961688080488) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447049751) (lf 7600842263873569800208) (lf 93466408157226) (lf 47832447049751)) (node (lf 12685107355) (lf 9371756729744811786280) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 725164212334313492) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1071934784559497230) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 9371702677753190219800) (lf 1071984262582747240) (lf 1302559)) (node (lf 2105533) (lf 9298239971626505338924) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1062938033081122842) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 7748380190965030502422) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241189) (lf 7379409283991684235292) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625469003) (lf 9371864823832450269238) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 1157552658992398378) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 891797396399898650) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 4630683653) (lf 3342697) (lf 7305658340891777351716) (lf 4630683653)) (node (lf 163830319906859) (lf 6862972507520915324956) (lf 163830319906859) (lf 163830319906859)) (node (lf 100949364644900102929432590) (lf 8043708259921224646714) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 141303216980036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365063) (lf 1144026468625399884) (lf 8781559997477323096102) (lf 87420906365063)) (node (lf 12416622741) (lf 7527172388865490616350) (lf 12416622741) (lf 12416622741)) (node (lf 990910679573217428) (lf 9298239996915272777818) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7852433461) (lf 693632415725469710) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 9371864802941729341456) (lf 129750291808324) (lf 5972893719)) (node (lf 4094009373) (lf 9298059825442386935848) (lf 4094009373) (lf 4094009373)) (node (lf 14698504347) (lf 1157555956050935828) (lf 14698504347) (lf 14698504347)) (node (lf 3227907) (lf 765693305077186580) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 6863008534118911098904) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 7600977388355065577518) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 909817293339967524) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 8781541974282720559126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151877) (lf 3506545) (lf 891802890871013412) (lf 4899151877)) (node (lf 11611234469) (lf 9150485866255372320796) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297862) (lf 9150512912042392404040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 141300532674630) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473615) (lf 6198808649475800924176) (lf 945849385739649066) (lf 3288473615)) (node (lf 12819292327) (lf 8855419026968287068190) (lf 12819292327) (lf 12819292327)) (node (lf 103366625961301253300994070) (lf 1157507577135939598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393817) (lf 7748398200965493506062) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421711769739) (lf 6420178589958019465240) (lf 1062958371630317638) (lf 87421711769739)) (node (lf 8523341883) (lf 7527055302971760164908) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1157536164975558678) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 891794097999233044) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 8043681219631762702360) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028805) (lf 9150548926545760272430) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 91270270189606) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 1071939182606008342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624369291) (lf 3506557) (lf 8781596025174830497828) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 7527028273677414498334) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 8855401037858544992332) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 1062964968028782625) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516071190661) (lf 8043492064049366286352) (lf 8707809052178392956970) (lf 99516071190661)) (node (lf 16711622839) (lf 7895990182247599030312) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1157540562485264398) (lf 8120901719) (lf 8120901719)) (node (lf 139654890078394) (lf 909805197839646734) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 51129237069845) (lf 6641584554839210524696) (lf 8781695129655400267858) (lf 51129237069845)) (node (lf 17114325151) (lf 9298077842039919706156) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 765700457674129434) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 6272631657866327261206) (lf 3326231) (lf 3326231))) (node (node (lf 100616656707719) (lf 8043744270026546003992) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416455883) (lf 8855355988668131672116) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 91270270599206) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227975) (lf 7305676349792728727578) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13758734493) (lf 878304192388087836) (lf 8707628905994274553894) (lf 13758734493)) (node (lf 7583703085) (lf 9297942726354516951070) (lf 7583703085) (lf 7583703085)) (node (lf 119861130453186) (lf 9372026966613175435342) (lf 119861130453186) (lf 119861130453186)) (node (lf 111225898279995991998988336) (lf 141302814392424) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1252047979033116695) (lf 7896026197850478526480) (lf 1071965570347876420) (lf 1252047979033116695)) (node (lf 12819325083) (lf 7896026211044618059816) (lf 12819325083) (lf 12819325083)) (node (lf 9150562459341049888920) (lf 747686058761961492) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114718431) (lf 675621315750838292) (lf 17114718431) (lf 17114718431))) (node (node (lf 52231030431771) (lf 6715398552731947221016) (lf 129750291873900) (lf 52231030431771)) (node (lf 1153025970829459616) (lf 7379508373079091216430) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1056857) (lf 88521021751322) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 747680009434742806) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 8855148809891132719132) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323595) (lf 9371873831031705026614) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 93466273333281) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 8560235090792355086362) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 8707908122574102265882) (lf 1138821)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906611405) (lf 9371909859828724056118) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930637) (lf 141298653642794) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453683332) (lf 981891931754414110) (lf 909818389160558630) (lf 918828892453683332)) (node (lf 1491124) (lf 8043600158137004769310) (lf 1491124) (lf 1491124)) (node (lf 64327403610181) (lf 9150666041026793046100) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837136) (lf 141303217029230) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 100615985488007) (lf 7822257235954015617040) (lf 111058459639876) (lf 100615985488007)) (node (lf 1532075) (lf 7379535391378320605224) (lf 1532075) (lf 1532075)) (node (lf 12765570287955625000986) (lf 141297176838164) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1056893) (lf 6125057704176870785044) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550798358) (lf 7822203197156533583896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11953868503918762827780) (lf 9371765740242601426990) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2105567) (lf 141297579900954) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 765694407810039830) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 8781397866791225835556) (lf 10134610055)) (node (lf 837765199746654346) (lf 9371765730346996776988) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 909835987185123398) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911367) (lf 5829855753602429288464) (lf 8707908129171172032550) (lf 96217938911367)) (node (lf 846777897163456660) (lf 9150485867354883948574) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 9372081028500401651824) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 738668411999256590) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320454294) (lf 9298275985030361579536) (lf 8781560015069509140550) (lf 972878685320454294)) (node (lf 12685107357) (lf 7896134297435675148328) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 725164212468531222) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 765693308432629780) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 7896026202248525037592) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 7822347324439237607470) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 1157552658589745188) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 909809595886157846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188972293469110276) (lf 3424633) (lf 90167738662948) (lf 1188972293469110276)) (node (lf 130304812884133) (lf 9150566931048665137180) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 9371909869724328706120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856700463) (lf 1044946175029739594) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114359947894926) (lf 7526974222785304559632) (lf 7748524317148222898218) (lf 114359947894926)) (node (lf 3825655861) (lf 9298239963929923944478) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 747686058359308302) (lf 122609976631495) (lf 122609976631495)) (node (lf 140754200363224) (lf 765690009897746446) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 120409073885339) (lf 7526983234382605828120) (lf 8781596046065551425610) (lf 120409073885339)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1157554856673509398) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 945837293527777300) (lf 3375377) (lf 3375377))) (node (node (lf 1026919682631049348) (lf 8855355973274968883224) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127557309112518) (lf 9298239972726016966702) (lf 127557309112518) (lf 127557309112518)) (node (lf 66528037642281) (lf 1157536166049300518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 7305649328194964455450) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13758603403) (lf 3506559) (lf 1044925281423130660) (lf 13758603403)) (node (lf 131404458746023) (lf 9150341752166807830558) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948553) (lf 9150666036628746534988) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 115459526393938) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848893111279748) (lf 7822176171160722800656) (lf 1044928579823796266) (lf 954848893111279748)) (node (lf 16711622825) (lf 6715425583125804515368) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 1071945231530573838) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 8781695092272004923406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361557) (lf 7600815246673852039192) (lf 1062964968700084306) (lf 10537361557)) (node (lf 1056829) (lf 7896161321232462676012) (lf 1056829) (lf 1056829)) (node (lf 14967038159) (lf 1157533966220705818) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 8707601875600417259542) (lf 3195163) (lf 3195163))) (node (node (lf 819750800968704134) (lf 9298275989428408090648) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634058123378647646346) (lf 7822320307239519846454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150666052579048063144) (lf 891806195512819754) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195211) (lf 765696606833295386) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1062934182240288794) (lf 1597579)) (node (lf 127554691580068) (lf 7379454319987958022172) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028197556295) (lf 9372080996614564446262) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868428) (lf 141300800766020) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789811215) (lf 1144021519950659638) (lf 91267250290726) (lf 43432789811215)) (node (lf 64325524299813) (lf 7600896314765679738910) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 9150666042126304673878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958547) (lf 666610814739972110) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 7896107262643771342864) (lf 1071972167417741380) (lf 963857191877664902)) (node (lf 4094124085) (lf 7527172394363048755240) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1157536164841340948) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105597) (lf 738671710668357652) (lf 2105597) (lf 2105597))) (node (node (lf 7010483411371519295630) (lf 9297942723055982067736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 7822320302841473335342) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1157518573728776228) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 945838390623371286) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 7305676355290286866468) (lf 13355901063)) (node (lf 1053944579064422538) (lf 8043618171436002656284) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 113813078204559) (lf 7822338331533634011208) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590573) (lf 1044943976006484038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6420178585566483398790) (lf 6862873421732043227152) (lf 1062940779310055462) (lf 6420178585566483398790)) (node (lf 34638307581975) (lf 9371864810638310735902) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 88521021857818) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511223) (lf 8560036925811680657422) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 6420169582758764707864) (lf 945864781184254022) (lf 50029859676187)) (node (lf 16980091061) (lf 8855401018067335692328) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 765700457405693974) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1044916484390289428) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447624741) (lf 9371765728147973521432) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486466154191170060422) (lf 9150512897748741242926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1157555957124677668) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 945838393039405078) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1269899) (lf 3187075) (lf 8781541981979301953572) (lf 1269899)) (node (lf 1433647) (lf 9372080982320913285148) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 8855365009061525962828) (lf 7583965261) (lf 7583965261)) (node (lf 1648379043718479918) (lf 1157555959674814538) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 46731190542357) (lf 9297861653864642740240) (lf 891806192627138602) (lf 46731190542357)) (node (lf 8120639541) (lf 9150359772062875484200) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 88520216051726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114833131) (lf 78073110757390) (lf 17114833131) (lf 17114833131))) (node (node (lf 837756402579759242) (lf 8043492068447412797464) (lf 1044946172144058442) (lf 837756402579759242)) (node (lf 12819325087) (lf 7822320301741961707564) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 141297311449110) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 1062930883839623188) (lf 3490065) (lf 3490065))) (node (node (lf 1324087980348211239) (lf 7896134288639582126104) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 1062940782329954342) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 6272640667264605274138) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13758505093) (lf 878294296514854936) (lf 1071946879187402788) (lf 13758505093)) (node (lf 1071961176664260774) (lf 8043555122140730982430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 9372062994310682837068) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372026984762366017710) (lf 1062977066213671016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 30238650343447) (lf 7895981161854204739600) (lf 1062942978467528746) (lf 30238650343447)) (node (lf 1414164371881812010) (lf 7896017203845363302440) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14564384921) (lf 88520216461326) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 1062927585170522126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684861589) (lf 8855193843688383250456) (lf 1062977063193772136) (lf 12684861589)) (node (lf 1564833) (lf 8855419034664868462636) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 945844442769276954) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 6272640665065582018582) (lf 3375389) (lf 3375389))) (node (node (lf 1035927981531652230) (lf 6346391615862070296604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162635) (lf 9150485880549023481910) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052578913616040) (lf 945849391041364010) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342667) (lf 84670314741786) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 303109) (lf 3539297) (lf 84670315135002) (lf 303109)) (node (lf 32438747504683) (lf 9150341751067296202780) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556239) (lf 9150485882748046737466) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441399271468) (lf 141302814277700) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1216014782356914191) (lf 927851487487967304) (lf 891803993469665318) (lf 1216014782356914191)) (node (lf 11363716799950966136852) (lf 9150422816960100646942) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530389) (lf 9372062999808240975958) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131061) (lf 675618017215954958) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 8043699229632225706000) (lf 127551134302276) (lf 1253401)) (node (lf 4094074925) (lf 8043681228427855724584) (lf 4094074925) (lf 4094074925)) (node (lf 14698569931) (lf 1157552657516003348) (lf 14698569931) (lf 14698569931)) (node (lf 3187075) (lf 8781397857995132813332) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 7600869289869380583448) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 9150485876150976970798) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 891802896977936420) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 82471157268502) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751602693) (lf 3441009) (lf 8781415881189735350308) (lf 2751602693)) (node (lf 11068316686594672508964) (lf 9371783744745506291740) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 122609439662223) (lf 9298077857433082495048) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007368016167084) (lf 1071965573770756166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7600842271574581174406) (lf 7822104113566684741648) (lf 91267384901670) (lf 7600842271574581174406)) (node (lf 93696104730989123407757334) (lf 9150512888952648220702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907479) (lf 725160913396727822) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 765690006542303246) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574955225115) (lf 8043483061248158040088) (lf 1044943973120802886) (lf 1270064574955225115)) (node (lf 4228341815) (lf 9372026945722454507560) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 891801246972297238) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 81371779858452) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 8043618169236979400728) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 8855392014166615818286) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 141298250989604) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 1062931983217033238) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11476787339) (lf 3416479) (lf 8781559996377811468324) (lf 11476787339)) (node (lf 61026049810447) (lf 6715371534432717832222) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965201) (lf 9150539935839179931724) (lf 7583965201) (lf 7583965201)) (node (lf 132507192058031) (lf 141300801126474) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645284720644) (lf 7379409277394614468624) (lf 909820591002435626) (lf 10182981059645284720644)) (node (lf 12416639157) (lf 7527055300772736909352) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 909815644944941070) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114554555) (lf 891790799464349710) (lf 17114554555) (lf 17114554555))) (node (node (lf 981886983952621706) (lf 9371657641756916432920) (lf 1071967769908330570) (lf 981886983952621706)) (node (lf 17114325175) (lf 8043699245025388494892) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1157515274522755098) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 8707556839604143472662) (lf 3211543) (lf 3211543))) (node (node (lf 100617059377319) (lf 9298086838244058185752) (lf 100617059377319) (lf 100617059377319)) (node (lf 181424653697099) (lf 7896107282434980642868) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506789388489) (lf 91270270582822) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 747682208323780634) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11611119749) (lf 927848735823216664) (lf 7453250308979743342630) (lf 11611119749)) (node (lf 3288719401) (lf 8043564129339985739806) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 9371909873022863589454) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372022478413690945710) (lf 127554154299496) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1252030385236410391) (lf 7895990169053459496976) (lf 945864778902454340) (lf 1252030385236410391)) (node (lf 1548475) (lf 7379517376979811090472) (lf 1548475) (lf 1548475)) (node (lf 16711885001) (lf 1157509776561881108) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 78073245368334) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 17044242358287) (lf 7527046284777389129752) (lf 127551268618344) (lf 17044242358287)) (node (lf 1515681) (lf 9372026947921477763116) (lf 1515681) (lf 1515681)) (node (lf 1056863) (lf 1157554856941944858) (lf 1056863) (lf 1056863)) (node (lf 3490077) (lf 8560036930209727168534) (lf 3490077) (lf 3490077))) (node (node (lf 7046766631) (lf 7526983236581629083676) (lf 7046766631) (lf 7046766631)) (node (lf 12249052440094493458500) (lf 7896134305132256542774) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726059) (lf 1157554858015686698) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 891797396534116378) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 4630814725) (lf 3178861) (lf 7453232293481722200100) (lf 4630814725)) (node (lf 163831125213227) (lf 7379481341585722294300) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912858300615) (lf 7896161328929044070458) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307900154029) (lf 10805477444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 963886881576763476) (lf 909818391979180070) (lf 96216999387271)) (node (lf 12685058213) (lf 7600959365160463040542) (lf 12685058213) (lf 12685058213)) (node (lf 990910679573217428) (lf 9372026973210245202010) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727597867093) (lf 693632415859687438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210772) (lf 7896134284241535614992) (lf 130849669234756) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 88520619098132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 7305676346494193844244) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 7379517368183718068248) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 1157536165915082788) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 891795197376643094) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2751668241) (lf 3539313) (lf 909817289648930852) (lf 2751668241)) (node (lf 130303739125925) (lf 9371846795140289593372) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 9371873840927309676616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 108862456643654) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5435957263) (lf 6346382602065745772560) (lf 1062942977796112426) (lf 5435957263)) (node (lf 12819292311) (lf 9150566932148176764958) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215052822) (lf 725164211931660302) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 8560054940210190172174) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 102815008792731) (lf 6641539518842936737816) (lf 1071965570750857286) (lf 102815008792731)) (node (lf 4228309039) (lf 7600842279266732589100) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 945844442500841494) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 909808496508747796) (lf 3326217) (lf 3326217))) (node (node (lf 810742502202318980) (lf 9150485864056349065240) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107132035271) (lf 9371909855430677545006) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 141298384797734) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 82471291879446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624500363) (lf 3539325) (lf 945846089486581796) (lf 13624500363)) (node (lf 105015105904807) (lf 7600815249972386922526) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448465) (lf 9150548943038434689100) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485263) (lf 1062964969438281810) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136316053) (lf 9297870661063897497616) (lf 8781596028473365381162) (lf 117110136316053)) (node (lf 12416622761) (lf 8855220874082240544808) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 1044923633766301710) (lf 5973385289) (lf 5973385289)) (node (lf 139654889947322) (lf 909805197973864462) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 10478020867438799962132) (lf 6715371531134182948888) (lf 1044950570056351826) (lf 10478020867438799962132)) (node (lf 9371806279240076607646) (lf 9371864818334892130348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070935) (lf 1157518573057687578) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 738672806824542230) (lf 3375385) (lf 3375385))) (node (node (lf 127005875314855) (lf 9150548914451132366872) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 9371864822732938641460) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803241) (lf 91268123115558) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260743) (lf 7748398207562563272730) (lf 3260743) (lf 3260743)))) (node (node (node (lf 774704907479498884) (lf 981891931620196380) (lf 8781415882289246978086) (lf 774704907479498884)) (node (lf 3288670225) (lf 6862999530218191224862) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 9298276019115222040654) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 1071986464491683948) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87421443301511) (lf 9150404794865009737744) (lf 108859436351556) (lf 87421443301511)) (node (lf 1564859) (lf 8043600163634562908200) (lf 1564859) (lf 1564859)) (node (lf 1794139) (lf 1157516373631746068) (lf 1794139) (lf 1794139)) (node (lf 17114718399) (lf 675621315885056020) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696838159) (lf 6862972505321892069400) (lf 130849803501678) (lf 34636696838159)) (node (lf 1630403) (lf 7600878309163263246382) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 141297579884570) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 765694404588814358) (lf 3195173) (lf 3195173))) (node (node (lf 7046766629) (lf 9150296715071022415900) (lf 7046766629) (lf 7046766629)) (node (lf 14027432139) (lf 9371900852629469298742) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 93469293838378) (lf 1925323) (lf 1925323)) (node (lf 3424597) (lf 8707809043382299934746) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1597573) (lf 3318163) (lf 1044919783730774042) (lf 1597573)) (node (lf 128105521160357) (lf 6641584557038233780252) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815690) (lf 9150666024534118629430) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727060930605) (lf 108862456250436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453732484) (lf 963877534184423468) (lf 945847186716393510) (lf 918828892453732484)) (node (lf 1523892) (lf 9150404802561591132190) (lf 1523892) (lf 1523892)) (node (lf 48933972254741) (lf 9298239993616737894484) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804368) (lf 130852689199214) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118209782210711) (lf 8043618164838932889616) (lf 111058593857604) (lf 118209782210711)) (node (lf 1532059) (lf 7822257249148155150376) (lf 1532059) (lf 1532059)) (node (lf 12765570287955624935450) (lf 891801246838079508) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1056889) (lf 6272631656766815633428) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798350) (lf 7895990173451506008088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459208065542299652) (lf 8043618181331607306286) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1826977) (lf 747687708901818404) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 765694407944257558) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 747687705881919524) (lf 11208351879)) (node (lf 1053944579064430763) (lf 7379535384781250838556) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131405666967695) (lf 9372026955618059157562) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 1157536168196784198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124955783) (lf 6346364587667236257808) (lf 1044926380800540710) (lf 113810124955783)) (node (lf 1499191) (lf 9298059819944828796958) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 9372081032898448162936) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 738668412133474318) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320454292) (lf 9372080975723843518480) (lf 909835984165224518) (lf 972878685320454292)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 738678859641421846) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 891794094777991188) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 8043600154838469885976) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 7896134300734210031662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925315) (lf 1062939682818326564) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 909809596020375574) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989885655154692) (lf 3449251) (lf 90167872880676) (lf 1188989885655154692)) (node (lf 15906218149) (lf 9298140883638609985564) (lf 15906218149) (lf 15906218149)) (node (lf 5436465225) (lf 9372026963314640552008) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 1157552661139882058) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 7600761199080276983824) (lf 8560181056392919564330) (lf 1220629)) (node (lf 3825655833) (lf 9372026940224896368670) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 1157516373229092878) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754200232120) (lf 909805195021025294) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 102815008776331) (lf 7600770210677578252312) (lf 945866980207509578) (lf 102815008776331)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1071945232067444758) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 8781695095570539806740) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 9298077831044803428376) (lf 1368103) (lf 1368103)) (node (lf 127557845983430) (lf 9372026949020989390894) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129453998121) (lf 945847192018108454) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506497) (lf 8781388854094412939290) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13758734475) (lf 3539327) (lf 1062939679798427684) (lf 13758734475)) (node (lf 131403384938639) (lf 6862963501421172195358) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 9298239989218691383372) (lf 14027399313) (lf 14027399313)) (node (lf 131407143362735) (lf 141301337981010) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 954862087250813060) (lf 7895963147455695224848) (lf 1044928579958013994) (lf 954862087250813060)) (node (lf 16711622809) (lf 7379508369780556333096) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157555955648282638) (lf 14564384981) (lf 14564384981)) (node (lf 68727329235005) (lf 1044913186661007374) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186389) (lf 7822176175558769311768) (lf 1071972167820623954) (lf 103914386186389)) (node (lf 96718788214909369626001440) (lf 8855392013067104190508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 909815645750247450) (lf 17114587351) (lf 17114587351)) (node (lf 3244315) (lf 8781388851895389683734) (lf 3244315) (lf 3244315))) (node (node (lf 1035927981531660455) (lf 9372062965723380514840) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8634058124478159274122) (lf 7896107283534492270646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855486620552901755048) (lf 1157533967294447658) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3244363) (lf 765696606967513114) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 106661890015364) (lf 3473761) (lf 1062934182374506522) (lf 106661890015364)) (node (lf 127555698237606) (lf 7600815248872875294748) (lf 127555698237606) (lf 127555698237606)) (node (lf 43435743043599) (lf 7822320309438543102010) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868396) (lf 115459526115396) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 963877535123947578) (lf 91267384508454) (lf 43433863553039)) (node (lf 64324987297813) (lf 7896044219945569435678) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 9298239994716249522262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 7305577264003856629774) (lf 974931) (lf 974931))) (node (node (lf 963870386419859607) (lf 8043681215233716191248) (lf 115456506216516) (lf 963870386419859607)) (node (lf 4094124077) (lf 7600959370658021179432) (lf 4094124077) (lf 4094124077)) (node (lf 14832853195) (lf 945844442366623764) (lf 14832853195) (lf 14832853195)) (node (lf 2105593) (lf 6272640663966070390804) (lf 2105593) (lf 2105593))) (node (node (lf 8191075032088930599054) (lf 9371729699350954491928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762757857351) (lf 7896107279136445759534) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 90170758561828) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 1044917583901917206) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 7453250307880231714852) (lf 13356032135)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 7896125307828606435400) (lf 122609439694991) (lf 122609439694991)) (node (lf 130307497500845) (lf 1157552660871446598) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600770206283894702214) (lf 7379382255796850196496) (lf 1062940779444273190) (lf 7600770206283894702214)) (node (lf 65425170161687) (lf 7896134291938117009438) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426781003847) (lf 141302814277665) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 8707610878401625505806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 945864781318471750) (lf 50031738724379)) (node (lf 12684992669) (lf 9150548923247225389096) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1157518572789252118) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1062930883168206868) (lf 3482023) (lf 3482023))) (node (node (lf 1315075283132653572) (lf 7379535382582227583000) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8486466157489704943750) (lf 9298086850338686091310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 90170758955044) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 8781695096670051434518) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1400971) (lf 3219847) (lf 891802893958037540) (lf 1400971)) (node (lf 25841409253391) (lf 6346436652957855711262) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 9298086866831360507980) (lf 5436448785) (lf 5436448785)) (node (lf 13503584177088541343790) (lf 111061479882826) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46732801155093) (lf 6198817656675055681552) (lf 7748542331546732412970) (lf 46732801155093)) (node (lf 3825541145) (lf 9297933724652820332584) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176150) (lf 141296774184974) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17114833115) (lf 78073244975118) (lf 17114833115) (lf 17114833115))) (node (node (lf 981871590655615114) (lf 8855148807692109463576) (lf 1062960570519355466) (lf 981871590655615114)) (node (lf 17114325179) (lf 7896107278036934131756) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 88520753332246) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 81371780251668) (lf 3522833) (lf 3522833))) (node (node (lf 161631296618535) (lf 8043708241229526974488) (lf 161631296618535) (lf 161631296618535)) (node (lf 50033081294923) (lf 9371765743541136310324) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 1157554857747251238) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 747682205102555162) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11611119761) (lf 878297595049787416) (lf 90167873273892) (lf 11611119761)) (node (lf 1071952929991475342) (lf 6862972508620426952734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 1157554862176436328) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47830836387863) (lf 8043555114444149587984) (lf 1071950177588068394) (lf 47830836387863)) (node (lf 1414164371881811994) (lf 8043591156435308150824) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564368585) (lf 141296774594574) (lf 14564368585) (lf 14564368585)) (node (lf 16980484285) (lf 1062927585304739854) (lf 16980484285) (lf 16980484285))) (node (node (lf 14832345237) (lf 9150341748868272947224) (lf 1062977063327989864) (lf 14832345237)) (node (lf 2105535) (lf 9298140892434703007788) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 945840592800858138) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 747680006079299606) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 9371846809433940754486) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 1157540564364312618) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 7748524308352129875994) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 565253) (lf 3211625) (lf 6272640672762163413028) (lf 565253)) (node (lf 1342104577880981547) (lf 9371702679952213475356) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197523471) (lf 8043699252721969889338) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 141303082745924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1216014783430656015) (lf 1080973874818842696) (lf 891803993603883046) (lf 1216014783430656015)) (node (lf 93091568025198314593222676) (lf 9297996769550045495326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785941) (lf 9372081014206750490710) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 675618017350172686) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 8855355968876922372112) (lf 127551268520004) (lf 1677910037)) (node (lf 4094074909) (lf 8855337967672552390696) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 1157554856539291668) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 747678909788897300) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7822230218754297856024) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 9298059828740921819182) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1157533966891794468) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 82471291486230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899086341) (lf 3457393) (lf 765702104391434276) (lf 4899086341)) (node (lf 11068532865974057410602) (lf 7896107269240841109532) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 131405532684431) (lf 9371864833728054919240) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855504637150434525356) (lf 1157555959406379078) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600842271574514024582) (lf 7895891089861657165840) (lf 891806189405896746) (lf 7600842271574514024582)) (node (lf 12416639143) (lf 9298086841542593069086) (lf 12416639143) (lf 12416639143)) (node (lf 65426780905495) (lf 1157506477624295438) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 7305676343195658960910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064576834273307) (lf 6198817661073102192664) (lf 8781713137456840015942) (lf 1270064576834273307)) (node (lf 4228341807) (lf 9372062974519473537064) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1157533965952270358) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7453376399873705295892) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 7600959361861928157208) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 9371900848231422787630) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 765703206922960934) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 1062931983351250966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 909817292467552292) (lf 13624270987)) (node (lf 61026049777679) (lf 6862945487022662680606) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 9298113888429124780108) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 1044950573076250706) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339658901) (lf 7600770206279531741200) (lf 909820591136653354) (lf 99516339658901)) (node (lf 12416639145) (lf 7600842277067709333544) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1157536164438687758) (lf 1777753) (lf 1777753)) (node (lf 15772377275) (lf 8560199055398266290190) (lf 15772377275) (lf 15772377275))) (node (node (lf 1286173) (lf 6346436649659320827928) (lf 111058594201674) (lf 1286173)) (node (lf 12819226783) (lf 8855355984270085161004) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 747686059164614682) (lf 8523604047) (lf 8523604047)) (node (lf 3227927) (lf 693636813771980822) (lf 3227927) (lf 3227927))) (node (node (lf 96218610196615) (lf 9371873814539030609944) (lf 96218610196615) (lf 96218610196615)) (node (lf 181425459003467) (lf 8043681235024925491252) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789388457) (lf 91268123099174) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 747682208457998362) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13758603397) (lf 878288799225069596) (lf 7748398214159633039398) (lf 13758603397)) (node (lf 3288719377) (lf 8855220868584682405918) (lf 3288719377) (lf 3288719377)) (node (lf 117661972979906) (lf 9150666037728258162766) (lf 117661972979906) (lf 117661972979906)) (node (lf 1974385) (lf 141302814376040) (lf 1974385) (lf 1974385))) (node (node (lf 1252047977422454807) (lf 8043564121643404345360) (lf 1044943972181000260) (lf 1252047977422454807)) (node (lf 12685107355) (lf 7600878305864728363048) (lf 12685107355) (lf 12685107355)) (node (lf 14564270233) (lf 738678859507204116) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002892771967038) (lf 675621312529612820) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 34636696870927) (lf 7895981166252251250712) (lf 1071986461471785068) (lf 34636696870927)) (node (lf 2105529) (lf 9298276000423524368428) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1071945232335880218) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 8707610882799672016918) (lf 3359007) (lf 3359007))) (node (node (lf 3288670245) (lf 7600770212876601507868) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285802504266) (lf 8855364996966898057270) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1958123) (lf 1071950180607967274) (lf 1958123) (lf 1958123)) (node (lf 3277139) (lf 909811794909413402) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1220741) (lf 3244397) (lf 7748380198661611896868) (lf 1220741)) (node (lf 163831125229611) (lf 7600842270470639566876) (lf 163831125229611) (lf 163831125229611)) (node (lf 131405666967755) (lf 8855419042361449857082) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 17247928388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113809185431687) (lf 1144046259834699888) (lf 909818392113397798) (lf 113809185431687)) (node (lf 12685058197) (lf 7822320294045380313118) (lf 12685058197) (lf 12685058197)) (node (lf 118761551708308) (lf 9372081016405773746266) (lf 118761551708308) (lf 118761551708308)) (node (lf 68727597867061) (lf 738668408778031118) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462613) (lf 8043708236831480463376) (lf 130849803452484) (lf 101715094462613)) (node (lf 8389107741) (lf 8855355982071061905448) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 141297177231380) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 7748398204264028389396) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 7527091320773662916632) (lf 270353) (lf 270353)) (node (lf 118210990497927) (lf 9150503890549486485550) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 945846092506480676) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 891795197510860822) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899151889) (lf 3252619) (lf 945846087204765732) (lf 4899151889)) (node (lf 12684992683) (lf 8043699236229295472668) (lf 12684992683) (lf 12684992683)) (node (lf 8781587041621250719886) (lf 9150539933640156676168) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 141300532691014) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 6420169578360718196752) (lf 1071950177185071146) (lf 5436219409)) (node (lf 12282290327) (lf 9298140884738121613342) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748167) (lf 1157509776159227918) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 8707628892800135020558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120407194837147) (lf 6715326495137909162008) (lf 1071965570885075014) (lf 120407194837147)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1157540563022135318) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 8707809040083765051412) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631073957) (lf 9298059816646293913624) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107668906183) (lf 8855419035764380090414) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071984270166769830) (lf 891803996489564198) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3375425) (lf 6125057707475405668378) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11611021451) (lf 3359103) (lf 945846089620799524) (lf 11611021451)) (node (lf 96218744414351) (lf 7822176178857304195102) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 1157554860700041298) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 6862945479326081286160) (lf 945849388021465130) (lf 117110136348821)) (node (lf 12416622745) (lf 9150368779262130241576) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 1157552657113350158) (lf 8120901717) (lf 8120901717)) (node (lf 138554170359994) (lf 8560235084195285319694) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 10478164982626875818004) (lf 6862945483724127797272) (lf 1044950570190569554) (lf 10478164982626875818004)) (node (lf 516157) (lf 8855364991469339918380) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 88521021358106) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 7453223278585886048278) (lf 3408153) (lf 3408153))) (node (node (lf 127004935774343) (lf 9371909843336049639448) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410416439435) (lf 9150666023434607001652) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789159081) (lf 141298385207334) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 8560054946807259938842) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918820095555354756) (lf 878294296917508126) (lf 765703203903062054) (lf 918820095555354756)) (node (lf 7583703081) (lf 7379508364282998194206) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 9372062995410194464846) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279994892218925104) (lf 1157555961956515948) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 100615582834823) (lf 9371765723749927010320) (lf 108859570569284) (lf 100615582834823)) (node (lf 12819325099) (lf 8855256902879259574312) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 765700457271476244) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708313116862) (lf 693635711039127572) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 52228882882575) (lf 7379481339386699038744) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 84670314455066) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 7453250300183650320406) (lf 3227941) (lf 3227941))) (node (node (lf 7046897705) (lf 9297870667660967264284) (lf 7046897705) (lf 7046897705)) (node (lf 14832738507) (lf 8855401025763917086774) (lf 14832738507) (lf 14832738507)) (node (lf 1925291) (lf 141298653626410) (lf 1925291) (lf 1925291)) (node (lf 3359063) (lf 8781596019677272358938) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f046f59181a3b60f625e0d221043d1c6e38d80008fcf093c10f4797978207342d985f70e1a1c2c36d830505d21b6427e871123221e5c7028e551cf607d48c0821f049a19c420487e6a3031c4438587950f361c6439287890fd6073c1ec824d081219c23cbc1cd0bee1c343858bc10b661b6c17487110e1e48943cb8671049a460410f87950e321e243ec81d3039e48ac91685c70d66328a916cbc1039a17dc386870b0db60ba438887970ce209348c0821f0f2a1c643ec878903a61ad41c9522b8d5e17241c95181839a17dc386870b0db60c141b781c70e221e5c338826b0b662f0491285b90b4a460435c8dfea44f1dec3c351818096071c38785970b260ddc9138025001e0f046f18021076646041058b18a44f071c38785930b0a0ddc1b78d2f0582134c15884b7180139265a087668f2f07342fb870d0e161b6427e86db060a16cc5e09191244a10243cb8deb0fcf0f643f287190fb2489a3cbd191039a10242fb870d0e161b6427e86db05d216742d98bc1244a071c1bb922b0e3a1e5c3f3821d1c9208bc010820f03813926388870d043a0f641178d9d0c6a08cc724522b8fb6489e1db8390a44b1a2c73b5191978207342d985a50bee1c3438586db060a46443479224a4031c443879200a44b489417481c70e221c2c1b78e051cf6489c338826b00ae48ac1db839309623544012800f0022000438b87190f1248a2915c7df0e4a1e3c914c1f5039d489e20483b707221f8410f87298e521e72912c7110e16093433884310d1e38141278ceea32307342fb870d0e161b6428a9190a4471ca43ea4bc197820732910c79b243f000490ec7250e452f062dc8bc0a4370f648ef821ea433473c1c852178e521e4290ac791072a484e39487e0a42305d409c80990eca483e427873ea41b165c2c28515087a482e264802d02254826388870f0bc617941d881ef0722073c903c7df100e1e3a902c023001d480e388870f0b8e172460352018b8e17246464bbf907e1f9a0e6c70d0e162efc0e686d8a3ff00740d951fd803a47ee3cb81af0e3a1dfa8f8d1f11cc547e63948784839b07348f7d1ef232147de3478e04a3eb06cc8f9c77b0f2547c63468e84a3df1a3c3468e8aa36300048d881b2a3db038400751eb84ae074a0e6cbbf0e1a1c2c28a86db060a07328f4ce89081a38fa8f3c3b307211f363e683d6a3cb033c68f51e3804603a23bdc84d0ef547861eb91db80021f9c5a0c83f0e3507368d181cd0b3a0ba427e87110e1a2d0431982e9237613f41f491830f361c943f583d72331476635b8bcaa3831abc63f519f803a06ba5c0c69118f12d060e3836f04da2d042da91c09667012c5994b41978246ec8c191990f3610348ee83d896771c44386919f168107361b781c704da0ba41c084fd0e221c3c2cb858d0b52468c0e691d90b5a101c8ed8b3b170247846fa8d8d1bfe0ec41f8801d0bd60f5c0f787cd8fc61c543bd87cd03621a6c1c54b3b86e6092c388870d1bd6392459d8d9ca3c32e046fa8d8d07e200741eb91cb070d2e068c18b8123bf1e6c8eec8070fd5476e1b9824b0e221c346f18e171b262cee1288b3aa3b307340e3836f04da47625c0c25107020f5c1ec83f11701476627e91c1a3b209448c1879b0e4a1fac8e08e511d02387c1f883d6a3831a2c8e051d98b1a165c20387110e1e1c346f58df51be637fc6f1867907e2319c8d5c69118c92cce014800e839b071c1b7826d0b5e16ac0e68b330d1636d40f98e7a966736c40f98e76839b0734570ce230d16387a0e6c377038e082c59987110e1a07347028db51d1639ec1289183003a2b7457087930b861a7438a87cd07110736599870b0d1637fc128918315c61e5435687190f120732599c7110e1e1c2c59b8b330c862b7a5dfc70d0e1617c42fe85ff177e1b748cc858d0b0a147427e81c706de09b42d385a3235637d473f825117020f643f291d78e321e248de82889703071c388870b06ee0dbc2048415081a338c7198029075e3a0c2648d4505820ac45c08641170946ae8d591baa3ab10348e9c3d923a30e548e7d1a50fc947361eb838b23971f8c8e4c84d0f9946ae8cc81c706de09b48d591a2a38f0a9c14451ab89fa46ac14451c5845e086a8e1c68b056235328d5c25123561c643c491bd854e074a8d5c7950fca086c1eb919f8e221c34304860b17892cee1198b3b16832d043028b3e977f17fc2fe85f10dae2efc8ccce550d1639425dfc59f05d20dbc2d1870f2356071c13687112376468c1289183237a1e543cd81ef0e321c942f28789104e1fac5df919f238246640e951c18e221c3c3868e831d1639ec33c8bc30d222f128ccc2b1233246fe3458e80a3331a2c6a68e77233219e471d840d0c99468e8d18e84a37b09448c1879523371c643c481ce9783466c71d4bbf8e221c2c5df8bc10c820f628ddd1a71bfd46e615881d0a36f009400751b5836246ce00091b18ef6213438951af8096003a8d6c3f1071546ae6c2868b1af946a600c81b2a34f1a2c70251a5909e1f628d1c68b1d11468641f8796a33f14048c8519d9af239342808e62a3371a2c71f51998b4e465e264847aa327464c72151958c12182c64d51938d1a39428c8ce670d1639aa8c7d183231b074c8c5c7952313213c3c45187881a0e528c2cd4904a234ba8c1c251043d46066f981f31b1945fe6f982511ce5) (ReplayFast.packedGroup 6 0x42f428084a9011e093409784fd0552055c0ba812901d600cc0448013002e005400892530012003443f902b1e12363c80c903f04aa11e482184950b7607b415b82bb209206340718283128121fe0ba8157055204bc254808f217a03ac01980b90026005c00a801110fe0a9c07a87550e321e543f291e3043a0f5411783e9010d3d0615080e29a0333fc680837a90ff0224094817502ae0aa427e812f0952023c85e850124a6003400480eb006600d405c801300220a1443f82a1010e0fa4927824d04aa0f543f287190eaa03dc252847b1e263d042dd81eca4a703ac05c8013002e0054008807d00fe08bc1f491e323bf0f548ef821c90ff0a241429249036a21fc92950bd8552055c0758013002e0054008925500a240f4686cd0d1e52382c84282a1217934361448d0d050949ae15b9246a4ab04bc0ab8175006602e400b8015002201f403f822f24aa49a415380f50eaa1c643ca821d205549a61448323207a499e200824aa4ab055c05c801100fa08bc09782a902ea04a40758037006600d40448013002e005487a82a701ea1d5438c8795043a478a923c2bb06f543d6144828524920a840da829914b224dc68192548e7f16ec2d444a9825e0aa40ab817501d600cc0098017002a004425482a701ea1d5438c8795043e478a254c4a90a0243d40068009025e13f4154815702ea04a40758033017202240098017002a0044144828524921cfc04383e924ce478c10f92470f2a102420a840f0e321d5407b84a508f6407c82d904b0b760eba933c013050a0a6415082890642493c10f87950e321d5407b84a508f6499a927c28505320a84144832119fe3404927473f806e00cc01a8013002e0054008822f00ce49a41e780990e7e1c643ca821723c549a652d894515360b7492ec1a524ab13dc0925253853249a40da847908f624dc2739049834a0492254d0f500a204bc0ba84a900660a9c07a87550e321e5400b821f2171366e121837a895343d4028800d0012149c09782a902ea00cc05e819f0026005414482851a1a40748178d9b043e1e5438c873f0eaa026407b84090a9a129425490490b7a0eba686c3211a19492e17e829b06f543d6293812f0552055c0ba80eb006602f40cf80b90026005c00a801100fa08bc92582170f2a1c6439f8755013203dc07a82a724aa0df41bf838124a6140420790f4a4a7494c81e5255894a153420484fd001e497492a8501081e11ec144828524d2407c017904aa4d30c8c150829924cf343c688924ea4bb17f41f35255a4aa494e14492530509495680e8d9b005e12a482452538646343615082991a1a342c927c2fd06f5492e0098017002a00448f1524983420d340c6524781320f5491ec73f109e1f928f1cde120e240ac78d82a1050a42f68f180e3056e42f291dc099103a1f6a91ad1890fc948c62dc85a8a45b17ec2d451c7863e497285ec4f30249410604c878b103b20fc3a0471585aa0b022bdc24d0af115d61bf860107cd0aa60ba9235055209342ba44ada49e0f6417487e50e321d548e380f4894f12b4253857c8aeb00d4019857b002e15d401a80330af615e438a47598fb21c643f283d48af317fc2bc4715802e430a309c8610f6d15ee15887588af30c1411642ad8bee16a2154c03502ea42f401a803302ea48b4158923502ae02e400b801500220aa41568575809e430a156c07d218608ec1209068855300d491e82a9063e492c00a8013033e02ec91a8035006605d49169255055a0f3c30a44b98b7216d483042ad802a004c0cf80bb006a00cc91692550562055c05c80112492013c02890d68553492c29380150026067c05d9235006a00cc0ba922d24aa0ab4154815724ba15e40b187350ede1dcc3ff872b0e5e1f043f89247006a05d485e87090af615d401a803302ea48b415880bd0172005c00a801124a648ec38a881d0c26410425c923101ed12e620785010971494e1e783f4a17b02643a0871d0f16073a820d25300fa01fc85e823b048241021d3c37d074d49962fb866aa49700d40ba924b006a00cc9169263854e48ca930c7030aae1be2925d24b0271497e38186f88af31db43df8578a4bb1c14299836702c61f0492dc8550edd4966384867d24af0d9c41b88390f89495618d82350f421e94395872f0f821dcc2bcc579248d42f685e8247080240ba929c04f00a242e2928c2470389493e09c87690e421fa41ec450390aa20ca254c4b10952140c926c57d100221844045249a49201fa925d19b0ec949261f486148f1b013c11d807c8eb303d43ac87210f1a0742923c2a9055a0d9a3fac8610fe94916426881ca487477c1eb5235a46a00d41279241a33648fe3ca821aa46b00d40198175049e48b415682a902ae02ec0cf80b900260054008822f063648d40b1876f0ee61cac39787c10f4a0d9c11c87050e12021c1f4860d247b207438a923b8f0e073a91cc2a1038948de38a881d0c1948d60ba8033006a093c91682a70a4e073c3c487190eca04e4919c2e9051148c63ac87210f1a073a917c7af0f621cac39687c10ee20d9c2bcc57902c548b60e580f524571e34912c82b0eb146463868b3b17411e5e1288257199507360e387110e1a1c2c2c6858506de07342fb86d90db613f417483050f2e19ac3368409049a09ac05180a9086214741c0800f00224642903d20707211f7e40387dea323)) (q (ReplayFast.packedGroup 6 0x8fc534818d128603ac94c893d25620aa4047894708b20dbc494893700224aa449c8491253a253a248c5df0422494c34443f5928a254c95a87050d461ba442b88590e5a1cbc3fe87f1092214041fa52a982ea00cc0c68015002e004c0cf80bd017600dc094823f14d24aa44a4894301d64a6495882a9011e251c22c836f1252068c0b7807b128a14a495a92b705d24ae44aa835d0e060a9c07a87550e321d9409a854f08da252c27485650b3511b626c846d0afa123495dc80b0ff721543fd52b988b20dbc19983550ad624fc2cd928509ea1c1c4a852b7866625040998349069e1d9449f89550e320b14381875506ce03dc3e384d90aa6204639888110af94ac61a592b112814ad629492990666063400a80170026067c05e80bb006600dc0948175047e29a41b2830d128204cc1a4834f0eca24fc4aa87190eaa03dc26c85530d6e4ace2be88090e6a217c37a52a9a5320dbc0ba8033002a005c009819f017a02ec01a8037025208fc534818d1252068c4a1893710d603ac04480110a8213bc031800f25520ba495882a9011e251c22c92a70b36076c2b5835ca5630ccc1a88359127e2554957c70325094aa600a80170026067c05e80bb006600dc0948175047e29a40c6894309de4a64075894106960aa4047894708b20e6c1e1529982ea00cc00a80170026067c05e80bb006a00dc094823f14d2063449481a3126e4a6419592af02e215142a392a5128a254c49c831d25514abe0ba8033002a005c009819f017a02ec01a8037025208fc534818d12524a6419581a3126e037c4a492a512721e8c1bd52ad8a5218243d352a7873600c23d1c70d0e1e1c444a98951129e14ac18e869d09be181c24982390ffa211c3d152a5865606d493f5299802a005c009819f017a02ec0198037025205d411f8a69031a250c494893d25324a9c952830b065e0cc449c895325524aac4a28545094625243518f32a54f05d40198015002e004c0cf80bd017600dc094823f14d20634494816d254d4aae26b84e909ea13bc4a5895112920b34350852b25054aa6297860b0f4f08e41fc87a70fe7204c3f952a7833e02ec0198175047e005400b8013017a00dc0948a69031a24f494c8929254b068c1bd529da54a068c0b7929ca54b1c2418a80150a9215ac2b2895512960d1432192a301ea1d5438c87650266085411a86f7253e1e7a951c2c50d6e0d9c92f92a18f7e4a7e430885ea53b11642cd929b89de039a94cc013002a1c04385870d0e1e25544a9895106321a7c16682970f5e1cac3e0836706760d0409980f5252f1d9494ac84f0ea94a4e380870b0e1a1c3c4aa895312a20d14948c319059a478e34f9286831b005400b8013033e02f405d8035006600dc0948175047e29a40758089034206340c7835306ae0d6c8f1833306d215fc2b6893302e24a249458703250a2a6c9488959011e2592948c2a1251f49ec104528d8d5a1adc4ee5285861a0b141b3928505214a2e4c7808f13ad4a264bd808f13412a9e107802f07912a6e4bc808f132924ce496808f126529a60758089034a048482484d70b02164c27984f709f213b40c78aa1153e2a944f9870701ae29fc35082cd250614a42958a9b154e0cc41bd833300f629a418a9287852e0d9c942c7af10aa1f02941c70709261fec395880b108615f425a86bea50300440714767907e1d9a93fcd931b1e0dea93ec5bd0b5149ee17e927985760a22365c5e10d9549de2f88636a4eb0c8c143526d862e49b2939c1a52092164c1bd527182c60a5c3b888470f6149be2ff85a8a4db0cd4917d22f052149ae2db85a8a4d316ac2d4525586520dea929c5af0389493e2d78406a49706840c652478be216a28f1c36d0112063c1a683570b0215b482490f59362023c4be50178eea0d9c39887c69e1f33ec67e837a9a1b25c492e8b1a94bb06840d2893694a336dc6dc837a8e4300bc00744a98bee48c2154ca7124ba24ea11fc2a902ae05d401980b9002212a4027807d00fe090411f823b07d2005c00a8011095a0a9c07a87550e321f94528872107ae13f42ff83050dbe1c342a1c5430de12946027837f001e40640f085788e4340746ce8d9924d512b61828288895312a4154815702ea00cc52e8a51095a00cc05c801500221c8415380f50eaa1c643b287950fca04e417482871a1a0b5411783290436405c6c58d8d248d1c8605c801105120a1417481390ed21c843cc87e91a1a0c841748013002a08bc10b8f071b1636349254a5194ba12a4154815702ea00cc0448a51095b023c2564a5181d600cc05c80130022294415380f50eaa1c643b287950fca04e4174828705aa0a741508d0d045e086c78782bb1a01294609480350172004c0088289050a0ba492482a1053204e43b487210f321fa45288d0d810e0fa41eb4a5186420ba411781b5042e29441a58d0094bb00546868a5d00a242f682c868b20ad297668684a90552055c0ba812901d600cc01a80b90112005c00a801100fa01fc117902b207a363c80c837f001e42f410d808f24d20aec0ed818d14c60f6c52e50bd8f2a1e6438c87210eaa1da407a92630271343625482a902ae05d404490bd00a203ac00980170022343285ec12901d600dc01980350172004c00b801100fa090c87a82a701ea1d5438c876502720ba414382d5054234147888d03248d21fe27990488953) (q (ReplayFast.packedGroup 6 0x4c00b801500220684091813f05860dac92581950a92158c2b4856d0ade051c09e813b041a25cc4b5896912be1c0c19d85e105b60b544b7895b0d5621e618686f510c74a841b345e192e61c0c4b4849112ce257435b83dd12b608d606f8f34841b160c1bb836b033e022416e82d705ca0a4425382350bc2083400745e18b0616041be83c2841b075c018827304d60e842fd822b0cd6177c344823d041908d60cf8a9b25120f7487a414781d602240d0836b032a15bc2b485630a92067c11a80eb011206841b581950ade15b42b185830b02492c161819f01720b7416b88630bc221cc148814700fa0d9400745e1809a0dac0a9807d06ca088413582050bc1218e0cf928b12662a6c9448317068248ba09fc13f10af0d4c1a682888ffb06d410847b782ca3c340da80808f571db439a87b705dd1e9e27a86ca8eab274c047898a85230a444e0471987b601fa37cc37d0736003a35fc43d088617e433646a3858a49b209fc1a101d6022492581950b0a04fc09e828706560dea2f0c00f06fa0f2211ac92b12e625ac4b487030a4e08d40af4547a4aa150e026807c827f004409f44a78e061c1c4f343158e66205209fc0eb027d08d63b6876f0e6a1cac400880b094e141209fc089034206542b18585249602e409f823485231c0c4ce899307ba26ba11ac04d02a504fe0d0814700fa0c8c1bd4123834206340758037006a02ec05e819f0112004c00b8015002204fc161836b05be0b8c16c82e7249606542a485810b06158c2b4856d0ade048c2a18235027a0364148831507ba2bf457d849115f10c565848b0b09222c1a148caef15d612445764235806a150c0c680370176067c0448013002a08d42a38153062a2b9c5068317052205722a3c00900b209ac13885bb03d5150e3818707166d0c560c68035017602f40cf8089002600540088235062a0a440ae8a171422281c5048341254618fc18482708523004c00a876f0ee21cac39687c10f620d9c1488af306822b9218ac35f0a8621e450b8a11140e282450a800f0d5a136c18a8a03044209ac138802f0c7e0f2437c85c110c61b042a2c72d1089150e18b8aef15e22bb429384db0a3f057c11fc57d0ede21544054235833e08d411f831702ba1dc439687b1052108fe507808f140908d6568808f15d104fe0d080eb0242412426b85810b12164c27984f709f213b40c7819506660d341a9835706b608d409f80d70a3e150c11f87030e0e312211fc5450a4208fc5ea928517cd15165eb928517d1150e61f8bd317ca1c1c942451f982a1c1c6078c1118261246290823e846b0ccc11a8b0516322bd450683110e0e0b24236d01702b908d6074833308da28745118a3d146e28ec51386af0e060b2482381b514320c3c10a8367046a1f04246c8550f4111b61b4833308da05743b787710ee61cac396872f0f82202c3fe87a5092206d428f852d091a124c2a28543047208d430182150de22e5434e8b968a872d3c2a18b508a8b304460a85438e0e129a28fcb4d181e2e3410a82348923082410885b703da00bc81d90471b2212dc1b38c4305922f9a236c31106362d240da928e86bb147c29d8541129a252411fc54b08d906360cf80bd017600d4019803702ea08fc0c6808901d604a41b5924b06ba24dc1fac2dd05ae0a121eec33525090d9611081d704d50d761ba82c301d6004c00b801505be0b8c16c82e713d6296452a8a5314ca13dc09180d914be1a8426f8259062a0c34527813300f61d9452d87190a521d5494180f684b31c1c14b87af0e561f044218367055e1afa0c6c23f02ea04a401b8033006a02ec05e819f0026005c00a8a69031a24a449b894303464a641b4836f07ea09640b885410a8a151c4a4894512a60a940da8939063a0d9212cc3f525320dbc0ba8033002a005c009819f017a02ec01a8037025208fc534818d1252250c49b801101be2524248893904b225141ae83658a524ab44a784650bbe1a2430187a686bb09640088015002e00cc01b8013033e02f405d8035025205d411f8a69031a24a449b929907ea124406f8949128a14a449c8365061e0c744a0813312a60d3c3b289550e321d5407b855308da1b4c4a6425982ea00cc00a80170026067c05e80bb006a00dc094823f14d206340088929126e4a641fa84911272037c4a48333128621ac075808908be019400785430bc2251c1cd92a7038e077c0ed81d705520f74174821506ba08d42b5879f08861cd431f87ab04b10f760098017128204cc1a7876512aa1c64381875501ee154c351845f087a110c1ee83c50bbe19b22f0c3331286067c04782a906a20d640eb893f12aa083c2e085df0bc2253c4a88641059249622a1c015002e004c0cf80bd017600d40198037025205d411f8a69031a21ac49483f500224a641b48065001e24dc248893901be25241b7894301d602241b2830f063a25040998953069e0d2c3b2895505521c640478755128e03dc1cd85530a861a8e2af894d0a4211b22a1c45f087a10042a1449182ea250c43580eb011206d410482110ba61764031800f005e075c154808f128e11641e18581087a110c2fc85a887eb4a641b481750066005400b8013033e02f405d8037025208fc534818d1252068c49e849102e2147c29d85410a8a151c4a683f51291124600a80170026067c05e80bb006a00cc01b812902ea) (ReplayFast.packedGroup 6 0xd2c4d6899b0d560aa249ec53b149d24ee166870706160cc41b389ab0f821a7c39587af052d1e9e0d18875067a2684162893b0546274c38383dd13620c941bd870d0f4e275249dc3590696275c95789b0926703ac438899510e621e64cc80f313220cf61a8833c8a93022c075819f011217844bc854909ae13a427a84ef130e262c4c28707059a1a842489283131214a44c0871d80ca28622a4c459011605fc0be80eb033e0a8c4c58707059a21cc4c380f3041a1c742a4870d131a1e9e18c91e28a93068c2a4859a8e3b14ec2a08989092226122a4c56b131e1aac154888912f90d7633c86c085530b3438388788283004400a8017002602f405d8033006e048c09f82e7031a067c044886b127a050412692b1067a24fc154893312a10aa609f81a3024600cc05d819f0026005438382cd07ba0aa44a08099064a1d041bd871d0e1a1d5c4a980f706321a7c26d8258867b07541358273041e16cc2fd8a5285530b3438381a307ba2504192837b0e161c34388895512a6253c1a086ad06321904431926085471c3c3654141927a068c075819f01121784154833d0282135c2c484e909ea13bc955894b12a225244a98707059a1a842488331250625340b88529028628644a24141927a4a4c22c81a30d46252c0a086cb12a21c1c2a441418d46252c49e893f0d96254438383dd12820d741928459034605c40a082a2867b4a6c0d1893d25261e9c4a8870708b21a8c4a5833d0a9315241ae859a8a930b3438385490ad625543558345111221e44a0488983460c941a4837a8d4711644ab433d927a4a4c3d38951127e252c35781651fd90b9e0d180eb033e0484824925d01ae036426b85810b1213e427682e701160cf41438325069649ca19ec19f028e2e345c7888916f62e5435082cd0e0e4a0c248852917222e241ed8165061b11dc28e42e781d6412427684f90346048406c80d724ba055c5508a9f14d229fc55286a102ce0b34383849124e62a8c199814515160c34943413f8246063401b8033006a02ec0cf8013027e0b0c19e893b12c2296450682df05ce05f457386a3163124ee16182dd05c60b944c98943126228dc4de433d827e0b0c091818d01d600cc01a80bb033e004c19e851f126e24ac045817d011a25644b2892d08da0c5c4ad82d513cd24b622c83770e061c1c384897312de176e4b686690bb61a1a28fc2df05b20a1219ec13f0586048c0c680330176004c00b801500220b7416b82e305ca147c19e80b9011224b43c68f08925b0dac13582011e110cf60cf820d125a022c19e8929127a1a8c4a8492d927624b44bc898b146f05f4351c3170e0e11b22a3c08f011a24ea28fc13f05c60b74940413f824606340758037006600d405e819f002604fc2a3896114b22834824817f09ae13cc27c8b11163214b4383851e8a8f04fc091818d01d600cc01a80bb033e02e40448013002e0054008925d126e022c046895912ca151c3514a0986960dea351c011002e004c075925d126e259477f845910da013403f86a312b628241b6836f06960d440a8895d0abe14dc079859b09d225a2504c0110a860ca4009801514461e340dd82710cce2992351c92b00260054504834b06a2257c351895c941300442a1804d146e05324f3c95d01e625a427488738aca0e5c269454781d6497449b80eb24ba279c439804d0a8e03924f3c45906a22574079896909d2255e1cb83c290e703ac92e892b01c621cc4af831102ba1dcc39787a501d6497449580e310e6257c188845901ca151c0288a0912ae021c11c853d0c06101a439c3210542354c6aa837a8a8f13bc1b2c45905471be41e1413f824600dc01980b9011204fc15185471286022c4bf8873002201342a1800f029a0d2c1b245478546048c2a3804d13cd293e2af859a8bc317843aa45478a8e0a8c05c8017002a00445274a718aba166a532c6610b511a2638884650d11297e0eb820894b7174c529c5d90b51293e2a181b5065249fa51ec55f08b20dbc1b6853707b6166c220843d077e09941074a3b8e221a2251bc013002e28da2f0c08f011a0aa22a3c011027e0a8c091818d006602ec0098a3b0a8e013405c8089029e05341a785e108b21be42af8719087917862f08703251528ee008813f0546048c05c8013002e0134071814d00fa28de1918d051a060dea511ccf919ee0dea50cc45f0df2157c50bc3db087924ce38787a685230d641a5835105211d564a3808b13051786199819f12662a6c2f0831702ba13d43b787550e560b3450ac7c106cd28266b08fc31abe366a151c18d0026005c77f82a3031a005c00a8a0894230d2c507c351051128261508fc2854704fc0c68013002e00441514a038cf219323cec79d24260e424bdc0f3134117861b78333033e24cc54d831702ba1dbc39587c106ce0b3436587548547038c77f420d927e022c4bd413f8246063407580370112005c00a8011034a048482485810b2213cc27b84ed027e0a8c2f0820d13cf0bec0a645e1828e151e1a5804d02990a8e7e182a101d104fe075904909e6164c0d28121031a02e400b8015002204fc2a380e8827f412427981a5024204fc074420d8012003402d843d088216e41d64147828e023c0468a70828f2a740458b8a827f0694090927305463f0a09dc209042216dc0f64123831a03ac01b8033006a02ec05e819f0112)))) (q (q (ReplayFast.packedGroup 6 0x1c2c3878c0b17de138c388870d0be218cc31a84f90c063034380869f06320b3436188430e56214c37685330a4301ec51244d98be21c2c44684d90ba616a226cc70b0be21c3427c870f1816303473b869f09b22f3a27cc70b0e2230243878c0b0b862fbc2e082e689b31c4438683770ffa18d226bc067001d129e69186b91a29124e1e5821117de010c5814491848e48e21efc53302c50f761528284875f19cc2d1867086bb164c1bc8377024d0d661838288867b37d473f82511b9d0cce00087f710561c7a198c70d0e1617dc36d430d860e0532185c5b902450b9e2cb859307950b16000804905521c4a161c7870553213439b42918e1a1c2c36c8519039909663c89213072508d61b7802f005209aa106d1bf1d0506361b7802b004a09aa0b3c4c90245050e029800e82830a3c8d4413f836a0822091c37d075d048622f83c2817b08fc0b140bb8b0a1c2c35f403786de16140c94031806e00cc01a80bd033e022400980170022048c09f803105860ddc28f83f5126e2584045808d12b2259449680bb12ce059c26b84e909ea25a44b780f3092225744b582d512b61a8494185290e3a258a05dc45910da0ddc0d180eb0a8213bc2cd856512d203cc4ae825906d6003c02782b704d500c609f8123031a03ac01b8033006a02ec05e819f0112004c00b8015002200c4090893712c2022c0be817f011a25644b2814102861c04386870f1a1a25bc162830b12cd050e19581a3028608d40b384e9041909660f092a6846b0cac22c81a30a8213bc2cd8565041b25a4079895d06a20dea0a0c0eb12b60504380870d0e1e3434948896e8283256c4b0845910da050c0a0896702ce135c2c0858909d213d44b4896f09220b34350896b250614ac294897112c60f6c21e8441080e0e6433081db8c5616a20b3c96708b20964351896b092225a20a0c96109de05020a1c70712de116438187090bb625ca0a0c96108b2068c2a0859b0aca25a4079895d06a20dec2a0832f037a128c0b38fc28243068c075819f0242412492e80d701b2135c2c984f909da29645738b1116322c4c04586a1059a03cc569928315ea14ac1a88b1b06620dea018c13f024600dc01980bb017a067c0098017002a0b9c0188943011605f40bf897f0282050c380870d0e1e26fc4de8d0501be0c2c4dc41438656068c508837a8283068c4c9829102820dec380870d0e1e26fc94889bc82830c9414340318022005400b8013017a02ec0198037024604fc17381a3031a03ac0cf80b90112050419582a902fa05fc04681db09ae16042c4859309d213d4277803110e20dec1ac8351066608344d289df251a0f7c4ed8a3d028508361ac8351094e03cc18689ad135228f435581439fda050c3db4031811603ac0cf80890bc221bc4c3898b130a03cc383820d092200c44c441db811a05fc0be80eb033e02240ed82350e021c3438782c5067a21cc4e989d513960c2e26f830a867b0dbc075896d0e1e1c2c19e89a513be4a344ab433d8e1e1c2c07989ad13521aac7f681651a450cce4d180f313b10b1606f8d04846b0cac0d180eb06f60d641a886cb094e0b1443989d71342274c35682c9046a272c26f83df139e14ec2ae859b08be11944e189d10a5215f4404880b101a1cd4395872d10be1fbc422925f06ba0fe2162c32b03460dec1ac834b06a21b2c253887108b20964162830d134a27744ef89d913b6137c94683de861b03cc4d18491134d0b1619581a30a82037c0b8804d02a9076e0bf808b01d6067c04485e110de21cc4c380f3041a076c4c284d9058a1c04386870f131a262c185c69d0a5615f495d8492858b116412c898909221c1c365898a8553067c044886b058a0cf449f82a909d213d44a589510d5e0c32154c86b067a24fc185894710e6252c15189510d5e255c49f82a912950c2e435833d127e0c2c380870b0e1a1c3c388895512a625444a7855706820b24356864124be217c39a87bf10620d9c33e831d0b821ff449c430b90d60cf449f832b03460dec199835912aa155c1ee86cb12a21ab411a894909be0c2c1ef894d0a7629c21efc7030a424aca1eec32b03460dec1ac895510d60cf449f894b0d6e0c367f681651e690c2e2ab870308be11944a2894f0a5219042be925f253e2022162c86b033e02e404485e1058a16042c484e909ea13bc4a5895112921c1c248894d061600c6018814307be0c32185c951129621ac49f86af0616050c50c87b686170c3402883db010206d47e542c588b221ac439894b058a0a8c4a8870703b62524248894d04b20dbc3d192a51271076e19581a30a82037c0b8804d00631be400781db00610b16439894b127e0a8c4a886af12ae24fc439894b05460aa64a886af0e0e116412c894d092208d44a44259834624f20a0c011002a005c00980bd017600cc01b8123027e0b9c0c6819f011205040be817f011a152415484d70b2613a427a84ef0f4e21c412c8889050d09660d18875134a27744ec82c50e0e1a841ee825913660c2c5044875834603cc4d489a30e0e0b3449d86a109220dec94189a70a5228f44cf487190ea273419e897a8f4f21c443c42a981d624cc3d382a310e60aa41a8896d83aa0b02154c1a3055226944ee870707ba26cc192834b06f61c2c4ef86ad12ad0aa607989a912760aa438589ad0d56255e69181651b090aa60d1837b06b2) (ReplayFast.packedGroup 6 0xd9c04480eb02fa065455647fb8b2e164c1bb8aa68fef00bc10747d796ba181c74047b7824e27223d3c5ad0e221c3c2db82030bc91e8e3488e768f23009c00747219d0a37fc385836f04da37641288ba28e3b0e1c2ed81ae8ddb1dbc42a875e8c731c3c3858c6d0e1a31bc376869f0c722f72376c70d0e2217ac123870f0e1631b463483770dda084459185c51ced1bb638687110b5617c431946a38e5e20da31ec09f001d18e6385870d18de1c3c636869d18b20ddc38885eb048e0dcc15280df14820c7c30185330e02066c06381630eea1cc442d86ea8bdb009c06245eb8c7a167c31c449386e6013c12541818bda16742f540e186ee083a06dc70b0e22302406d8bef08a21c3c60585c30e1a30340708b470c0e1c0413d867f106e1cbc40787c5106a1cb43b088330e561e843b784931d021a7c5e7831d0dda26b4169819d0e3a138c1bb8373047206a415280c701be04740c08a2481c31c2c37689ad0e3a1c44604870f1816036c5f785c309261c34606888d0b2e0de41bb83730e421a7c5e786a317e618147378737054a092c07080df009e003c03f8043018a2c0c013813e8e6f1c4438781bb036a17b2390c70b0e223024249870d181a3a043028bf30d471c2c37689ad01b62fbc01f86a28ddb1c74385870f18161c8439b835d01ba03645e78a25059a1bb239bc71d0e161c3c605870d181a1a7c5e780dd06b91c8638e870b0e2230243878c0b09261c34606859306f20ddc5a386071d021a7c39b8bce8ddb1c2c3888c090e1e302c06d8bef0b86138c3868c0d0e021b2c376860511fe01cc5f9471d8e1a1c2c606870f18162ff434e87111812036c5f785c3092622342cb85930b1a0ddc3908bf3080e01447408607168e01cc03c807b11fe289438e82d105a60b3458189ad179e003c824802b027d1c8630283831c2d036e249870b0e1e302c3888c090e1a303406d8bf30c0a1c845fe87878d3a3a02390c7210b26165c1e187910f0d1c862c9859707861c84385871118121c3460680db17e61814249858d06f20ddc68b8127093626b408b8d45099204423c8c7210e161c44604870d181a036c5f986050926165c1bc804d009600dc6ba80c519c62a2447f8175011a35145fd839702251e1e00f85930b2e0f0c390870b111a003a390c70b0e2230243868c0d01b62fcc30284930b0a0de41bb837306de00a4016839f032a49cc6a28c05151203bc4d640db89261c2c44685970b2616341bc837706e60dbc06d8b030e42048420380510946007c0078029005a031493988ff007a26b2390c70b0e22302406d8b0309261c34606888d0b2e164c2c683770e42181c5a3807311fe00f44d69049080e0f0c0288079005a003a390c70d0e1630343878c0b17fa1a742498e8081b7124c06d8e8109261c2c3878c0b0e1a303444685970b2616341bc83770d3a1a7c5fe8bcf0242128c06f8407003e01440078029005e031409f807c81b7124c385870f18161c44604870d181a22342cb85930b1a0ddc30380db168e01cc47f840707960f0c028807900f6170451287870dda1a7c5e78721027d1e1e385870f1816223426d8c05073e003a376c70d0e16303418f85330e22302422a8281033e1c3c605870106f21bb238ec70d0e16303418f85330e22302422a8281033e1c3c605870106f21a7426f86ed8d86210c422872b0e5a1dbc3a4880d02c203042be812902f2022401b8a88830303ac386870b181a1c042c2837906de14cc18f857d02c20d9c0c0812903222a2206dc70b0e2230243868c0d0c0a2fcc3038b470e1e302c446859306f20ddc16882d3059a2c0c4d68bcf027e049c82480db0056135a290c39309f30e2426cd1c90fad124e385870d181a1c3c60584d90b5613e473b869d17fa1a7c5e785930b1a128c06e89ad0b5e165c1bb849289b31c2c3878c0b0b26163426c852109be1bb2290c4d90e1a1c2c3878c0b181a164c2c685210d3a1bb624c8bfc8a43148406386030e161c3460687010e3a28940cd8533063e1bb442d87310eea058a38ec5210e221c342f886330c6a13e4301870b0e1e302c60487010e3a1b0c422872d106a01cc47f87858502115433f471d85a60b344d680d7179d148626c87110e1a17c431986350e161c7429084f90c061c2c3878c0b0e1a3034380859306f20ddc36582d3024e26b238ec70b0e1e302c3868c0d0b26163434e849d17f91b2e18f85330d861bb442186bf90aa214a26cc7110e1a17c4319863509f2180c385870f1816302438084d916060b4413f871d0d961afc36146cb8d96031c385870f1816164c2c684df09462ff238ec70d0e161c3c605869118191b2e385870f1816136458182d108d61c4438685f10c6618d427c8c0d0e02164c1bc8377091e2ff4365871d0d861a7c5e7807311fe00f44d6873781ba049a38ec70b0e1e302c2f8888d0b2e164c26d84e3180a2fbc2d4839d07851b2e3858711181209fc38685f10c6618d427c86030e021afe422872d106a19fc22a86a380e623fa247c69d09be14ac361848f0ff6210a339c01d07161f548fc81b28bc3489c0e845db8f06152640387d289b31c2c3878c0b09b21c440f7870d0be218cc1f48635045e13e4606888d0a922f3c0da85a90bb61a742f08da51c2a06b4338c01d0f0a488c1c545e18e1a17c4388863506ee16dc09f45db9cee16dc1488dd88a93)) (q (ReplayFast.packedGroup 6 0x1c2c2ed8c468f4315f4060880f0e5f1cbc3a540fd8b260ddc07e90488e9f21843bb474980ba003a398c6971c3d1cb6386870b1916165c2c98e1707060f0c6254725809a00da390c493001d05fe1dd817e852738cc72f84af1d05035e388870d0e16035c1498ca48c73172459a45ed9c460fc472a45db8b8a2c722a2c70d0e16165c2c983cb09c700fc62542978e1e1c343858ca70d5e325a14ac57d0d86151440642938c122de206bc7110e16035a13fc37706e60dbc015927282ff0ed471740d78c0a182c5ba409b8e221c3c2cb859306ee08241e185b70bc501a614986390e161c44634870d18de05fc3038b5d092601a444d800f09c61c443858c690e1a31bc0bf860716ba026c037891b08aa0a040cf85db02ca031c14b85c10e1e31b4380858506f20dbc2f68c5909be1a7414a86c31afa2f74422884901ae1cb439889c90e921d8c08e80c101d605d40c88aac813701a414986390e161c44634870d18de05fc3038b5d0926226c2ed800f018e1c3c63687010b2e0de4520807f033614cc18f81630ede0c643958b230f8209fc062809d01362e8c556834305a20d9a2edc5db05261c2c3868c6f0e1e31b42c9858d06ee0dcc152835d093a2f744e48c590dcf1a7c8f245db80d20a4c31c870b0e2231a43868c6f02fe181c5ae84931136003c14b870f18da165c2c9858d06f21b9c591818105a2176c62c84a30bda01fc0628029078517b606382970b821c3c3858c6d0e1a31bc38085ec8dcf01a414986390e161c44634870d18de05fc3038b5d0926226c00782970b821c3c63687010b26163427185db18b2128c063831900fe17b606c80df13922f7427282948633165c1bc83770bda082214ac69f06320a5436187af10aa210a2edc2930e161c34637846b052e17043878c6d0e020ddc1b9848f018e0d7415289c9019e2f72271c70f0e1631b42c9837705a60b244e480db01fe4122236c38b063b176c0d8417f88da01a414986390e16226c2c6837906e60c740bf82bf001e124c026804b07be05c401b810b01ae0a120bfc46d00d21c2c44d91af02fd11b618e802b004e05fa18ec639052636a43858377063905fe14b85c10e221c2c634859706f2031448d82810e02115433f88370e5e203c3e288350e5a211431c8ce319621c3c636870d18de16141bb837306de3514939819513922ab427282d302fe05f4361857d0dce0d9a18ec2091b9e07c4591427b8e661d3a034c2930c721c2c3868c6f0e2231a42c9837906ee0dcc00f8127139209ec48d806b00d22d7452086071a2e032c1528bdc84f71c3c3858c6d06f20ddc2c9801f024e272416984e5052e0c7400885c10c721c34637871118d20a0422a803f04f62d7403a8a4108da2f7434f80cb1a3d11b61b9829306ee0a9213dc7010c0e09ec33f8e17106a0e1c39687d3108a1c9436187830d3e06c218ec70f0e1631b416882970b820a4c3868c6f0e2231a4380859306f20ddc1b9801f024e2724272803d12360a94035806917ba2d74520869f0c0e1b2a14bc70b052e0c74591846d05ce01ac61b8041123511b6236870f0e1631b43888c69063a2c8c2e28d150526369431c82970926226c007835d1392138c08b8d4289c700ac281446d85261c3c3858c6d0e2231a418e8b230b8a369431c82970926226c00f800f08da04a4271850383e2372a236c2930c720a5c249870b11360dcc00f800f018e1c3c636871118d20c7459185c5195e09fc168824b0e1a31bc380858506f20dbc6b881650606290403f8c19029a0c7c23683350136036c082819489c71c3c3858c6d0e2231a418e8b230b8a35c42c2837906de00ac0138d430322337c0ba8aac88a305d466f431d85260b361bb8210852f0a4c31c870b0e1e31b43868c6f0e2231a41bb8b5d0c0e39bc2e2821116450a4e31c870b0e1e31b43868c6f0e2231a401082931646171414b8b5d0382181c2d68e6e852f1c3c3858c6d0e1a31bc3488297037608ec387870b18da1c4463482931646171473b87a70bca16cc39042978e1e1c2c636871118d20a4c59185c500421c346378bdd03861a7c2d68e76852706a4385870f18da1c34637871118d21c0414b8c3709c611442e1827b16ba06d45ee869f06320b343618293108509ee13d8607063a08e433f85030f410a5e01086390e16226c3878c6d0e1a31bc3888c690b2e164c2c6837906ee0dcc14b869f0d3a2f7462c81b516ba181c1ef80df024e05c468b89c9009a045c040800f1a8a009406243df8b2e0de404380850096031214bc02103521c3c3858c6d0e1a31bc2cb859306f20ddc14b891b018a012c1ef8a41010a14cc18f81b517ba0b343d880c701961eda3d8c19b24e10f7e31c870b0e1a31bc3888c6900de1f5a14bc6390e161c34637871118d20a5c0da87d6852f1c443858c6908aa0a040cf81a90e1e31b43868c6f0e02164c1bc837717ba0c6416688311392049c06382970f5e1ec4395872d0e8e1f043b880c106ce21341ef8a40909b0224385837902ca00dc55681771af920c6387870b18da0b343868c6f063200840d4858d06f20dcc2728831018e032c5208171009a2134149c72b0f5e0a4a426c70f0e1631b4166889b0e02210c36185c10ff6003a418c70f0e1631b427282cd0e1a31bc18c871118d21154140819f03521c042c2837906de0a5c3d7872b0e8e1d7c3e080c1023a) (q (ReplayFast.packedGroup 6 0x16141bb836f024a06544f48acb011a339c01e83af16721fec2e98786901720ec3a6c8130e9909fe386870b006e164c2c2836f0c7e19145e6827304fe0784015802f13d2202c606484b85021154060483581ae0432405c4d30dcd1dde493803d16711516386870b06f2165c2c983cb0a8a312c493817f00520312228c70d0e16035c026804b159611446b847759c8e14746b88501193d1dbe388870f0b2e1614220843d0b660e6c2f1474b833e02342ac80c10e8a1d2c43088390eee1dcc0c3835f02b91d7e1198da48e6b132408646e78e1a1c2c14b86e7192d1cae40987748e4b1c4438785b50bc91b9e0788d5088a7114c5248a3502622802229c453153204b461244a786fa465a247d2570cfd114e097812b15810f7e2dc866a839307246e5423f811a338a07ec475099d02f623a849880e711d424d40378e1a1c2c3888ca50e1e328c05e89e3033a1394169803717c203f4392870b0e22212c039889f001e1c343858711194a1c3c651803717c21a7c11f40fd8e221c2c05e89e30dce2b1c3868ca50e1e328c01b8be10d3e212c039889f001e012c02680fd149608fe031806516ea17ac41a806881fb055c06580e319ea05d465b4037806e212c385871100e6227c07e800f0e161c443738ac70b1a0de41b9804b009a33ac0b88d7d02ea292c39a8d4c81fb00dc38587110e1a32943878ca30b26163422940bf894e347a01bc037109601cc3858711017a278c44f82a1001e012c388870b0b2e0de41bb8211018a2cd401e8922806f212c01b80730e161c3c3888ca3017a278c169889f0b2e16341bb83730b821e9c15280c7001e013402880fd1912037c05f85ab0926101c1ef40fd8e1a1c2c3888ca50e1e328c380858d0b0a1a742478d7d1ca211ac280851d193902fe3878711006e16dc2f180bf0e16165c1bc884b00e6227c3d3800f00960314491837706e60a9442f80c70dce2b1c65180bd13c60b4c272819d0e1a329438085930b1a037c24c8a4b063e18e43b7872b0ebe04740778c91072e11d463d8c9d089208fa05fc70b0e22165c1bc884b00e6227c01b87a7001e012c062892300a20ddc1b982a510be031c3738ac70e1e328c05e89e309ca06743868ca50e02161405f843d18f61564046857d19d6202c34e872b01fa322242fc70d0e161c4465285330a56292c06f8c8890a701340074851908e1d82424c59706f2028406246e780e61c44385889f01ae003c00f80d700e61c2c388889f001e008405e89e30e1a32943878ca30b2616341bb83730dcd1f063e08e3a8f87007c0074725949614cc06586390dda0472080c7c306cd035e1bc804b0e4900de3858711109601cc44f800f0e221c34385837906de013c025804d109209ac01b8bc7158e022c491806100be01a42f580d71bea04046e7484b8e161c4405e89e30e1a32943878ca30b2616341bb83730042007c373c4a3054a32243738be09093012c02681cd198d21162d685a882031c44385836f0112093c1358bc681ff008400740738e161c4444f800901fe0d740148025004e027404f8bc718f60ebc0808d371a5635248c2840d1a761804114807307c50406385871101fe02f44f1835d0052009c012810086bb165c1bc80c481771c44385859701760eba07fc70b0e22248c05e89e301fe0d72399c7110e1e1c2c1bb85b30bc6167c2d68a5f0cd903fe3858711017a278c491873301fe1ed62c9859707851e1e388870b06de075c13582730df317ec33540ff8012000c388870b0e1e16141bc837706de00b4014802f032a083c1048ac70b6a16b407f85e319221be40778c7b011a32ea399c70b0e22248c05e89e3007a2cd2229c69d094632221aec03f188d0406388870b0b2616141bb836f09a60b0464880f101b503fe388870b0b2e0de41cf80c5188e00fc49140fd81be1dbc31c8a4a81b316b42f140bf8e161c442cb8379018a248c2c984530786311a05ec70d0e161c44652870f19461c042cb8379108a1ccc1ae80fd01fe040401280d9018e2b1c06d8c91018a292c0cc82c9067e136c2aa89230a660c7c8e380bf01791cce42288370e221c2c44f800f1092012c026878714961cd4386870b0e2232943878ca30d3a1a7c64480dd17c10ad642582b50e661ed2424c837108a1c44385889f001e012c02680510f0e292c4248734909b09546e947358e1a1c2c3888ca5063e14cc1bc8037158e03ac3878ca30e0235f46758177039a1ba46ec8851057e1cd406d87b305920aca424c70b0e220de401b8ac70e1a32943878ca30b26163434e869f19122f8424e884902260afc1418c27039a04ac6ac48498e161c441bc8037158e165c2c284750992327421e812d18f632fc6b4840f1ac920de2c9837906ee007c09340d98e1a1c2c3888ca50e1e328c1ae80d919121a7441b484586ee0dcc1b79272906f1c2c3878711194603fc08080db19221abc74547878e1a1c2c3888ca50e1e328c2c6837906e60134032806302e201a42f58b7501b2182c3c38c88906b182c740423f833604b42a8823f02c120c61d98e23095e3842406c7d30fae0ecc8bf8dca8faf37046f382511c6d1f4e6f18e1b04a236f23e0c3b51c3d1e4602b87908f6f1c4438585bb04ce19b23d8c6b91ca91ebe7178e47081a39ca081c103209118e618f816282ff05fc70483b71c29176e388870b0bb6170c31c45db8e22) (ReplayFast.packedGroup 6 0x16342518c8b04b2018c02588a106f2165c1bb812713d2019452680cd001e341401483c31a120ed4625406586ee1c2c38685930b1a128c645870f194e0a5c3508be306f2049c4f4845104b2018c02588a10b2e003c01485450786312c39b806516f2249c038872c852f1c2c386837906ee164c09389e90b1a128c645825900c622841b98d1f019a045c5268d4d02e2009442942598042007c22841d78e1a1c2c450800e831b39cc1288dca827b09640e840d984be08b203ac2bf0509018e031870d0e161c3c65383790b2e12f406c806300ea32a401b87010b8204f40eb86031096202c3c2413d80ea018c675801f0e41018e03a818d0e1a1c2c45083790b0a0dbc22880630326049600f885280c701d422883790e161c342cb80c5124e0634450836f1596022c5e6806304d602fe00f804f001d018e386870b159602fc031859706f20314493808d19020e5c1bb8593027a04940c6815d857e044a09ec70b0e1a165c1bc80c5124e01d42c9858506ee0dbc4f48297007a2ce4104813d032a133c56586e7011630340ea8bcc827b01d41bb870b0e1a27a42cb8379018a249c01e8b390412071c3878ca709ca0b4c22880c7033e06342c2836f01d60afc08e8c0d02161d743b0819310c2211c09487b30ee20acc1af833502ba30a409e8a4c852f1c34385870f194e27a427282d300ea018c14b8451018e00dc2cb8379018a249c22a8281033e16d42e0838d031a1c042c2836f08d6155407584c902ce047464b810d0eba1d8c0c9886110261ffc41d84bb0cfa152c31f8c9f0a2e11022aac70b0e1a165c1bc8063017e0314493858506ee0dbc0ca8acb011602345e68c81072e1b9c606803d0582075459c4503803e039a228c70d0e160de42c9858d06ee0dcc15281270e42128c5f189e91a3e033c64542978e1a1c2c3878ca7006e0a5c2e28b3900ea0b3214bc0750e1a1c2c1bc859306ee369414b89e9024a084422885031671114603a8063031a0ddc2de82bf042207aa14bc0750e1a1c2c1bc859706ee03141088776817f1c343858c4b00ea018c0c6870f11421c441bc85970b260ddc0628927007e010403289e91672049410885b5075a178c264859f0e1a1c2c0c688a10b1a161400f8853001e014428e86d880eb018c0c6870d0e161c3c65388a1006e16342c280750046003c14b8c4b017e170c228885300a21dd472c4297852e045403a80630e1a1c2c3878ca70e220ec417385b50b5a17940f7855519d6333c00b80490e7a1ef43ea83890d420a845f145558aaa0634386870b114201d4011800f0b2e0de4062892706de035c0278acb04d6022c5e645558b2e164c3d383ca897b33ac66f86b919dd0a5e0c6870d0e16228403a8023052e003c2cb8379018a249c03189e9007e00f46258b39097a20d41cb86f903aa035c08544bd8e161c342cb8379018a249c0cf8075018e0a5c075870f194e1394169811d0ec6204c41d803d167206344508023001e00dc22a82810e0216141bb836f041e170433e863f04e61be40288440852f1c2c386859706f20314493819f00ea008c0638063071a063445085930b0a0ddc1b78125032a27a4565803f007a312c59c8297072e320437c808d197603b460681d5054209ac0078223050d0a5e386870b0e1e329c27282d306ee0dbc64b80ef0aaa353408e875d10c21ffc25e86b9052e350c60687a70581114603a802300c60634386870b1142165c2c28451001e0ea41d680510b721102228c063017e00dc386870b0e1e329c62585c300ea008c0c688a10992003c2288d42817f1c4438780be81b3031449340bf8b6a036203ac18d0e1a1c2c450802100ea02fc3d38cfd001e174e02681cc80eb1c34385837906ee164c09389e9031a16343998a4d019a128c64540658e161c341bc83770b26049c2e94063831a1c3438588a106f216141b780631596064c06b88530f860192031c18d0e1a1c2c4508075003e018c271c051001d018e03a80c70e1a1c2c0318a4d006e165c1bc80c5124e115414087110b0a10f4640808d0e96335c094812d0256327c6148cd3081a073436b8ce7198e16ec335423f80a201fa03ac70d0e16165c1bc80c5124e1c2c386837906ee164c09389e90b2e0f0c27140658e1a1c2c2cb859300420f0c39087c11895018e0c6870d0e1622842c9858d00ea2b2c031800f003e019203ac18d0e1a1c2c45083790b2616342c2836f0326035c42987c300cb01dc03a84a30e5a2de2031c70b0e1a165c1bc80c5124e00dc388858500a2018c032843d16f217ac6378c810c1208fa399c70d0e1622841bc858d06e6031c4298170817f1c34385870f017e329a396c70b0e1a31bc01b8711045e18242f5872c8e431c34385870f194e164c2c6837706e60a942518be30d42322a0ebccc3031a1c3438588a1001e1c845bc8ce30466013c665418d8e1a1c2c0c68c4b06f2165c2c98377018a249c0eb802d024a174e01f89e883af174c385870d0b2e0de40628927031a1c44387858506de060413f84430df2075c13946f98e1a1c2c6408037179a19143fd45d38e161c340c6817f189509fe388870f0e6606020c6c18d07361ed20c6c70b0e1a0d7449387110b2e164c1b78c8104fe174c016802b07921fec139818d0b661be23fdc70d0e1632043888bcd075e023c67345d38e1a1c2c640827f06ba249c38883790b26))))) (q (q (q (ReplayFast.packedGroup 6 0x726387870b12da176c0e48b1c92db1ab435b8c4292d721cc62185c5162502de05b89698b461d86386870b0ec1259635c8c0092af0fc470a4951872a193441487da92931c443858732925b481c0e949238fa61f6a414c83f105123e68c487ce91ef1814034486f8e221c3c47c486d800248743c747d3907e20a432847b39d1212dc6a4472d8e5a254471f472d9292248a0eccc7f175a190c63b413b8e221c2c4368ba6816f1cb46658e05016e1a3c6f740b7816e1c2c2d1870d0fa616f46f38e050b7637e42db8df30db214543d98deb0fd604ec20681e303b224b443740b78fa638142de8de70b7637e42db8df3004e1c2c2d1870d0db21b6c0a585930b0a146c0a485190f6637bc26580b7095e078c47b47d38e16168c38686db06ee0dcc1b7892714a11cb649c85b70b7616f439687d2929f1c3c3858037192a170c62248f7804e052c38780b703b223dc49f8641128f2fd43568c72927f1c443878c8d0d5a2ffa490c4830d72320a396c5bd0b26161439684cb004e16ec2db870f0fd647c449f8947129e078c0ec85db11361adc4904955a4022cba4a7c5bd12360afc0ee894f12a725244a8ce2b096634da4a7c5db1142190c4394949895e12dc69f48738e2221ca48dc5a50296246a4a3c5b7128b1a3c72c493f8e16168c38686db0db216ec2de8307004e1cb42d2814b001e47c42db87eb0b261614265858d0a3a16743888e7b1c7e39ac49f83db0c660edc7418679188212c46a882bf106e044249fc70b0b461c3436d830705d2009c2d2814b001e004409d824d17811cb638585a30e1a1b6c18385bd0b7616dc36c84fd05d2165c2c2851508761fac396813b049a078c0ec893d125a176a49ece470f5e486a09dc5a5004e052c00783790b0a0ddc1b780b703220afc09d82848e5b165c2c2870b0b461c3436c8515087613f436d82e90e22395473d91e91d1238fc1db872d24351f4e38585a30e1a1b642cb858519de337c673844319a61f4c66b85150d1e336a3e9c70b0b461c3436d82e90e221c3c20687d319c619e401b86a518ed24ee258889e926724cc6ef49398e16168c38686db060e07346ef870b0b461c3436d8307039a24ce3458dd8925b1acc44d4927860e0732491ce6b09623542439cb2d240231022edc70f0e1600dc2ed88730b8e3122490c6ad165e4804621491b801e0a141bb813b83ca06e409d48a18e221c3c45048ff8b8a171c5ca48f997862b742e48b9291ef1c3c3858037192a171459848a197762b6c2e28bb8913f0e543ecc0010fb2213c38b489b8e221c3c44d920317d617145f64723900e1c8c008800091371c443878aff1602170c57a488d8b7216cc3f548798b7616cc0704875964e2ca42e18b0e90e71c3c38585db166d12ee387870b097521c6388870f175a2eac2e18b8a90df1c3c38585db18fd21b663a864318e112ee25d886d0d5a1aac5bf486d8e161c3c25d80db0d5e2ef2435c025031602da413c84f104d217e20483d8908f48540e948358b862cba3f5c5970b260f223e9c5a30b3a1c4438686330c6a0fa411791de8ba739fc2068e32897b0fc46b0414b80a2052c0e6870b0b461c3436d82e9097a02241b7804f0fd609c43e985d30e221c3c3e08e4d1b8a09542db85bd043e391c7138795082e213c5d58bad0fb2170c1c847ff8c8223e40468a768ff72cfc3208b3c8fd712f4044804f00a21be23e9c04d097a02241b7804f079a1be413887d30ba6168c2ce87110e1e1c3438581cd0db61b6417484fd0ff60f643f588070f36087410f822f04aa18d473f80610c0e3a2403186a518f91fee20a840f1ba616f471b47b38b2e16142dd85bd087512f63d98057097a1f4c8cc47b3897a1ecc3e9c04f079a012c3e0c5970b0a1be422044bd897a1f0402b91988f8312f43d9c05119ad1dde1d98386897b012c25e4763a486087a25ec59d0b461c4438687630c6a0f34027870f0df2339c671804d09791d8e2d1859d0e221c3c3868763009601340338ce70c66338c25ec1cd198e16dc2de8cdf19a612f43bac679081a31da3b8d243043919163238645006d1d8e02783cd00961be23b0c3050db51d763ae88db012223da3aec08d011e29d23a5c7110e162ae4559864314e5052e2d1870d0e161b6c0a586d88e83318c630860716a91cde03487110e1a313406bc64116a6181c627406181ae1c443868bab156631e4045892100c2017c626860b16bd1be62d185970b0a1be22e9c5a30b2e1614028804b0ba61be62aa85b90879174e0258ccb00a237ac37c8df31bc61c4438585970b2616141b78df9088209c420a85d31bce0f041d9873397161cb661e86431871174e1b7837706e616f42e94721828e242237cc37706e60dbc2db85d38ba62942373c1750cfb02640008b410e811556388870b06de0ebc33585bb04d515162b086fe89772e0c8ec8bba878f11a406243c5878a16441e3445188ae285a225c45f0a6e166a18dc7090cf90ace18f86ea852f16f42dc827284ff0e0c22583f884b3009405641d783360c6c0b1406580023924099406380c6075c02a870d0e16228412c800f00ca09640eb80630e1a1c2c388870f0b2e164c1bb8029004e0f0c625817f030208242d6823b2471075e031870d0e16165c2c9836f03ae00a401383c3189605fc13f826d179a1f4c1da87d683af0964031804b03ad0196386870b0b26) (ReplayFast.packedGroup 6 0x203e41f881e9013213c40b4739909e1ce22bec8150af91f1e407857c8f8b20242be43678f8e0d9a389c7c506cd000638980008e4f1c9c00047178e2e000249ec711016e1c2c33541838332060a0c2c1990309061e0cc8186831306640c444518abe11422a2c70b0a89212e0cf884a8f0b1c243c24167805a059a05dc0b7017504862778120827f0b7409f478d80421e32062c1a7018905c60d1817087c70dfc1f14195834206520c8c1a103211a1e38886868d0b1c443424477870211da1d6c37d07590ea61be83a887570df41d54479870211e223dc38108f50f861bf83e087cf0dfc1f34127834a049a1f2c37f07c91bc638686f08dff1c2c37f46c98e1e1b22363c70f0d8d1b1638786c4831f06840c741938342064a3c4c04f0f110f1e0d383c68aeb01742ba49398ec2379a3e4c677081219ba18ac3670afa0c543e447bf86ce0bbc30987be924f1efc1b3492186ce1f2c3e4491b8b7210dc014812290d7014c435444584ae0954839443f888a160c21f48ff882e1b9a04dc7a7016e1c44387809b0bc923f609d8645097523ee8d2877c8fd739542578e4281b3015406c47c180b20c0c11647618bfe1d8209dc13b0e1e1c2c490415d805605723c4c5f5048208aa38fc71f00011d0e12f802703d913e627c83908df300741c446b7816e16a22aac37704110de6403874283bf12dc1ca41b986f2176a0a5ca83011a23ea05bc0b7029616941bb89390b6e077c0ee800f050a06e4108413b8e1e1c2c09d91c101b504ee35586b717f102de09d85bd0b0a165c05b80890b76110c2db89690b461c3438587eb0db61b643c482e909fa21bc2e38df31ce6095449e413b8aaa04ec2d186f90b6a0a446e546f98f1202dc4b486f9041604ec2d1870d0e1621bc36d86d905220ba427e8db92436371237cc969016e02243c486f88aab17041b78969016e022413585a30b2e164c3e0855504160f2c19847c192d202dc04487890f81223671b86791c651fae2de85b70fd521d6543808d11f921ce8f682a48b932a9404689108b8f1c4443a85c70b92171461c45c78e221c3c63b85c718750de61bc883490e307d40e847898276168c391c70d0e160e8628a86d8873b00741c543798d6e226a09dc37902750726387870b1b96377c1ce88710e4504ee05b813b0b7a16e44b4820b01120dbc13985b5039239ec1738330873b1c443878ad7175a17145d541c987420e7405b813b0b7a16e44b4820b039202241b782730e1e1c2c3c488710d4e2f2a438c7110e1e1aac3208bc28f131c3c3858bb10d562eb2391c0371796171457143a1816e04ec2de85b912d2082c0e484a501120dbc13985b50b461c3438583990662372c73d8df309760a9c3c481d2873b02dc09d85bd0b7225a410581c9094a02241b782730b6a052c2d28e891ba639cc25d8331054e0e840e9878f0e46003a1bcc377027616d42de820e839304ec2de85b506ee083c05b813b0b7a16e44b4820b01120dbc13985b503920e7419889451cf5072605b80890b7a0dbc2dc82730b6a168c386870b11420de46e5413b816e02242c9858506de07242db85bb099625a4138813b111a23fc439825510e2105c71f84bb03ba1fac1984871816e07242dd813b10e625a447f82550b6e22341b7808904e216142cb84430b260f04438413b816e07242dd85850112164c265836f12d209c409d81df03ba246a09dc5850b2e02dc04485bb088604ec2db89270b260f2441a413b8b7616dc388870f0e1631c463a8c7302763a2473986ad0b8a2fd40ee8b24924f38bc20b8e729243251c63a487390e63a22198c70f066121d6388870f10e923fe4908e04911b38bc73d84af1cb121be4bc896d1c6d07262d1870d0e1607246ef8379924e1b6a198c86f11fe2b7c2e18ad28393164c2c284cb016e02242d1870d0e160dbc198826b0392082c25d82a706f221cc490895323d61e263c4884f0f2a1f9c43cc2e90db52136388870d1756181c5d743798e1e1c2c5de86a51775082e105824f04ae37e2105c84d1b71072619880b70112164c2c284cb0b4616742d986f90aaa1024105888d03920a9c07088791242254c12781d30f1e1e24403884f0e861e5404c817312aa259414382a106f225ac0e0437986f2164c1bb8003024e04324b5c0b7049e47124b2c59d05d20a0c10b822f037d255649085a30b3a1c44386897d0c6a0a4c10d82331b4212bc6cb49539b8212bc6e449219bde12bc6f34879906a02dc7178dcb1242211a41ac70f106a25aa0e4c88d0b660dbc05b808904d612ec43c8921113625540e449219be6093c6e5420b8662164c2c284cb06ee0dbc160828906de02dc044826b0976254c2d9870f05d20a1410582a11242093c4bf8df312ca37fa490c5930b1a1274387837706e60dbc6e58dc91bb22484787420b86de02dc044826b0976168c2aa84090df216cc2ce87110e1e1c341bb820b12fa18d44c08b4517fe300c6008afb0c0e17147374981816e25cc4c08987872a26168d28794930325fc6dc8d891b9e08cc10e497f849e0ac4697497d8b461674388870d06e6092c4bdc4010c6525e620a84171c4d25ce6e082b11a6d25c647d808b15050cc60a585a3066225be182822a866302dc044836f12de09cc110833092df052c2bc48739c6e12bc73148358e1e21cc900883492db103c72649558e1e176c35686b712a9)) (q (ReplayFast.packedGroup 6 0x2cfc226837d016e0ddc01781e90b5216ac1084b3f889a0df405b8b198b5e491a3e6c44d06fa14bc05b870d0e1639346fc8e1b0be21b6c36c82e909fa1f345918dac8f9b14bc58c87cd045e2cf68fe821c8f9b0074388870d0bd60fa43e68e849633113429781ef03fa2c6259cc7110e1a01ac03685ea83b321e4388870f0e16076259bc64117892cd672c847f1ced2cc65978e670902347a597c47f09163442596c7110e162edc5da864117491e5e1bb837306de1e5c4c28a50965337fc12a8cea96331c947394b1790da074256ac76110de2b52589c415081a334a56ac20b1005261612a8251198d11363878711016e11342d587b58f6a178a4bdc98504351fee388870b0ff521e632287110e1e1c2c5e186411795124671383b31c19113624885930b2e0f042978585089a10ec3aac17f0ea91d1e3208b9c892311342978e1b1c9a38dc73983b30e8e36b42d7887912f60e1c008801b0922346a4bdc70d0e161f445df83d709fa17c436c48798e221c341f482470bd51d1e2978e1b1c6e0ecc3b08df9089a39343a38e85016e1a347318381248d1d1e00e87110e1a167c742874707d217ac1178879071211f423f8e6308ee12944bd87df072525ee3c1869b036521e6386870b0fa2468443c821c8e8f1c3438583870fa22efc1eb84fd0db111363a3844d12911fee4bd87fb168525ee32287110e162d7c3218b62929317cc028840107c51fbe19886450b8d1d56388870b129219145c9864117311d1e2f987110e1a16ac4bd444d889a1d1c2d782cc8e8f0dfc2f986b681c3009c070444d889a14bc3b080b70e8e07a458987ef0eaa37cc0c68b1915a91d562c9859707821c4419885db0eaa190c58b47ef8b26165c1e08e1b1c6e39cc1d987ee96271d1c2c98597078217cc3b0840116252c9e26c8390962714bc388870d0c6616bc5894b198be61c3438583db0db11d1e2c98597078211342c2852f088617cc1bf8761016e009c0bf8b190e8e2c8e2d785a8963318f43f7c401161911362c285970a5e110c2f987610e221c342c983e90c6616bc1e0844d059a2c4c01387ee962702dc0f487ef8c7a1d1e6c48da51b5a363412883308c7b07c40fe8dca8a5f02dc388870b0bde19b2226c7110e1a0fa42f5860306fe0f3402b85f30c6616bc166844d00d618f2226c5930b2e0f04044817f0e221c3458b8b1b11c21134297884b07ee1fbc3a34b0983fa39da583c5ef0cd51c962d58724960700bc0f64b0186ae064a57fc4ef09ce0e9a57ecccd199e166a57cc51908f12bd63ec839095e70ec42f34af1850e0a1417482a7231d2bbe20683d495db103444f4ae98ad610ea572cd431a820dea571c4ed024d2b7e1f8838b15bb0f5c23e84fd08f12b6e910821c95a30a841434acb894a1ef623e84768f770bbc28287bd0f752b062d985a8955b146423d4995845e2652553c38110a52a961c08142826b1c7c3b48134953f16e41d54a178dc21b6c29c8a16953b1ae42e74a9ba442086a54cc46114752a2623f8f16950f0a741804a83800247248d64a5f8b6e297a538d24d0a0929a6257839294cb116c1d54a5f840607a2431c863033d294e16e820e949f00848d74a4d8036122c8d649b393661fb2525c3d50c121932524c729105d28f62648167075a116451e45d78bae19ba520c0170e3528f61d6847b077e277251bc71b13aa2efc41c4087802e004c7844083810e00140414a3588f211dc25f89dc944b1b7c36d8a1986aa1512193c6e10db20c9c3784a17865a1bc2504c2db0d8d280621183bd075527a623e89e793420e2a4f1c49708f120e61d8883893bf13f4252847a93bb142c288859a93b7006478849d98dbe1bc41b486fe93af421c1278ec893ab26841c349d382d205324e8c0130e3d273e33c85cc9397053c0d1816b0b352726363818086f30de43cd49c38562074a4d9c729043525ae0f8896a9363095410d49ad802a487a4d5c4fd07b126a612781d2934f463410d49a589d61b1a4d1d1f3043526868e48000933f13f41eb499b849e086a4ccc3b7072526560f781c09323103c8e883d4931f045c00980f981f2489438f498d80261c9a180c2f5050d0bde17b83009317118c062430186020dea421c8430d7e1ba24c4c35303292606009921e92ff0fc400b838692fb08cc4b64979802e3d7241cc839075525b60fe896b802a06ba4b4c4a50812048a4b2c71b000246843bd8955843a06cc4a9c2e9102d251e13381e8928b07b40f5824d03de47ec10d493f857e07b2430c2bf0511215615f8358909f086c41fc1ef049a07a241cc40907a920ae18382868eb3103c3ac8392903f1c5c8d28392902b0df440a481785160a1a40ac02d10a5204e2078394901b19ec403c6a30f8d1ffe32387fe8eab1d8440646cb8e0a1b2a2a3c5470ea9200e05b92088faf24fc01b427f8a5209fa159c70505651f2e3b087d68f0f02dc3c34639833618e237bc2dd24a91b0e38386c28d831c1c3604161833605820afc19b02bd058e0cd81628deb1c0c37a419f8e061bda060c19f018119fe384867e823b067408e46e98e0a1ba2375c7050dd519ee384867a8f531f2c3d447bd9026200a393c7bd0e4d1d6e3de875a8ea71ef43a9473d8f7a1cf23b5c8070ed51cee403873a8fe320e43f847a590721e923f7c8550fdd1ee642a87b890032184400476990561da23a8c82b0ea1) (q (ReplayFast.packedGroup 6 0x1dd690c83d48eb346941c844cd816e1c44385926481ff46645c882930b82052438785970b26163420383c101fe133470f83f100d230cc3558e8a899b165c2c68149080e164c2e083c10ec21d6207fc2931722165c2c68149080e164c2e083c123321d8426680ff0eb30b9c2e3c68b0bd90b9e0a487110e1e1c341b98c31186a30cc248869f0b8a2d2c1738bd081ff0e042c985970b820f043b081490e221c3c1b98e3b1c3e0fc46188c3309221d642e28b4b19d62c34125804b01c203fa266c5930b2e17041e08761029216342c2837309321fbc71d8e1f07e2224c2488c2f0eb230b45a584cd19d62cc4125802500964812248c7110e1a30c43038c3485cf0b9c5864291852222621d0c60b04350a4e24885970742161405b8293070216a42fb843b16a21dd4252847b0dae146414481cd0b8e38dc6e982bf0f65171e3b083b106de076413681d50bb620c42e34491874212423bac3a10b2e161405b8293070216a42fb843b16a21c4438785930eea323463b84d323d21fac1db8e368fd71c3c38880370ec20dbc0ec8b9504d91dd61d080b705260e042d485f702920edc446429387422d441d881490e221c3c38685970b26161426588990bee10ec1498c8d1926253c63986411cfe18143ba42938b2e161421d82930fd52266386870b0b1a161459f48318d6247a23bac5850742164c2658b51029202dc388870f0b2e1634203889918ca31742d488310bee2232149c14905261dd4715868f1c7d1dd6388870f0eea47c234bc02f07590e8643c869723e22e4434b837d16a20ec405b87110e1e165c2c985850cf20e8401b844100520eb45c78b631702133c7358b95857e1acc6034b8187622d445c8869706fa2e042cb8585074211040148b8f16c602dc1d686790d1e1c4438785930b1a161426788550a3a2e546c24b638cf21c44387836f04da2f0c5cc825116c52e666e4868d1bb12e562808c9897031a5c8c94879816e0df41564697816e0df493791bb17220df45a883b1016e1c44387870d0e16165c2c2837706e60dbc43c8e8b0b5217dc74486790742328422086990d2e00a45ef8c85075a132423a8d510dba0a0c1838c0703222b0c076927313c121e63458e510d1602dc1be926f17222d441d88b81172a21e45cb8b9903de0ec45a880b706fa49bc5c88b81172a21e42d485f71d0a19e42e5881923ba0f541f88e1e973302dc1bb836f0bb61acc358889b106a0e9426481e905812e5e2e087f70b8d21e605b87110e16102443c83ab075e00a4017820b8416339a5cac5c10e221c3c3868bc917860cc430286070fee10244d94b81816e0df4937824d046a0eac2d484090bee2e045ca821b0466003c0108db0972b1e544138a031d092e460a4820c971f02dc9374b8d8d4a1bd25c5c0b70e221c2c5c4c5f70cd92e0e3528e8a9703165c2c28661014611025bac7110e1a2e025b1d1f71bdd2d4e05b926f1c092d462e180370d4a2d4401b86a502921c4438685970b1a101c2f68e8b0d22319a349c693190d2d460a48e828fef02dc1bb87f7075512f625e8d68874302dc5b181d885cf06d4125414985ce0e840a48b511c8e0eec706414985ce1d840a48b7516a52de6386870b16f12dfe0f981ce96a72d4459a4b07857e042a0a4cb53160e10240a4824d0e1a1c2c2f88b798db21b6c27e82e924352dd61dd8de2960f0b9c1d88149016e2c1c5b1c85307552d4e5a8817f05cd2d4617383b1016e1c4438785ab0bc5113614781b085cf0b9c2268b3596a239da226c0b70e221c3c2cb85930b56178c1e1844d07d21c3c38880b70b5617940a48b53166a07543d382350e1a2d8c6f18d93002a2dd44a24b638e1e1c4405b85ab0bca2cd43d381ef0e1a2d8c5bac22f0be218d25b1c149049a1e5c00b821b070e2d768e487928f2f363438ec0170e3911363878711016e16ac2f2814916a62cd40ea87a7046a07bc38685eb045e2d743cb91a70292093410d87930ef6467c2264b5d816e37fc70f8db1003a25125a9c7110e1a17d45a985ab048218d25a9c2e71cee0b9c5a8c68b1cf52d3e5988e1f165f2cbc70884831a092d361c08b22969310244234b4788820eaa584d21710352c1e05b87110e162c1a173cb470b820b9a499cd2f057e4832173c5f10292093405b870d0e161b6c36c82e909fa2c243b08e0524361024499823505ce0eaa584c70b0e1a17c436c86db074216342c28b390d161c2c38685f10db60ba40a4824d016e0e045918db10ec237fc10f8e1f0f361e4c2a4877b16112d1e1d0919896870a9c5a0c28b05092cfe36d86d916730c1c28e49b393660f5259ac149016e1c44385836f04da09ac2f784370cd52c26388870d003a0e1c1f48b090bd608bc0d747eb8fd6389a499c3a11caa02dc388870b08122c1c8f447ef8d161a3473543a18be61fbc1d0485386de00a4017827287433a2c2f983a0829305242f988531d160e86386870b0d1e0e847334853829217cc3f7c68b0e1a1c2c34686d90a2a39aa3e6c1f303a11e5e3458e22817b164c2c680bc8e4b095c0e74149829214be2fa8241009e08a2226c68b1b690526226852f0b2e164c2c6858506ee1f3459f8b411266082439283cb0932052422087970fde2cb459a8e1482931134385870d0be21b6c36c858d0b0a24cc28e8149009a0df401480ad1672214a499cb410be20a444994b418be2) (ReplayFast.packedGroup 6 0x3842f183b1004a009c0f7870b09222e24295455386ee0dcc1b78d2b131e3c3a295c5970b0a10ec3e587fb09b7374c6a487b3027a0ac474444918b2e161410d879523122e2c21d87fb08db073c6e9444d889a102c01b80b70e221c3c1bb8027005203fc10485e51b49113601b80b70e221c3c38683770816009c01480ff0412179431e8acf0f462b32208c0152365102e001800906ba0f764468080863300dc43c4309984604ac5234037806e253a05ec23312c900de01b859f0e161c3436d4037806e084c18480bc85a30b041ee40d785820a2201bc59f0e221c2c05b80370cda0934335840916f2035a166c2e718c9035e06b80210599035e6f185970e4616340a4840701ae37d42cf87110e1602dc01b866d0cd6164c166883710920b442058607138a245c01f803d09220c6458f440b8e16167c05b8711006e19ac33688490b2e1c8c2c68149080e1c342c989c7123200fc01e849116420c662ec83ca85a30dcc0a4824b11d625d401f803d0f2d0b3605e804d059a168400742cd8b3e1c4438580b7006e19b433587230b2e161411a80a90879035e0a48df507e2378a05ec70b0e1a167c36d82e90db213f438880b7006e19b4126866b08121c8c2c6858506ee0dcc1b781cd0a3a1d846ae8a510f6e064c665921112650286388870d0e8100de01b8593014217642cb83ca81431c8c8cc803703de1c8c0a485970b1a0dcc16685ad080e2e443b0824b017a028400480030632020205ec3730292092c387870d1d0a36b470d8df907e208cc5ad841116b1028616685ad06e605243b0824b1722165c391858d080e00dc0f780b715c20fc406b83ab081202846d880bd233e0f548ee878281430fc42d683730292092c2cb87230b1a101c1e885970e461614220858d0292101c03485ad06e6092c01b870d06de012c168864305ce181c8c8826d015602840ea8aab01022fc441b86ad0216271c0768d5081af01a4388870d0b2e161421d873701ae2d842058b9c85a3165c391858d0292101c2d685a10e221c341bb837305a2319c4398b948823007434f869d08d90f46387870d0fde2d6a166c2cd16690b9e387870d18d6181c5ac42d18e221c3c3868c6718ca1a7c5ed42cda346165c391858d059a493c0a4876105a21a2c7118e8307e20eec17342d182921c447408e1f0cf20fc41dd8c30859b0b3401b420d8032113205ec1491d0208cc6ff4037972200dc4a783f115c100de8d1803700c608343218b910cf202f434c87230e1e1c342cb858508220f446278ba1164231ac220839701560b4462f8aab0d56136c2a983470d82210494f86f488231c44387818123462e44208820d8e1a1c4401b80bd18f21a645c8820d0e221c341e88c670e1a1c3c3888ca100c61c8c0a485b10bda06043558397191d0f46391888c806f02f434c8b91041a468c39181490e221c3c2cb858d080e253c2d8818107a200dc2e38c65189a0e5c62d86ab0d223a2a1e8c3b10c0e18142cb87230b1a052420380690c8626cc2cf870d0e161b6427e83d10fc647243b08de3052a3632208c679166902f60a4820d017a16c2205c23316ad0a5600e8386817b165c391858d0292101c4a78699172208348d185c10d2623dc2cb87230b1a0524203841508161044322840906ee0dcc1b780bd24fe36c41f88b98817b165c391858d0292101c38880bd052a2c7c59583f10e6102f601b85970e4616340a484070e221c3c05e83f1170502f62cf80b70e1a1c2c2cb85930b1a161457e8029024602f436c429582921c442cb85930b1a16141b9829518a62cb41f8860b15fa2d9c0f8824b04be36f214ac7110e1e1c04295873107e231945ca82d109be32cc14a46938c8a102405b87110e1e1c340318b370c82214c6508c6702460fc41e78e1f193602f434948f78c8223da4a7c72323311a665c8820d02921c8c8d1859f0e1a1c2c1b9876104961b6436d84fd05d22d7c3228b61173a08cc5b982190f361e4c8ee877b129e383400e81b30d3239424a7c37302921d84125872316c22e741198b73081a0f5c302894f1c752e763b08deb081a24e25b0cd9d081a365a5afc20d06e605243b0824b0e46165c2c2843b17221c44386858d16be2d8463c8609080e313a5afc20d06e605243b0824b0e46165c2c2843b1722468c2c68b5f0c162e725afc20d06e605243b0824b0e46165c2c2843b1722468c388858d16be18145cec4070e6d2dce388870d00c619045b94b81803a0ec41c447b1805e07aa106c149041a165c391858d249e16b48d187110e1e2e747288e470cf22e043d8860b0d221a645b881bb17bd1ec67238e510e221c3c38687b119412e06388870f23562e025cec5ad23462cd45ce85c787e2387c39185c6973b19e401b85970e46163492787110e1e2e045c1cc6517062e66388870f23552e56388870f18ca1a746294b818e221c3c3868c67164217146354b7587d2020a3afc1490ebe39ba5b1ce83046636d259bc0630e221c3459b8bae96a300dc30280628e471c8c8f74b4ba52e03ea59fc1f102791c8e2cf872286f30de404c4b3180ba08aa594c05d04592c36125807c929f24e43b081490e221c3c38683730496365c1198b730d222dc23f5c5970b0a11040a48ce30cf21fac67548938fd62ca2446c5970b1a052420346e58dca0c52418c40f0ee91fbe3488b588fd71c443878b7518ed)))) (q (q (ReplayFast.packedGroup 6 0x26c0e681c7006e03fc3b085970b0a0dbc21d826d10d602a46f9875f0679029604d81c70ec2466401b85970b0a10f426680db01c2029449c8ad5199502963b081c706de09ac01b81490e221c34052880317562ebc7198607092103868cc8b1310de339a06dc7610136071c1b7826b0b2e161421e803701fe46640a48df31cde1ebc0c6884d027502ee04d81cd00a6018c010800f154a169c44c409b806e1c4405b870f01b6178c2cb8585017610f42c9809b01520084025836481b702ec01b80ff1b9600dc07f85970b0a10ec21e8063016e099c0f691991c5e10241bb837306de036c1ea87e5234a0afc23640db829239bc4ab9198817700dc07f80bb1b96036c070413b9ce605247378df306de337c138825509b503860a4803701fe39bc8cc85970b26163420383c11c2a0fc40bf8c2a81b700dc07f8e2f23321c4438587af081e0ebc1338cde817700dc05b87110e1e1ed2054c0370e2202dc38785550bc9026e01b809a80c700dc0a4837706e60dbc004800300c602a405d876101fe29446f980270f4e0d7412583dc817702a40178029198e165c062858506de00b40ca8037016e1c4438783770582377c05d83a5073e178c3fb8dcb05262e5c2ed889b0d5a172205dc0a9005e377c1bb836f005a0b040148cc700c60dcc5289199006e02dc388870f01761794070839b027610540e48dd2817702a40178ddf06ee0dbc01682c10052331c8cc80370e221c2c107876f02761e1c20a83af1ba502a60319199006e052405b87110e1e1c2c2cb858d015217942f180bb005a00a41cd839f06ba1e1c20383af01b633bc7418e890bda095c20a8b9a81b70ddc1b781c705821c4438583af0b0a065409d84bb11fa352467382b101b625c205dc0370e2202dc38780a90bc60ec42f281ef00c61d8449c80bb004a34bc70280f1896e0ac409e40bb80c624e43b0870f0e2202dc01b80a90bca071c2cb8585087a1e1c66580bb15a902a6031803701521d8407f8df28153071c03191990b2e164c2c2837706de00b40149049032a031410780a907360e7c16081b901e232ec67781f50562295457d80ef12b903c607881f5046b2984592808d11cd03c61bb836f038e0b042c99049046a03c435a8d5081e303cc07881f5126d08d6388870f01b62fdc57b85c517f1036e06d870f082a21d43558e051d1207262fd893c83730ddc1b781c7058216140ca870f06e6337c5728e7b02760ac406d814b0d5621d2054c377038e083c2cb8029018a00b4031800b233200dc05b836f058202a41d28b3505262e5c2ed889b0b5206e47028cef0bf6105474441b98b0a0dbc0ca870f05621ab42e48cba81530ddc0e3820f005216141b7802d032a018c0058037016e165c1d38441015248b46f940a986ee0dbc0e382c1006e0a4c41a81b91136354407981f514b1018e01b87110e160ddc1b78213081602a401682350052018c05283af0ede0e94953820f058203841278cdf037233ba070cdcb0372377a031c0a9042608d42058063045e4664388870b06ee086c3cd8549089a14ac6e5820f01c20cc41cd83af0392374a295c1491b9e00dc05b87110e1e178c1d8897f1b791136031822f04361e548c4844d24522cd2226c063045e086c3ca9189006e02dc388870f0aa502a6205821306de1134295826d015213322a9c5e503de073a295c44d004a102c031822f016e1c443858b89067911b657281df1cf50cf62369199006e03fc19e80b70e221c3c386870b0b2e161421d84db031a1f2c2f183b107221f6c8d08bbf043a0f6417484fd0db9136e388870d09222eba236c03701fe466405b87110e1e1c2c20483af0f5e17942f181ef076211b46e087cb248111b620684da867b0524388870b1cde38cc19e8409075e174a19ec0370e2202dc0a48dcf04261c2c4018b89067911362058063045e46641098037029202dc388870f0b2e16141b7826b087a02ec052821b0f2a1e6c8d2918923ba11342f285e303de0ec42368b37162612441c88e32892326cc3028baa889b00dc07f9199029239bc3d7895707a9102e10983730292018c125822f233200dc01780270f4e03fc7178cdf1cde103c205824d12ae26ca205c03701fe165c2c983c90b0a10f405d87551ce5082e0a48b6281c30cc41cf88a0814b084c4c2820a80c7102c0528003006e02dc388870f0b2616140138029004a03fc24881c1038a07bc070844d0bc60ec426981490e1e1c341bb836f058214ac3eb85c70aa6373c30380630d4a324a2e3c37706de0b043eb81490e1a38cc4b986071805154e8e1813c8a5738fc1c982a10fc226346914491806e02dc388870f06ee1d7c10485e4889b0ddc1b78027004a129416080290006466401b85970b0a0704070844d092214ac21d87cb0f66094447e8dde8a57113401480370e2202dc38780090006070407085e3004a1294396870b075e027c2a94491806e1c4438584bb1bbe38fc4018409075e47a2226c0250052129439680370e2202dc38780090006070407085e3013a154a052c003001200dc05b87110e1e11340e081c503de102c0138029004a03842f18491049a029404e821b0f2a462429584a50e5a154e23b8121010114ae2c9837720921c3c38585850a56134c5358b6b16d225dc5a280ed0d5a3542295c2a703960a842a94491881600a401b8711016e1c3c001844d0382) (ReplayFast.packedGroup 6 0x299451d47418b7a00bc205812309d20f2a39ec0270b76251a39bc5b70bcd1cc62fc843107c51cb63a987d48e4711742af84428e230084200824701011c3e0f5835105aa00da386c6f10afe14e437f86e08e170f2c1d647018c020d441a48b288def28ec33546ed8c0217b42ba83ab0246165e2ae85968d6f15a458046af849a08a234cc5fb04511a4e2dc866e8ca70eec1c34645804a190e23d847909ce134a205c02f081518f601385bb04ce07b2305c2030b6e070400181ea8c1300bc09145ed80ba0f8a2edc73d0fa917661da8386808b022c02245d38b7a2c0a2e4c1170091112e22585ce8b8f157c2b2847a8b4f0ecc1c4459b8a2a11ea191c22d064608a22cbc4e902cd164e20a83d88b1b16f401781e9045a1616114834905ae14aa083c353020e15a40ca4555882a154e1ec923d013114de3008b308a570c8c05b44db89160e22266c02708d912f60d081a5160d12ee0d081a306060532249c1a7034211b2248c023034606947a0446d84be02b211ac4810715052e0d3891d0342236404888f508c203b40a580eb0b2a0dd42cc836d058207540f081e3046a048c02183c3121911860d381a1034a273445b808d1295113622d868688971f7c40c440b8b7a0eaa1f9c5a30b3a18ec31a84610d0d0fb62b4818e87bb03ec1ca875b0fc10f46273839b8aca02ea1c7c51507c90dee1f883d486ef46248d283930d5e0742197c32f02e103f627380fc85cb0ca493a42a385ca0a8a1b9c5330d7e1baa1b7c0b5016215a4083835300a606421b2c1f50b9e2c240e8435d8c32194c34243318c46175451d431d8dda047218cc95b15d6033450342f78a2a11e2173c5b30d0219ba166c5370a7a11e2149c0c500fd0a462c4816f092e03a407282df2091082e9079295013225a407d41d98be249a201bc03724a9073601b8a3c839300dc4e5419d806e28d20c6c03713b905fe01b82f682cf00dc2254149806e1bda09dc037111102ee01b859a816f00dc1bd405f93420e2201bc05f0bfa0dfc01b86b6815312941c740a587d2028620483e281370c2455f4069825a28ca031c01d00c30c741c4405f80be46645c8809b06fa0524387837300c2223403480a106ba0084125806307e217b41ee8d331b26378c26482330d622da2031cb9100c2223404d837d06ba0dcc0a480210496018c1058068814301848cc858d0b0a007c01080a90a3a028405285930b1a126c5a78e671afa140462840a58b26163424d870f0e1a0ddc1b98b2f054a315c09d8c54814316342c280a90a3a01840108b9101360df48cc8037029202dc1b984bd014a1404050926f049502a60bf806080c71c4438782cc80c3026c1be8063001e012c04d803710f2018c04d837d001e0d9444680a9172202dc2cb858506de110413880bb039a01840b380690c8619045cd8605166d02ee40a809a80c302dc054836f06ca09c4446806302920dcc0e680bb049601840b3c93f1ba501861b7858504e2165c2208b9100d207641498061066102ee2c6809b016e02a42cb85850882059c28e836f06ca09c45c8888d00d2466405081c9233a14041cd81d8815302ec44680a88177017c5c8919907e234ca054c05f01760d9418c8d491a5e46642cb858506de012c65d844104e2105412a8b9a80bf2e4404d837d02921c44387870d06e602a4148819d19420d743048b770496008405d80a9033a1c3c386818d1592026c1be835d17220a443888ca10c122ddc01b887906de012c02f82e704e22494673808b1791067607580a905222e442c9837720920f440ce809b06fa1c3c054871105222e44302835d06e605243058b71049600848cc83f307da2d440318701022e046c2058ac30ab60d1c4088865033e003c02582e68817026c1be80eb05222e448cc83f100c616141b78191024a34121e8c7110e1e1c344f0860513c90a462cb858d0292101c14842e78c7e02a404d837d006e02dc2cb858506de11040ec926f04e10a468cc8b9100d202a4388870f18ca1c34635860705220d9401b809b10f20b9c8d186410c8626ca173c7110e1e3194034836f1bf219e43218df3173e1e9c13642918b2e16340a4840701522e440a487110e1e0dcc63282e706ca092a054c0a905221d841ee85970b1a0524203820b8d4a026c1be803716a63a2c010814906e6092c10583d087bb2e4435285ec85230a4405d43a5947e2aa40958c1687371a94735436581360df41aec037171d0a4618c8290867b27b4536812f14cd0c6618c809a852302a414886a51d110a4602681cd00960dbc02782710b2e1614220804d031a02a45c8919902920a44117849305261d2c198817500c2357432184da86631fac66387a719bd0a4e8cc87110e1a191420a8641178a1a44675429186de09c42cb858508822e440a4858d0ff60a4c203829085270dbc13885970b0a11045c8884d0c86224a148c64516761c44322874683930dbc13885970b0a11045c89199197e35746bc841504aa21343fd41b9811a022c4d9418d81d616141b781950322014c05d817f803e00841bb8373054a20aa09dc69f17b103fe299816281c300c439340db82c2212c39787728177026c1be8063001d02a62cb858d02922e44203806996a201a2050c7110e1a02845aa8b6f0c0a2db2050c22f0e221c348ca80a0814b052472f83f11c21026e04d80a50bee0a42052c0a50176)) (q (ReplayFast.packedGroup 6 0x5ee0d182a3145a0684548859902ee307c34286e906120c7c299863f034a26d44928c2109ca0b4c49981a7120e065c0bd84530ab6067c43288671022248422482771836196c5c3417b8b321a140d3890703422a440cb82ed0cae2e1c60d82770ab2112418a417990861b0a0bbc1a5054626d44928c211266068c51681a7120e0684548819706e2163c493828105a60c7c0bb817b02f20d9c3a6884a82ef0c7c29984550502139416983150afa05dc13d884a92670a8c0d08a9103460dc42c78705124f1bc418449258b2a0dd4363490f83420cd432f8a8485470684487812b034e236c45b82a3007a298a151c1a1121e04ac45b82a3058e0b4c5428abd0cbf165450442a3921e04ac0d081a305460cdc19a833b14ea2a14229861383aa1ba4309865f0dbd184e1b686128dd30dc42c786f08c2709b42eec5ff0dbd0bb62cc86590d090a8e487812b034e068446d81a30b320a8c13c827705020cf453a8abb06ba1a1432c86e08547243c09581a70342236c45b8595007e2a8c17682a315790bb6487812b034222dc0d388db032e1774188803f1546247455d89270c26248442e83710b1e1bc44878311025606840d1837111b22afc15986e90d3e181c540833d036a092c10982ec923b16642ef8a3a8bbb068438487071576177455e49198bfa16a2487c1a306e2163c48786f1148d245e31f86fe921f1b8c36e86e30b0e0db437f88fd8bee1b7a47bc1a103462a540968a3080d306840d1806891d7069c0d088d308aa112454986571519239e0d081a3034a24bc096894091cb29140958abc91b304ac2998abe916f06840d181a5129a04ac49a45dd8b32177451d406980d22a5a450c3710346069c586489b8a7605c2197c53b065d0bce179828691330f2c232845f0bd5224e17882868e1721cc385488d84be07a2444c2550c9921e600e83f88bdb18042f648758616165c54f4553882a095c2a94873875a1164091486fa3ea0872435c5f10dc10de61bc821e88af0f9422b83e690a70a741434851877607f44b685cd109b20243be45d9802e1762424c415230121062fe832687a3115c166847b07a211e241bc5f907cd1e063a88780906b00a40574815834e068c1b885990b1e101c401c0830fee092a3fdc26d01591fde0d381a3004201fa3ebc8e5007e259a3dbc58f0b32161c2ca8afd07960eec02f4735834e06841b680b3015e009c13647198216043c01684ca8c731a3c676452d804a02ba236c4af0962353a1b0c3b71cad0c760d381a1062f00a421680ae859f07bc0e78d5683ef07c438e417d876a358a0b1c01f00fd057e1da805e823b06840d2873482330ed46f241019b8625ac6cc40d1834e06840d180ad0166000c38c40cb804e02b2039c5950b0e16642c78afd0902336202fc595034e068c2c781a5003e017c46188af00e603343db4073834e017c0d288af0346230c00f802100060014008837506e20db46558d031446032c0af80730232242c29684e102c6069c0d288af0346230c0cb80d10fee0b3c0fb8317023a2144080416386be0d8418e816282bf069c0d088d50346230c0a7890f025a33ca08cc00306ea007c1b8836d0042288c008800500be340c0af81f11e1e07bc0fe8d130b6e07a412681f7034e068446a81a5115e04640658cab0346230c0cb8073121614b438d87f723420c5c0d581630e560d9c0be8339196a085c2368cfe8197069c0d088d5034a22bc086890d01de33c202fc01f0196017c01e837106ea00841b68a231a060044068415f86e20dd41b68a2301a3069c0d1800113aa1dec1f487d7035d017e00f80cb0022068c0d2893100be14b4065815f034a06844a181a3126204b409589af034a26ec0d08943034624c436a86d3138226fc2ad83470c721db4395929f10b61bd434580d080bf017c681415f8342068c002801f019633cc0a78519000a068c0d0801f019633cc0a6814f034a24c468185950b1e343c24d89b90a5a11fc0af872b10b6034636989bf063e1ba2065c0cb0042007c0d281a3126216542c787fb01a2128c4dc47fb86ea0dc40d282a513251fde000877b034e068c4ea81b30fdf0fa43ebc22f0105033e2ca85870b7a134a065c01f0042000c0d081a50196045c01e8d31021a042c15384bd094a045c698859506ea068c2c78dbb041204f45068e07019a132424d8b108197004400280030042032c0d381a30e4e00044ea87d50ef60fa41c48083019e08bc0d940cb86ea069c0d081a3034a045c01e8d270216032c4f98a0d0412075405687eb1439032e0d281a1022e349c085803d06ea069c06587d715ce29fc10481d5015a2dec3f5c08b19811f5e0d281a102160dd40d184bd050608240a68b0514b204ac6a947cba3921dec1c480cf0361018606680cb00c101ce2ca858f00e51ede251890a8e731ce438b47b585ea1b6a3d9c2d903d51ebe16e82d503d51e9e245875387761ae41c487530b9d02d60109250816702cc00480b48f47370c1588d388f2f0a1419082888f0f16ac5604773881e227a3b7c41723cd135614084550635134626a858109a10626045834303111d8616b81d5041d15be2b781948ebf1d841449249069a064c263875e8ec30d4c08381930ebf158c23d475b89de139c1d64245848a02da121c243016d1d561aa85670dfd1d4e2a488188e97015c21683e28e8f17dc33746898d12) (q (ReplayFast.packedGroup 6 0x36e06381a1034605441518d5b01fe35cc13d8d67037232f40258d5b037232f40d381a101b60f5c3f287ed234a4624394821b049a05dc05682590052009c6928d631aae0e441ca804101e6074206dcd5b023606e465685510c2a184429280da8237208441191dd0e520f540bb821a81b7065c0d181a508aa212c3a2872f0e9e1f1c0c1818702360d7c19c80db125d09ee17681a1034605440638d730546356c07f831700ce357c00b84490aa213541e68089063a358c2ec87d1101e1854308831b109609ec4024449818e06840d181511ae60a8c18b8d5f05da019c6ad80ff0b2a16642248cbd063a358c0be83c30bb228e43e8880f0c2a184429980db0622304a224c01708910c5e0d081a302a2031c1518d5b01fe069c0d081a300a201f400883a1062e135665e844981162a6a1d0cd5f0b2a16640be83438786017a18dc5250a0d0bb606381a10346054415180ff1ab6069c0d183710106092c3fb804b00a232f40dc8d668547163c1b886f10bb906263478d8081ff163c1b886f101fd05ee207824f136503fe0bd82a30622062407f81a1034605440638d73034e166447e8d770dbe17f42ff8d671ab60bb41a18605068a32f4025873508122ba418d89b2868b105412a89b28687161c0d381a10b322afc46e852701b6022420a8441156d0bb618881a703420db43038215157e237453d852701b6022413842a386e2163c37888fd02f606845488527034e234c0c480ff034605440638d731aee05e42fe85ff0d9a359c6ad8a97063e181430391df082a036a0bbc24d034e0684204817681ff06840d18151018e35cc15183430de603fc12682ed156619a46bb84d50dc6193c36f882d105e17f42ff91dd0e52359c6ad83a107a903fe1a182a303420dc42c7844901fe0d140d086570dd22ada224c3430546031c0d081a302a2161c0d385990d0a2acc26a86e30dbe17f457484410052112226acd731aee069c37981a30c922094922860d0fde183a1a1c2a3018e06840d181510dc21b742fe86e30685112602580ac8687359c6b9834306cf0fc46af434387aa48dc3f142a3818e06840d181510b320db4204834306ce096c37086851aee17fc563864714ee0a8c13843678812069c0d0836705da02cc65e86e911ba023c53d4177816605da1b3c58f06e206841a2c6f115890d0e20480c70342068c0a886e301fe35dc36f85fd0bfe359c20a8cbd0547012c39a417b818e06840d18151034e166445c82a313f61a1437486dd05da195c0bd42a38342068c0a880c71ae60a8c6bb86e913fe181430389f513da1b7436f85fd0bfe359c6ad80670686102420a873519790d0e2c381a70342068c2cc89f713662ba4220831b849a00a405642a38346068407f86e913fd05ee4f780b313ee05de0478cbc81ff1b8c47e40c7868618fc0bd81a302ee031c09881a7034204bc45c80ff13f61154384819706e2163c18d834509aa20ec1518810868b05dc0638131025e068c0d080ff13f617040d181a10b2a0dd436489fd0b860d144f942a38a4a0a8a1a2c5950b320f2a1a1c58706da1bfc0c4431b834606840d2892909ca24944fe417b82ee068c0d0858706da153c22986ff034605dc063812f026206841b8858f02f60c4c151c6f113fd05ee0638177026204bc0d081a30a9e114c2a689f70cd227bc19b863f034a24a42a589f9124a27f416981a7117203fc4fd8455050216540cb859924b217042e189f3072e0f2207fc177018e04c409781a10346069c45c81a5125203fc01f89f281ff06840d181a711720694494891d007a27aa063c177034e06840cb81a306e216642c788e702f627c446980ff124a23dc16980c70ae611542248a93151a1a14151865b0de218fc2298a6f00d20d1413b831f10c5031e0c4858706da1bfc07f817711ce249447b84e50342068c0bd89f10a4e065c18d857d04f6069c4698343151a031c1768a6f04ee023c06040c7834205ec0bb88e7034e234c2ca8599018d0d0e0bb88e7034205ec0d388d30b2a166415180c7818e00fc1e58a8a863705dc0d0817b0a9a2a3419f865d02f10c260d0839708562a2c2e18e4482f30dc42c786f10dbd031e2e0817b03422a4c0bb88e7124a23dc27282d3034627c429381a711a618fc37484d500d220ec419831f0e561afc0bc82b30d3e181c53e80c706790a8e2cc86570d0903fe0d0817b06e2163c38282a2818f06840d189f1063e069c469837506e203fc063803d054a06d452b42a38de22a5a12dc5f70dc105ee0bd81898dd21b720bdc17b034e068c0bb812d118215442ca83750342065c2cc8189145e1a1417686570dd2286c51580b3061201a413b808b089233843828ced0d8e33a447b86bb0d7a1b920c4c17b02ee16541ba82a3067e062436388f6831318fc0d381a3025a230450d808b08aa0a04384855111ce065c272830910221f143d6883b0e9e096c18d81890b8a03b40e8803310d90cfe2c3836d0dfd0a8e0bb858706da1bfc0d381a3025a23042a888e70c7e19a4515808d06120a8c49288f685471394151430983460dc42c785250de228ca151c1a70346230422a82810e1216540cb859910221f1441d87f50636106c2e085c3071a0f24513417b834e068c0bb812d1182239c0d0834706860cfc2298a1b144200f43098a0a82ef06840d182a3152205dc60f817b068e0d0c22982ed170d) (ReplayFast.packedGroup 6 0x27dc1cb89f88137031c0bc806100d204bc098808f0676153c07f81a1034a068c49484e50e0e065c3e2929f1719023e0d181a7034222e4227845513ea18944fd4069834e068c0308179011e04b446088e7018e026c292852300d228a430d803d1416068c43d81a7118200fc0eb8a5b144d075e0d381a3118216542cc803f0796289a04dc1a7034601840bc808f025a23040eb8a2f10f6154407f88e709ca1c1c06386030b2a0dd40cb8599007a0a8c50585c10b86289c2f8809a83af068c0308179011e04b447381d71416069c0d188c10b2a166401f8a270bbe0f2a0ebc17900c204b40d181a7118200f4473408f8342023c52b806102f2239c0d081a7007a234a047c1d700c206840d189f10a4e22040d388d301fe05e447384e50e0e031c301819703b6023c2e0827705462a4a047c1a1034e234c2ca81970b320b1c549868704f618fc4758659151a1f1453787f5011e106c01f838d05650b1e3018587032e0db406dc91701b5076e0d0817900c2239c07f80c70b0e0db427f854d0a962a3454781db04f62a4c37f81a1034e234c2ca8599061200fc159c3c9151509ee2cc86570d0d09de2e881d883b70684440858706da058437f40ff82f2018407f812f034204b44928a9481ff01840bc89250342068c47b813113f901860d281a300c224d40d388cb007a284c01f8a3910fa031c2ca83750b3217c452d809b8792083c10885bd164501860bc82ef025606840d388db116e03fc13b8061018e180c0ed88d901360acc01f8aa310b21a8c19b8a75066a2a1401e8a630ec217042ef878504f5076e0bc82ef116e04ac07f827700c2243c0ed84e50342068c19d8453066e29d419a8a8505d6069c46d8311018e180c2c381970b320b1c13d8455062e0cf43188aa90a620c6c41d874d0fe6204406083f7082602241e68ab10cd2110218dc1a70342236c22a858706da245c070431788aa08dc24688330cfe00f42e0876114c50b1e2c3836d062d09de0d381a102f20bbc09580c703461c24382827b157e1894313808281ff069c0d0817905de04ac46d828104f6031c0d18279067a188c30c827714ea22143c480ff0b5101860bc82ef116e0184272892503b501860d0817905de04ac45b8061058e0b4c542865f03b5075e43580c680c3069c0d0817905de04ac46d8311116e031c3018595032e068c2cc8713124228543d287f10d46217492d803f15460c7c01e831b00c20c5446c8531074a189413d83cb0b820b3a030c17905de04ac0d08aa30622031c301857106ce19ec13d80610dd6026a030c1a102f20bbc0958311116e031c30181a30c4e189419e8aa90472075c1fc887900c10d9e2b88089034205e4177812b110a031c30185870b3218fc20c8ab10882110c1e685f307321b7c0c183f715510c6e0cb82ef0622285418f81a7034205e4095831b11b50c7e0d381a102f20bbc09588db0622031c30181a3089e11541d2827b0c4a0dcc04d431b8e261cbc06043178cb21bfa177c0c70be2069c48381a5136a22442ca8599007e304c01e8b0b14b60f2a176c1a301050b3e1408455091d0a8e22a88070f0909ee0d081a3148604ac55d41db82f2076c610409b82f206840d1809a84b708f411341db8342068c47241b980ae110c1f0418783420694001810c830b01441f241838be2076a0bcc1a1034605446bd868b1b0105de0d381a11562247c0458ba882c317bc3c3411b86da09ac2dd827081ff16641b686550d0e16dc13640e1850219ea06dc28108aa2032065c5f300a210041f240c78b32163c0d181a7019608bc04181a102a2031c6b982a31ab608cc6a9802100fa0144927804b01e6161c07080ff0346032c11781a7034205440638d730546356c1198d53004201f40288d6701060fa41ea87e5241e012c65e80db1206085404b40e18342068c0a880c7019608bc0d38d730546356c1198d53004201f40258cbd0b32163c0418051249e359c0798415081e35dc2548d6281970a8c1b880e10496031c0d081a302a2032c6b983e90fee01441b38d6681ff11042fb816104b5032e06d81a3034e032c480891502362312079c5990b1e0dfc20340cb819617f40bc40cb81e6038403382a30342068c0a880c71ab6359c1eb87ed0e52086c06580ff1aed058633185a881ff17dc0bc40cb849a069c0d0834504a232f40658d5681e7038415183710496036c0d081a302a2031c6ad80ff01e6069c0d188c11ae608743c9924502c20c7c30a4161834e068c4608527034a22b42a885950b1e05843b688010a0a11ac2488cf3019a127448240f381fe036c06381a3034e069419c817701e6228a0bbc37101b6068c0d3858f023606140bb8525030506160d381a306e2163c18981838de223320bbc11b01fe0ce42a880c70f7603fc19c80c708d605dc3bc87b905dd05de06d80c7034603fc2ca8587034e061407580ef099e232208dc0ff0672031c079c52706221eac0b040e181b6031c0d180ff0b2a161c0d381a5114e23a447788bd06721544293831102c21db43a78801030a141407580ef08d6133c47640db818e06840d181510546036c0708d6700a20fa40d381a306e2200a070c3671ae5036e0d081a302a2031c6b982a31ab603fc0d385990b1e036c11782331aa60084041807d0012012c0288cbd1ace493c045808d03820f543f287ed23120b3c07084bd1a49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a621485130a1e15c2389c25515351c4613386108e0f1da409c442987ce10a41f24705876e045c0fa80488de7006c24589e68dd7103c8e946e98d1a4462361c6c30b5e16ac83146e59ed216b47d846e3a0ae16b48a546cd9f6a16ac7d846c9a15a16ac85345978766165a361d0670b5a45b235fcf4b0b563d2235ed14b0b56453a35dc7270fc21dba32ec1750cb91abe82e85af22c51aae82e85ad22b915b62b681908d47401c2d5900c8d4345742d591628d2f120434b469f890211fc7a545a788fe169a34bc47f1e4519fe1a8866c8cf7006479546699f86006477f4665a4760e42331c3e913d1197e17481388cbb12dc07d4659803a006c78246578a360f9a30fc3b50c3d182600a86088cab08cc437464f84661e0c3cd884f233d02861f480a10721036e1d987e10faa0e4405280da8c93487c3cd899a8c8b105c44f464184aa105c4a84631a23216ac88a4625851e46c2311c59f0b3a1bda2c2c59f0b3a097c3a183110b0a036230fcb270bb1175e2cf859d04ce175c39e461183d207b416b821086c707f41b145058a0a1842106c7810419186e89985ab2271185e1da84810b8518561da83908c27122c8b1460f8d1a3e52306c4b1103d182e00c828f09160354396839c8c1346cc4be46078cf208cc42845f3890200740fe8117077604bc2ed80488bbb094454d45c783de1cf22e2c9a1025d0d5e1ab81908667140419984728b870e2426c859789620e4a2c6c2b703d915f613081ec8aef12bc1ca4405880a02ea2b9c3b1094a076a2b8c05106b602ec20e83e28adf0fc451b455980060ff22a8c2f1065208aa214c42906b501f603e898b0109153e194824a8a970ecc40f4533846646c2298c2df09da4122293c3bb03fa018a292c1a3034e01f21fec32b06520ff41958329018a01f2291c4e70945141e0f781b08a0b203c3bf446386a200da0b7c16f01090c961da89d4828b051419243fd810a118c03e435b87fa0d6a272c3b5072513561a484d488af167422b44d58696174a192c32502e1115e25f875b08ed0e6e1f38457073513362bf8581094512ee2c58591094512862cf859d0cd6187c36c449f8ac6063a24ec59f0b3a19ac30f86da88ab11dc22a847a892f007c24b816f01d1124e2118683062d123e0d281a301c5115629a84a288a712fc1df81da889f09340f344498b8e10f2124c249016d107e13081e888370fe424c441988560f9c43a83e2882709445bf43ff860a1e221fcc5350a7a0f921fbc4f10d890f461d983928783014420f83fd07c50e961828286873308bc35743978a2a0bbc1e883e6871f14d405d43778a0247821b9c303050d0d9e2508589093d0d8e0d886a10b9d0d7e1da81f100c50d6e1ff80ba867f165c1f3433da092497419dc4ed074d0cd6071887f01d10cc61288af0863f005c3a9431d802e1e9a18dc0290c8907362da81cc839301340e443178b721d1a189c01d0f950a462c685d28503007c148409b8502026a068c05101a1096e2fa825a8623009c446430980a21c42173c5ef05cd03f62ae80fc85df17f41c742eb8b5a182a167c05509250b1e02a84cc8567119419842a38b722802047c5af011d0476016811c84f7015c18e42778b7a182205ac5af016908de1ad856e83b716f434b41d780b212ea0cfc4eb1411065e3008b2883070ddc2e7417987d20f8a097c01707760e2207fc1c1000a08aa070c37d24f9036e1d98294818f1ebc14240c1882e095c423409b88aa030440580e0811f008412381c080d3161c1b685b30dfd018606380610be21b7a030c1a1034605e404d845300c201a4098812f018e023c2a689f701b6069c43b85f1030616a4316808281b7161c1b686630dfd023e0d081a302f2026c22980ff00c201a409781a5026224a427281a711721c1c0638603032e067c1af833713de075c04789ff0dd6216c408844f08aa27d44fd86170dbd023e06380ff0e0e05e40308069025e04c40d081a5034624a4272819f06be026c229833713de075c04787a905d60d8c0d388b90c06161c0cb836d046e036c19e41d78342068c43b85250a4627fc4fa833f0cca060a0cfc1a1034605e404d845301fe0184034812f034a04c449484e5034e22e438380c70c06161c1b6819f107a075c19e830f04f2023c2bb85250a4627fc4fa862513f6245c33d408f90ba180c0d08197034615f4375808f13fd075e0d181a7034222e40cb81d70afa113c22a89f50c5227ea0ebc1a10346076a0cfc0ff02f20184034812f034206940d1813112520b4c0d388b90e0e031c0cb81d7067a067c0edc5250a4627fc31889f4833f05e40d181a100c201a4098819701fe1c1c09781a71172069449482d303ae0cf404d845309ca031c301858706da067c4ff80db8c4e036c4fd41d7861e09e4490419f81fe05e40308069025e06840d281a3026224a416984e5034e22e438380c70c06065c18986eb1242216c1408279102227ec19e844f0c5227d204dc0ff02f20184034812f034206940d1813112520b4c27281a711721c1c0638603032e153c19d809b13fe149418986eb10b621744088921089e115413c89f513f618a419e409b80d20cec030854f01fe05e409781a1034a068c098892905a6069c45c8707018e180c2ca81970b32026c29189f50c4a18c44fd833d05020c3c16789210b82170c43389f3033e1bd432086ab0782) (ReplayFast.packedGroup 6 0x2b204dc63f0b3216541e1800b0b4a0f342c381a7034210f4337824d0e3a179c3f9888310d2225c44a808d01351fce08c83bb136633742078e2c8e3b00740f781d50e3a251408c4793879a161c2cc836d08761cd413881e903de467c38e87830efe04648ee91a103ef0f5c10e84fd05d20182067c0e1003a0f342c385990b5216dc2dd843b0e6a003c01580cf0f2607dc4f389d508fe24fa3c9c9e908ed07de7308ded068a33620bdc58f0b320f3403384070c5218bc30e8241048e08bc1f4858706da24e43f9826b02f610f41be923082f70b9c33785b902f600740fb8793043a0ba403084fd07ae47343f1877b239206cc4a083868f2700743cd87930a921dec1c3838b0366250634d893f877639d20bdcd871b1633040bd8d948fe7163c2cc83cd00ce101c1208247045e0fa40d381a1127e02cc057824d005225046c587f30435250600e8a9b03ed24fe1f485990b1e0f3420382470482019c49c843708120fa449f8d95076a1dd249fc40907d200748ed83d492730f342c381a7034216641b6826d127202b40598029087524e61178375127a082449c493d9b1636ac1a28cc09273161c2cc83cd08820db4136837506e224e46fb8a511992105412b81f115ad24e649a83451ba225ac8f9899a926b33946628251134625aa0fbc37506e20db4528811903ed24be39b8ce5198a094420689b28e6f103c1a289b3049e3742360c22f1b321b0407085950b320f0c71283b50e3a07bc0fe87371c891b066cc83750412370c0fb83b107760ed4722892f1c490ad615a86c092670a6414241dd83ba0a12497c5b50bcd24a623d847909ce159426949278de2142c29f8478924b134c22a44f189e211da490c4170ca1247e2f88a248a8b1bfc2a2856708f513b627684f308ed0d4e273853f0175063e1a98111031d24760128110922f16742d1863282a318b43784107850611ec23c80df02a2054c029810682070b64081416f80a2149405d835b02dd03c60fa83b701e1224e12881ce88c70b5446084630af115462cf804f0aa2224a39dc73b0a9201241c4811508fa039a161c87103ea0b0c3a2491585d20a1a487c48b0bb50c760fa831c820713b40814907931e27441538751050a0a2c06a490584c602da481c52308f1239e23d84c705810fe61fc88e691ef0adc01588f70509240631486848e2b0a2438a828691fb23f4843908d09063c4247ec8fd15123c4a47ec48b0902428247bc2b905be042a1d7c675075e16cc51d48ef829a0d4c144456d815a15b405848ed804e07922a0c4690d0d05c62a0817091d700ac15f81e491d30644059431380360aa40f88313009111761a880b686bb080c2d681c3037e000c1ae8a5e852701fc22e809f0525035608b801301a9130e01684c3024e042a43fc5ab10fd239e273839a91cb103404d41f983f206c246ec3bd14ca178a46dd0bf04ae41c23a7c47f0e9d2366347917291a716ac464439983e225ac1cc81ce814f029c0aa48cd8b5a4392465c3b5167d218e2dc88628e0b004c38246178036185a0e6c02d03990bfe02a82fe91930dfc48c45c9802617222acc0290ab10e5e2fe83968f6f17043db470f8b5a1c3a462c38124dd15f62dd857c918317fc4b7457180b615c232bc05b0cad0f062fc83c0897b00ac25e44f7834a068c0728cfa867713dc19d4167877e059a04cc09909fa0ba40b981548e930dfc3a448bd86fa2cca45cc0510831203613085bb03d10b3e01782cf00aa203245bc24d1045229e47c812e861710ac185489188ca1a122c2c027059e161217fc5ff0b6e0bfa446d1b312d522160ec907a91030154115458580aa1612387c00700161c3a214c5fd1b5610a2216c4fd106d0cfe02b842d00520cfa3c8c37f0f2121fe34085e290cb0a2c8d84311a34a46241c88865039d0bfe167825f01b20c4411482ff040a14aa2b8c5fd0ae1195e2fe86568a0f0a2c283487d856226a2387c5b70e1d21ee153883290f31a34347901490ef1a347de4875a3361c5a435c8190b9d219e22e80c490cb07bc579474580361d12431c7110d02203a42ec86d23d5216e43689a88e17161c2ca84cf0e15082e0ba820a90b31474030484f802e487a425c1750271210e37f86d88a0b14140d7483382ea20cc38f483d854e043a19fc3ab067e048a41dc1750e0e1c7a41cc68f0d1a41ba419d22501f520962fe83e68e97094490f878f0f36209219fc27b085a0cfc3a545db80360eec0fa812f0bb61722417c251104b086c4ca81ce904717fc1164821877a1a12387ca5f0406070c38781c090231ebc01b434f869e1bfa407c43704ce0c5a406c25f0521202e2fe8428883317e420c4807a1461a2c85048059f5a200e3458faa900343843fac68b21bd1fce8d08a408fdf3d143458f428f97400434590028f8b45a43ddc68b22cd1ee68a487ad8d16451a3d5c4150e8d1ea691091828f4f412c2d6912a8f4b413c2d691328f1312040978787931a1f523c2c1f308691e0691087e68ef3095c04c476d802e0eec4ea4405876211f41c4440388061012243c4870c9d1d861e583aa8ea708cc10d474f89163c7a3a6c3bb022e07f4162474784aa1b9a3a2c3bb0b911cbe87585ab21c91cb677685ab1dcd1cae42689ce890f0fc4243472584aa087a21ac86d0e49109621a84250175121e2a491dd10720a521dcc3b9090e0e222b8c51b07c9)) (q (ReplayFast.packedGroup 6 0x371c2808d5683ef161c2c78b3882370a9c0f08069045e06d408d821b0f2a1e6c8c491dd050647ac0308dc309fa164a076c36d0b0e18fc37f81e10b320224220826d0b2a0dd40d081a5058207dc4c18a7317622df40768d4f0d5a1b1c5d641e186ea0dc41b681e08237161c2cc863f011211041b6826d06ea0dc46f48a51082a095c08d41f786ea0db416081a7034210543ff8e530f462e120f0c25504ae294208dc1a7034a260c479803d15ad03866a5868b1a9d01a633881f706e2092c11781a703460c5c070807f001a012c2f885a900d2046c30185950b0e0dd40d3859904220f2c0f08721087a051c6608cd519ba334442881fd11c2239458741e18236161c2cc85bd0b7211040f08147077639e43458e7482ef069c0d0875d02ed07866648935198101a61b881f7034e068c070807f0096003412585f1062e16a408d8671045e0dd40b087590b6e01a427e82090e7e1b6c31982e90cee16d42ca85870b3210f41e183190c52078431383d90fca1fb441387290c9a095c27b4627881a105466843199c4a33542c38599087a16541ba836d07860ed40a3827102361b1c43f40e18ce20dc412585950b32001c18c80e102320f0c0af8e24823316d40ec40e186e2001c18c875909fa092c0b0858706da1bfc1b8824b000e058400180050ce216542c38375034e06842cc836d0be207642db85b5041209b41e1843b01c202b4314805f0c4e07841da81190db6094466882e9082a486a3acc37104960dd42f881d90b6e01a410486d90e7f189c0704319803e19c42ca85990796017c1dd83750422344c6d1859506ea068c1b8858f034a128c15283191ce90c5e33881f706e2092c2ca8375034e068c2cc858f034a16ac18b807f003e08441e584a3054a017c1dd8da31cea344c18cc28f0916265c02183188c4b0eec6f8431786e2092c2d58671045e0dd40d1836d034a001439f8759110637f418b80e50c4a340218bc5ab1be211f418b87830a9204ba441c22f06e219c412585ab000a1cfc4b2875890d3468448a821c9097371c3468dd48eb3368c6d781a3034a1d640728cf70f27122c2e2475988fa171239fc671003a36bc3458db28ce308bc3388de0862f16542c781b310d2128a159cde1045e08743cd91dd0ed633341b6884b07b234c42048415081e12f470c8e0704d616e41d58317056616a2338cd8f12ca00546c741f78442363c00a81f689af0dc493341f7844208bc1f48e0b1bc21c9c90f87ed0f3607da03cc07909ad176665a8ce90282122c338452d807a2702116c1a7034214b2110c7930e7e0f6c033860100ba0dfc11d822f07d201e40078221005e00a4016822d00ba0dfc007802f002e17648d9896b03ae355a2ecc1d71aa508b61ba820909fa005c2ec8cc11a4e20ec0ba82e913aa1c6c116881d049a024c01f804114b9176600b81a7034206944ea80010ef625ac8cf8cc51a520104021817511490886120822f034e068411082c7002e17644414221844208bc00b85d98bb2005c44645d9864a3652110c1d70442355c6b18cbd02fa22542ec8d770f9e105c3ac4221802e01741bf800f09fa220c01588950442065c174832519a220ec69a42218056005c117824d0442225c40b91b0912f36546608dab11fe349a44ac2610fe5220e00b83251b7d21a6145848e8fe718042cc81970daa0eba3c9c0670b32163c12084068e7f019c399c30500c11c763478d9e8c8f161c2cc85b50b66110a31cc63919b118be674868b19d903862ca83750b32038230ec043116913de10e8cc8846b0db41358147198a07d466e4147834e06840a341e19b7e187466240e18b6a0f0c4e4409b886209b2033c09b01c2019c1238079045e0fa42ca858f03c208d427b8617894611e227bc2470a2a205211ac491013507860f084f7002e185c11a8dc70c92336211ac7270e361f548d0823506ea0dc41b68cb513363c3a30bc37506e20db46f68d010902279a0f0c815034e068413d81e1086202cc057824d004a13dc00b921f0f36086c3238dec89ef16540d1858f034a126407241e1902a09ec2ca81a70342163c1b6826d04b2034403082e90922005c24d81e10c8e1c7431782511b7e13dc30b8d288e3b38d468c86171a8d191e1ba837106da379469686171a0118be910821883c3371c6f687a91cc10386033809b048e205403c879101c2026c12380f300f2019c40a811b001e078448c81bb0509038604d8067048e20542fe862f0b7a00bc0f481b701c118be04d8067048e20542fe86470b5a1c720bdc6290e42166451d8595078605ec317873319ba105c716471d87d21c74390c3bb076a38b238ec01713a91b0671e868b1c71191e2cc809b048e03cc323873f1201191e2cc8595078603cc2c3836d0e7e110c31485a90b6e1bfc0bd862f19ba38b430ec417076a1872317c5990b2a0f0c1dd86790e662e4c3238c468c5316642c384430b2a0f0c0d381a11c6a33941da8147828e1874478809111a918760d381a10e4105ee2cc8587088616541e18ce11c6239f41da84170e65026e04d83e906e2092c200861d0c5e18a4360409b845e0fa42c385990b1e0f342038603048e090430e862f0c5201e4033817b01c2026c6c58d95019e24f4660843d081e26cc12685bb0cdd033e2c381a70342166401380ad015e099c21d409b81c2069c0d080cf0b4a002c3c9809b04ce) (q (ReplayFast.packedGroup 6 0x34034817b8b5a03262d982ac806700cc729868b1c9d00ce0bd803300d2124406085b30b3a002c07680c9054e08440258cc4845b1ae41b240c9801600240d081a50216012c064421186ea002400281a106da0694160810d04221b0210bc8c3126200f45064211894a16540d3859903c2070c14183c900c213f40fb813d07261f6c3f08bbf242e0f640e98409049a0dbc11a41f78e420edc70941e186ea083a0bdc1a1001600240d280890192042c15380ed0b0e166421e836d04d600cc0348491018216cc11785950bba0f0c0a3872103ee3782077c20f0385032607685870b3210f41b6826b006601a424880c10b461654269871508f61b5412383ae8183002c076822f001205ec0d081a50192043406084a51b8636dc6e88dbf102607844bd40c9834e06842c3859908760db413680b302f6084407780c9042e093c12a8dd0842f069c0d2821b130623cc3ca91a50ce103261b6826d0346069471a84451a0e287c4c180c90e2508461088e250c4e38d2108c40f082e392a077c36d04da161c2cc843b0342068c0d28de91bee37946968cff081e078450f898314e60324077889e818306840d2810b021a0a9c25281f71bee03046f241f79336073e8c589a882f7069c0d085870b3210ec1b6826d0166073a019c069092216542c7803302f60a2436b8616839f073c662417b806617dc0bd837506da002c00481a50342043416041cf99ca0844664417b834e002c004836d04da161c2cc80ed08760dbc25282a70066167c006800500d208bc58c817b050607dc0e78de91c4a370c725824f082e211a0bdc5990d0a069c1b784a5054e01841438a19036a067c2f2817b1b76386466680c11c0d07de1b6826d054e167c14186d1038607bc0e781f71b6e37446df8dcd068a189c32081e10c0a2eba0fbc1d10f1e1e2c3ef91a11026266c6f241cf99ca33241988cc4806701a4248800b001a002407685950b0e16642c7836d164616a42d681bb009a293c51d84a3050e09ac21e84790daa0ba433784fd02f6382c1598d5e801703b42ca8587034e06840d28033039e002c0128259045a1984333810d0e6a132a005c00b06da0dc41ba806909223c3c6db822f02360ba427b821c82370db438a400b81da01a4117836d001637942488d0713021e6c10e82e90e29002e0fb821700161864019837506da17dc08d85b305820c4491984fd00d208bc3198770862334b46f880f11c05085e0e7861900d208bc2c381a1034601840a782e909220c6c199821d0f36487c00b89811a0507de0e78619006601a411781a70342068c05680af049a199c32d84090cc207dc030814f05d2124408d85a107020ccc10b8795234a0c441ca839108da0d82199cd2d1ab633fc6f08ded003612c4240833283ef161c2c781f70e6a14720fbc1a1034605340fb87358702046a317c24d169118660e780ed00d2069c0d08e251b861864317824d0166102469c87350922342a39ac98d0fc2077c729462f9bd201a48e2879b092218ba30ccde9045e069c0d08259045a0934204923f063306840d291a523120e540e984a51079073e30c8cd50632370c127822f0436186466a83191b86093c07685870b3210f41b6826b00661e548c481cf03ea391417388148c5f26046854619863203b42c38599087a0db413580690c5e08bc0d381a1034618642078dbf1336093c3cd91dd0e6a234445f863307ae13f4096814f1ac51cd6127840f0342068c0d28547011a27bc32480c90922341a30cc22f0c3218cc4d983d5049e1f946df91a5034206942a38671807e0e4230cc22f034e06840d188f311ae231c12786190c670fa43fb46198342068c8ef82e9025605346ab431981da161c2cc843d06da09ac0348375034e06840d18371034a37a45288de51992103c18c88d71166008403f83e9106226441ea84a501de1f946969189021e0a9c02181d0863306840d28547034e068c010807f07d200fc41840338b0e1664076843b0e6a0db41368069045e069c0d1802100fe0fa40198318868b24bc66883451c690c661b6826d0b0e166421d8375034e0dc40d28de91bee29446f28cc90c4e095c4188983007e23ca019c0331c6a392c39b8ce48067161c2cc843b00660d144978cd08067069c0d28e251b86335420b82570c92260c01988f281db069c0d0836d01da00a402586190ff503b6319881506da09ac034849101da08bc18c84a91bee346467280130c923742254c37d09510c660348633001219c4248822f0b2a16642c7859d0b3e16b40dd831909460f2c51d8285050e0eac33682a705d2102436a84790e7e0c5c10e91df0f2a0fc48c48dcd10e239b239fce210d1e383a338c0ed06fa08bc6f48dc31c9616e42fb811b0096382c66a80170c9118ce12380688c5317bc5914619834e068421b88348bbb376c3458dd4863301a41be85950b0e16642d4811b0b5a002402584410ec103b618c804b01d90c5e701868f1bd903b611780ed00d2124418b4319845e03b4034849106320db431f826d034e0684056831689ef26043cd431980520c5e6648cc5042332d400985dc823701a4591881481db166431f837d00d2046c07686870d0a16d430c8b228237161c2cc863f011211041b6826d045e06840d2802d023a042c153811b050e0ba40fb8177060e078410881d30f16468410b8de91bda14046ad42119b86) (ReplayFast.packedGroup 6 0xd403081a1034a12f401c80050012042c1538283091e012c0968de91b32370c6858cd50032216a096c039009600d40d0800500c20694004810b0506123c08684a5097a05dc1ba837106da04b46c38ddb1e1e331400c87731b7e047412c412d8072001401a806103420694004810b0506123c0bb812d03d6362c00c8cfe83d705dc01c8005006a01840d081a50012042c141848f009604b40f58317854e0ba40e741eb9982006465a412d8072012c01a81a100c20694004810b054e043425284bd02ee0ba418b811d03d60cc4096831919810cc63b98cc8862f0c5c3c086388073026c0058525007200d42ca8587072a061a01cc09b0342068c01a814f097a05dc00585950b0e06941be811d005a003c38c82a70072212c00881a70346020c1f483311cd20ddc6c043318d1e367c18cc1f1162d05de25e809b00160c6419885950342068c01a8319029e05dc1c684910b0e163c0d2810d0c2e132a18cc09b001600d4030837503420694002800902160a0c0e281bd0b5a083a0bbc09b00160dd40bb8319041e00840de43198136002c2d68021038907ae6f281eb19a105de01a806106da026c24885950b0e0dd40d085990b1e0694141810f0216130c2518025087a38946688d6308f209ac0bb85011c5104b6207824f0fce0c643ca409b806a161c2cc837f013612f41a28009000600b42fe83e507ce110c1e98441092216542cc83c906ea083c1f481a10346053c1b6826b029604b4222806703ea36ea222ce131a261bcc73a412d8342068c52c8a0d162a11140968cbc888b069c0d08ad314b2022c4704441868a002400180350bfa0f9426b8524887738b473c84af1cad0f4e1e9816111410d16028834487a7191c4224345806a06840d2810d06fe16542c3800f0bfa0f9c1a2842b072b132c23c801f0b2a163c2514345806a0db40d085fd07ca0f9c1bf81a5021a026c2c385990b1e110c37f83a30db216a4315884084b31a3c6e3409b834e06841b6802500ae09640578431097a09b201ac1a703420db425e8035068a009402b8259013602ba1a2c0350a2a0d121b7c4911982232c666435f892233041af8ccc868b06940d08345094a04340168009030e0e541b7439d99da12bc668439580ce38842578e0686df019c7074345834206941a2800302160a9c2ca84bd0b1e007c010849b10960dd4104801106da09ac18b836f1a1e367c0f88395049e33621cac1a3034a2b644ac80cd14090dbe347885b19d90d161b684bd04d600d41bf85950b0e069c0d081a30b32069438c805100fe003c03383db005a04246f08dbb199a0f0c230824f028e00fc47a40358b0e06840d1858f006a1474108c04d061900d625e81a1034a047401a8e251b860d140d084bd023a00d46e18de90016069466a8211094a0dbc08582a713521e3c3ef8e2509ca382a1b7c00b00120cc60018524842306840d28330806b047400584bd09fa0dd40d381a106e216641b681a504223794528836f08923324207839507a600d43f284a5234a46240878391054e0744020804311650e560d381a316e90dbe1b6837506e212f4528811d1bca0d860d081a506890846108811d0d81084618881a1034a08441a2c02502160a9c08684a500960cce01281a70342096431780ae862312f42ee4211823a068400584bd09fa069410883111b7e1bac2528331830e04340048524862313f40d381a305662dd41eb42b38fca1fb48c482358e52088e4d492630fcd084600584fd199a069c0d181a501060fa41eb87e30fda47240fb8cb50922007c0728cc108fa0e720fbc01b0e4d07ae6df81cf839e1f9a0eec01d0361057e2ca8599071a057a033c1a703461494033807e82bf0f0c0af408d834e0684470808d14b106ee0d381a5121226dc01e8b0e836f005c68140cf8bfe088c1308a2480d3002c0414035881e204c8e783d28017002c01a8069036e00d4005804b019d06de01380ed86fa293a01ac069001616542c38599097a03b41be802f0b7a00d4267827708820ab42d6870a806b077400580ed0b7a00bc1be806906da06dc0f48271037600841438035001d06ee005802f0b7a07ac153836d03d209c41268069092216542cc858f05d212a42d684a308aa1d0423c84a5081213f44c7837506e20db4685921b1a0106de0ee8069092206dc0da828503760a9c23d84a5131e34843458d1c81db002c25e8069092207dc0768cb91a7233c469a8d3d081e004c236889e81db01a4248800b097a07dc2ca858709a6166421e8211046a12441598d0b196a103c07642b3846a045c2308638846b12c425b8e688423334471e8d071c52045c259846083ef165400584bd0b0e134c03484910b1e128c23b41dd801612f407041bb8702002c03481b503ba0a1c36b85a8829707dc3908e06807300e472040ed829600c444f40c1840616dc0f340398d1a393a01ac1bb001a0ab2019c1a7034a00e401a88aa801700cc0348491001603b4117858706ea0dc42c7836d0182370c6db8dbf1e1e004c393921f0fda1e6c10e82e900c213f428e83d900a6103c66240c1806601a4248800b01da08bc2c3858f018237946838013243e19243cd8cd1043a014c1748858818301a4076800b00661244004822f0b2a161c1ba81a106da0694060821103ee132c08682c106220a24174821d0f2a1e6c8d2921f0726005c2368e0e8423)))) (q (q (ReplayFast.packedGroup 6 0x38e2019c01f02dd003602f803300160fa4379858f0b32002c04d805f002e0884006840707d21db44ea8d13076a07642da8d06806701842c785990016013420380a90342068c0a682e9034e017c11085430006005c00683e90b0e00cc6f4815f0eda27545e08e251c8a0ec412680ac8067018401984fd00160fa41eb805f002e476a056c0ad028d02a60eb80618016017c00b83e90e362efc054847d1c9e35ec030837709fa11e473240a980be005c034800a8137017c00b800b00be007c0d281a30cc60392034c3e913cd01861eb8e4e80bf02a470e40338b2a161c0d085990391002e0d381a30066002c087822f00a204f403f87f71a0600446c7921f0f06050470e400b8066069c0d1800b00d23332005c10f00160c1403084fd01c200cc02f8d5f021e002c70580d1009e004404d8129081e381a087c1a705d9017e0d081a3042100ce019801100be03460d381a3010601fc027800a80bf00cc00881a7034608fa01ac7a904a21c5c17491d6806700cc2b885fd034e068c1b8808300a204f40c2822f021e019c17783e309fa00d412580d1025a03842ca85990796017c312872108561c4c2148d191ce217cc730412d8112054401940d180a2019c0d381a301060dc412585fd07c6043c0c2836d02b6034413d817904da04b40a585b711a5056e3db8cdd02a316ac32388c8806b08bc01a840900a2043c03380e100021dec04d83a1025232d4674814102b504a641d86e705d222da019c1a7034600cc09480830016013c087809b074104a60eb815082430ba45e04101881609aa019c151034e068c3c680350066069c0d18083009e0904087822f003e040466a8cc119c20fc42ec410181c220ec27e873280670ba40a8803300c200043bd87270faa1fb42c3858f025214740d381a30242020c120822f030e2b7c08041879b4e25ac6e6403382a2069c0d1878d02a20ba401a8033034e068c143828b0106013c117809b1046093413091b1112d05f62db81d880d300d4034417980ae1cc20bbc0911781058e1da8af482b7330413d815f1b2905661178ada82a3069c0d18068828f16d40b08b46826b05d409a413d834e068c02881628257098434c410f834e068c08740e180660382006c00d000e149208ec2e910dd046e0f783b100c5043e03f82210a49019e0d381a300421e3403340a98d16388204dc03506da15e414b830501360df4937857911820c142ff83710b1e098414481511449026e019811a811b235401d88a48117238c02188b0806b069c0d082c706ea0db401982c1095900ce25e809b006a212c01984bd023a36fc1da8dba806b022c0468033006a075c08e817d1abd0236045803503ae0232045c08b021e06840d2802d0151043e0198035034e06840d181a5021d022e0198035034e06840d181a50116043e0208043114622940958305115903ce0ad81590629022e25e803506ea069c0d1808b0f1a0822045c08b006a069c0d081a3021e03ca090c1a703461e32087c033006a069c0d081a3034a00fc49b878d1b2a21d41b087ea811700cc0f884bd06ea06a41048035034e06840d1808b007e03ce45d88cf02560c1446f408b806a06840d181a5125624dc095830512bd00ce01a81a7034600cc0458491009e007c247807f0a4a0a2c117824101e602fc0168d95002a46c2054c0a9021502360c48d6c811700cc25e8035034e068c3c6804f011636fc6ca81f1002a043c1c0812d001e00946688121011904b62ca8599068504861c08035034e068c3c68d95009e003c2928109045e2194142408d811200d40d381a30f1a00cc6ca84bd1b7e07c41ba8209009e061c23d847700fe1144090808d0375043e25e8dbf0b2a161c0d081a50e3202a61538b16811700d402781a703461e3425e837d005a003c008808b1bb63484710810f1b65022e01a804f034a0684016837d001e004408582a7023a069c0d1878d097a0dd41b8836d01523c3c18c808a815302a46dd83191b1d02a638e80a90902371c087c313000102a63c38388806706840d28033054e043c25283930fc21c9c04dc035002a004c00b808b0922363a045c1a703461e3467b4033862204b401a81a1034a00cc2528187021a0024012808b19b211dc23e80a9013632d2054c48f05160d7a04dc013243e1e3c04d408b897a04b401984a501161f841c8840f08121f540d281a1021a0094004810f030e0e3401a85950b320db41e18147049a09cc0e985fb231204f405480130e2d02a668787bd015104f620484bd006a0dd4248848f04120a0c046822b03e236646c7822107c502a60db8d031a1605e41c2408b834a06840868009015200d2019c38d0b2a16641c987e1242e074c019813d0786069c0d0890d01162a8209ec177027900ce1c987e102ee00cc09ec36f131a32d2019c595071a161c26583930fc2485c0e9824d027a05dc01a8599006604241e1814708921d240088726806700cc3934177806a06840d2802500aa0ccc153810a825b06940d08595071a161c23584cb021a009438c82a7097a00d409684af073a376c0bb871715ea4624204840f082e21c40e98e531d0e10ec126857505ce1fca0bbc1a7034600543c68db2825b06940d08595071a161c23584cb021a002438c82a7097a00d41c987e1242e15e4347824d03a6376a054d217013715ec0e94039881202a201ac1770136) (ReplayFast.packedGroup 6 0x15e618082850aeb0adc05b4569881a077a2b1c2890dbe0a1c19682d5016d158622e80b705360ae4142455f885e02ea2adc1f511251566346906a887705d408b843b13a1155e34791408a8f1a347ea45438d1a43ba29bc2e30f650c4618886108a631a34890452b8d1a421a236c41508d9104620885168a531a3434791208a4b27443a880d48a13082c38b44b38d1a43021a1c6850bc506260c484b31d51062646d824f04aa422a074c34301d104b605684c50b3a01740968189083a142405d4183876e07d44048182841300540f8819483ab075410442218a6a1d6c110451d84061ec2222c445050d145e0fe801503610c9600b83248527002414943a186d60e82110c02f044113de17d88ee89eb009c43144f385ba1ff21a3c55b068d138e178885285ff009c17f43b980360ee2270c0090ab111fe21b847e85cf13bc1734363802a0d8a19bc0170b89011e00d8117008d0b2e14280dd02150a3618a884284eb0dfc271421b803a08cc3c1879b233e06cc10e821b059609d414683370f7d12ce76582511d690a4614884b3212e12c485144b3896612dc848434f8ace0d3a26ec6df0ac21b6a1a5c34b006d02462a388b3114a024445444db9f3e3e9c2078e9689b31fb439487e30ef608cc4aa44d7895a061e0c383a486870d0c23b44d5802e133e1da835f8e4e207c3ea835e8423095c10844cb8bfa14541f044c380ae00a40a544bd876a103457a449b9ef21a2c7bd4491834608a2247c65913b6406223fc029153d026e009809a86af00bc2de81e8815f02bc1ab80b088db09544d88a491405118e2318efb1f2a12047d5446388c63be42458f8c88c7120c23f8ef684ff111c38185570a5213743e387f104fd1186230861d12151186020803d1371092681381fd214d0916124824521bd0d1e1a386f488bf00ac15f82d287a31ddc26c83d086eb0ecc1ba444988922b4216cc1f303290b4e16c828483db07b43d782d288bb0a7c180413d8b5a008c09e445180ae057a054c4c9005a02a423b44498542111609e8284865f01fc19780808887116423380ae88830ecc1af83d08877489407b443389d211da214cdfb0d163802023c739008d09ee219827a866b0ecc3064317850e0c5c142416d82da0cd209dc38f05421064143828502760cd2212c2b706691066150807487db0fb423d4403881a0fc43ba43f9876629a21e9c5ef07a50f6e15881e087a716bc4a48401048e0c2421883c70c6d0f261c080c887430aec107439d802e004c795439ba1821a3485d4397882e1d1a1cac68b20010e3e15b893281c3012c0c580b701c2274a1c3c47b024711dc09188730abe14d43ad80ba82df01440b7438589ea1b1a1bbc5b50bd220842f241858b5a061493541c580a2057a09ec349038a070c16b813c86eb006c26d43738b3e16741f183e715321b54335436f860a0a1c1b7828886e326c420b879c86df0b5429b8701006d0db61418a2486c316f43d841958bc206c20c4c59f13c606220a7c14f032a054a1afc4a50f7a0e221adc3f110610d4e0f981dc869b1f7c2a480a5872202941c3418d8a2e063423d433389920cca056c0ad08f50d167d384c922510d0e29880e4831b167c28b805b03190cce23d802d01590cc623d818d831a11e2190c2bf0ba5016602c8359030e0dca18cc2d7016d09b62fe826c862b0bf4370835505110c4e004800301090c461b4827085df0094176c01f235d06561a6819485cf14f422f80ba85b307b43d7828905a70c841a580b6858f16ec2c6429783fa1cac4be42919ee23dec2578f7284f7108c05d4193803a430a0c7c18f032509b628783e484b300748d642498e9e42ec2418f1a848b1a5c86042438ed604da120c4e105a61a74365423f9e5e1a7c79f422ba01a08cc7f241078a320d64083882a844316f413b88730abe02ea108c9c302ea4102054c10d022613cc05441eb8ac615a423d41e183a648ac07d41d7870207620e6cebb0d1e3b120e4c5fd067d06ee00b83b50b8506de00385a8834f0a2414284d5064202da0d2c1f5063d002e00588108347002c48241a180160d4a0cec00b08b9063600583f88313002c1cd41878016118a0b3c00b02cd0616005870e82ff002c2014177801610920b7c00b1015057e005839682b7002c1ad4151801622e20a5c00b083105260058248828f002c12141418016091209ec00b0a5504b600586ec8253002c1484037801600da093c00b0399043e005819c81eb002c0c640e1801605fa069c00b029102ee00580ba816f002c05b40d1a06e1a2c81c40ad80161674091855f10e611dc22b838e81530b640934073881e0f62022c04501e9019e39387ed02ee0f62030c71b177e217a02fc40f07a900ce2588aec801b10541ea400b801a002c02d81a103460c32005c00d0016017c11083e90b2a161c2cc803300c233cc3798d7a80c3017c0068599001601442ca82210b0e00cc00b806104f60fa44ea83b10e2e4a5438d881d13ce149400180e10eda019c6898cb50b6a05d41d58073081200fc04a40678762038408b807302ea019a039c3b101c2069c0d081a501ee22942528041075a076c52e85b503c1019e23e800d04f6002c0398cdd08f216d41ed83aa80c30034005805f044216542c3859900a200cc292806702be341c0308d948137045c4e8875101a5018602f800b07d2038408b815f0c16)) (q (ReplayFast.packedGroup 6 0x8fe239898d0ff107362419014835b400c771843b1f59052e21585f902a200241f183e902be00b4002814b035a005c23189e6835b052c0a88009005a057c3478f8c82971a3c07281510012057c215865709861a2c800843b1dc103960a8800902be001407241399e6a1a2c79940e58fde01ee347807a81af0ac4419408d8d1a45ea03dc68d1e9d01c6347917a801708fc005910b09064462005c4810c25001621585b90bf2130c1bf814b000a17b41f183e10012144c28783ab061613a405d8465077a19bc1ef86fd0d9e16a400585eb054216c2005c00b04d50016215894902960a6c21585b902960cec19e800504ea0b9c072807b09c201442fc80d70922001413a839f094a10ac32b814b0b720cec19e82e701ca01c40ab84c300a2209424f84fd005e07140d681cd011a14a409c408d9efa3f6475a803102ea02320e6c39b02720efc30741399f1a3b248888fe9210e275c09c41ad838a13f40e683c1002e06b47719003026a3eb20d6c28b054206b420dc68b1dc106b60d68135072906b67b98fa91ec2093c0d643c1802e0efc347828b1f6e0a842998f6a877f1a3c38b921f23121e6c3468ef5026a088c7eb41cd839a13f415080d1003a05bc7c081351fb905be346868f21e5035e21585b90676001413a8051104a05bc2c0802f078217e41d381670dee1bf436a80d6867b0b7c19e433b805a05420d6c1f103590b9e2dc842b15fe17e4173414b800a10ac2dc85f906762bfc0a582e78012057c20d414b8b72001419d842b15fe0c2c2fc814b09960f8429a8498829716e41d58aff05ce14f42628498800b0014001814a867710ac073833b02dd06b611989a303590b6e1df80ba8403080405b419f833e0b6c1c283ac87170e2c33987d1051621a230ed1ff0ce61e0c23e91dd133e11e20f0c175049e078230dc59f142d18662cf82fd05120a1c1aa8a168c2f0ccc46246118d161a3c88746059f2a1a2c7cb45ef9066277c41d45d3863206f20d6c233035917261198b3c8b0b0bc405b413b804604ea110c02f04410c7e0fe831e8ae30a1c144871505aa0da415245518dde1ed21ccc51711f626620d8c01d0362467c2e6828b045e19dc14386d30bd50e4e3ef854907320e4a225c1fd076e112c4cc44418d2a173a1edc59f02a61b621ccc4a50f7a1be2192c46f025d0c063f0844085e707cc158819485930a2436f86dd0bee1d5215ac36905ea158c36e85f70a89054e493832d060101de00283070ae2146c03b815283970a7c179418d882e261c392413982ea0f6a094c68d0071029616482b4808b1c9c3f683d913be227a01cc0390d7a029439680450c36103c3618631003a460427e80a50e5a011430d80390d7a103c3618631003a227c252847108f61a82022c0a50e5a1b0c318801d008a00bc36481f10b0a072c022c59f0b3a063436480450e5e013c094825d0aa215d40634045808a063436480a50e5a1b0c318801d0b421674063860d054e1b3409c86bf024a1424351413987321b0c318801d0136254c5e04045831a1b24052872d0d8618c400e85a1049a174c1ab82a703de183436681390d46049435f811713a2000491282a9008904e60c686c90c1a1b3412685d3054e00e435e80a50e5a1b0c318801d106605d438f8965094a1da410a80ad064a04e22c2c72f049e15ce90f8bc10f060ba440b81b087331b0c2cf85730e5e013c4d687830f1e0e642f74573814a1cb43618631003a18141ccc0390d7a1b0c318801d0b3a00bc51b43258a021a820e5c0090d8618c400e802f0d92487c3c181ca83571dcc56589e6814b02940c686c9004e00e435e86c30c6200742ce8325146e186a052c0a50c3618c41da818d0d92009c2d0804b001e007c35f85850e5e1b0c00e860d0d9a026c0008965055206ac2e440a5831a1b2401385a10096003c00f86bf0b0a1cbc3618631003a167405286cd00020aa404d80c712ca0a9c0d5898f0ae6172204dc3e9003a46c4292809b045e0e0c0ab8047067f02e404140a5831a02920e5c6c303e218c400e859f12d606c4117828b0452093414282a710da072a0c6c6c30c6207c400e812d80021c5c3bd91890c2e06c2052c60d0d9100e6052872f0c221f543618631003a168419f86c900721a84096861b076a0c941c483e9090217b435f840912761b3401580be825b029439785850e5a1684017818d017e1afa01cc0a50e5e161439686110faa1f843618631003a00e430d802f031a115c09686be80730ed4192838907d211f42f6803908ed0cfe36180a50e5e0174318801d0b3e000438b877b23120e62090c24f243e1e3c0e982a702420a22052c051067e1cb43618631003a0294302c6c903e21662052c33f0e5a1684052861b005e003c0c6801f0d7d063601786110faa1b0c318801d031a1a8424083890762170c30281db054e1b34252898e831b063419980ad0d461b34252843a814b18443ea87e10d8618c400e859f076a029219fc6110faa1f8436186310b3e167419f80570c360ed4050c0a10529185e5a181d08c231b0c318801d0e4d18360158605857e170a2f7c3990d9107b601381ec8bc300742eec71b0e4e2efc2ecc7d515bd170e2ce82d283ab0b5c0ea442d881210b22ccc24f10e913ce27982848b2b167c182858f844e034c1434587882a095490d41a78b3e0c9a063c02f018e069a2bdc41703bd) (q (ReplayFast.packedGroup 6 0x16dc2498473075a118c206868f1fba09441e8838a88c716d47fa868f1fdd0f4635a86b308c50d5e23b835708f10a5623980d30b6e16cc2da8295002a0f440ec8441081a0a8e151901288830ed41c843d18b6a077214acfc31f7e3f047e28fc704a210341da82950c290e4e3638a0905c20a121abc4a509fa47520eecff50d163fca0d5cf030d163c020c3c4c31fcd052e017847f101e052c39e40d390f2034a022c40d0089034e06987ca82db007c14f816c81a706ac0c380d31f963fb4804901503ba3fd417fc3b3072608860fe87831032110428b41dd818e0a9c0d684a508be3d640ee898f1e05077615b927b08ba02da0d8c50b13c5034e0d580d30aba034c0d584730702061c22f81b1086616c415684e9090a007429a8221081a098c26c9004836310cc274868b0986096480640d3830e06c4067c5f109ae0c141d284ad24f600243d780cf03d2034c11340cf819e1bbc05b41b189d206ac0c3847303ba117c219801d0d16401c7f98f57076612dc290839309b20f4423e87831032103420783e908f2404474d85c7036107760d581dd030d0bce06180ae83bb10cc261868b135a401c3c1879b03ba0d5c126821f05d20a1c145851683bb1e0c93d81ef03ba0a2c2bc42a38d16404212cc02f090d06ae3e582a30866061c23981d705e635fc6c18fed201e40547fa8259003a0fc47f382ff03563a72179c43309d2075c0c3847305e6107e462815309ae12b493d850f0012107a110cfe11ea20fc425b8220854710cc0c384730f96075c1518fed0bc2403a151c4e903ae00bc1518533918a054c26b84ad24f6143c20fc0cf0b2a107a151c53308a6075c017815324f60b4c15b8535054603d415a80b68a6b402c1318fe28a6713a431f81d705e6143e2ff8153074a0db425642f383ae0bca1dec0bb077a0baa275c1fd2369138600c921e89b30ecc1c8c39109f21f6c23e8bbf135611e2159c2b307b112264ef8812890b3fc41318fda882721b420940bf817e19a2223c01f11790d4e1288480852b24b43ed82a706a509661f8821b0a92477412c829506f60f5c2428489088e153453844938a8e3f4222bc5351fad013e02784d6875b143c801405f87e2017a1d5c22f044d0e5611791fe86a70a248d082d985d2087a0c3c18703b1082610488c483b313a47f64187830e07641a98fcb20123f5c1539015003a0b6434d848286a707640c3835284130c142ff861704121c5448f83510c5a089a1a9c4330a6a0a9c00e868b200e21b43e6426384660fc400e83528413135c0048305118a17fc09184570e2a098c18a849301e9061e43c81d908e608246bf8d831f963fb480181d7201e40541ca81871fcd0e5600e821b0a92477456f420989d20e5423981d9086608241798187809e061a179c01d098613841f884d904660bca1c5c1d3108e1e2c35887d286a71364179cadd07150bae01483ab075908ae46283050c321c520ecc47303b23f2c7eb8fed05e6143c7e5900303ae403c1f884ad050a14cc7f341d983b214d434784e9045610cc142828b06a63fbc7fd82eb20010d4e3458ff3200e0ecc1a983930f050bae0f983b305d508ae27484330412007425684c30d1608ac08ec28505120a2c08e420983ae0e520ecc87903b208247e58fd71fda0bce80481f3003a0a1414591b484130bcc7e18fcf1fd20a14091828b1ea60ac410442f383b211cc275843305e63f4c7e883f1095a0a147e68533851608cc30e42f3803a12b429982f31ff63ff40f992330b910bce142828902460a2c174886f046640141798f548a672d04299455d8b622312275c4eb0a6b1a2c7ea44eb886600742f8868b09d514ce7ef8fdd05e6048c7a844eb86fa401c80085a906663d5c5a082f283b30764275850f8d1a4052275c68f03b311cc0ec8fcb1fda400c00e82c50bba403a0ecc47303b213a63458fea83b313a40ec84e107e210cc345823320020a14145861c89d312b426144e18d164032261c68b1fc907661be81d88893042c35b8110841b008c22440d5841a03521a5c3b50df10bae54e884d03b90306060834b05d5127e23e85208933015426b4491950e02da241c8a710e1120609788f924510eae0bb83aa824713240168123094d11ce7fb868b1ff1118e8c3840d124510ee1d9835a88673f2c3458fc882ef12fc0bb442ba1ae09448aa43ed893e0fb20c7c18f0219108e2e185a8884308f444043e1a0623d6c253902c87bf10842af43c189de10ca1dfc68b1db50e7e05d84eb09e10e6e05880b3004a215c0c84275804209d219ec04f11810cee30c810105120a1c38a82d5005e02dc1518a870b61040621185b90bee1b5418283df0cea119423f8100864f0b844d2430b864e0d3c4ec42e7800a0d3a16dc1a10dbd0b162da81d6858715742b283e0846b0cb41b6422195de473c8c341cd8fda17620d6c5bd08ee088423d41678b6a21cc16d83ac82bf485c11a415180263a320a5c5df0d11039600b88f90ca500162dc842b02a200244128513005a057c2fc83e307d200bc00280e5029612941d383b102ce06b4347839d039a27547c6423f85620b0a0e6c9d5210e442408b81cc835b06b41ce89d5222106b60d68013022e275488b908f039b07d416241ad9f661e247cb414b885605440048825005a057c07284fd0cae130c0a581ad10ee195c0e6823f09063bd20e6c43b039a) (ReplayFast.packedGroup 6 0x115a0fdc519155a0c1c1ac87550dc106be1d284ad060a0a2c38a831506a213f4113825b045e06bc0fcceb10d163aca0d7c84923624092079c49b040a018428780f30bba3f4a032c37d0406048c030845709360cec032810182021a2c75990810f5642ca080d07f1d621eac85840fd8d163de2079c0610bea17743394065841212b2030c2d906fa16e410181af024617dc03084a5020211f407e831508ae1c54174830506762c641188ddd1d663dec85a90291e3242040ba921f10761c9c379828f178201943c184ff0faa0fac8da81f904a60ee40fd80f284631a2c7bc8f1720fe3ac46eb902702ea20ec419872712ca279c03284ff055e0aac3ea823107d60ee4079433b8bba0d72080c5b902460df41568479021e040419d8b190ae10d7633e90ae80c311ec23b845509fa018457f42d986fa16e4156800d0b8e42a2101c62d155a2c6410141af8b72048c0d8810706fa0ab41e685dd243e1c9c1ae879b0faa06bc25284bf098a09ec05d82d9081611e419d81010e2a1bf424e440b88fa04ba16cc5b9024617dc0068ead1eea42944198683054e1a4c2568289049a0b6483c41af8b7211dc0d7849504f5101612a855486bb06543148fd2835f11dc20283a6833b076c20584bf04f500360d7819d0019081655682038a320c1c0a982c8833b16b42da837d0406114c017851d03d20e3c2d482050b0a17941ae829d033900360d785ad0b6a0b1446283c9001a3aa484490710312422c90f87270e26105441687ed149500360d781270b5a0f24162841f0e4e1c6c2ee87ed103a3ddc75790ab0ce609543898415001a3f4c04b822f07d202e402680210101107e0d785ad0b6a23141be85dd110906be29c83cd024e06bc20f86950bba3d7234ac3cd035e107c2da85c10bba1a5c74f441f858a049c2da8ea30d323d920d7c1af0d2a02f40d78695058a049c2da869b083e3df234dc02f0b6a15ba34ac2c5024e07767db868b1f6906be1e685b50b821a540d785dd0c5a077433882c50b6a107c75a4695858a1a542f646998b821a5e316867103b91a562e083cd0c5a07742da8671805e06b416984a510f506be017921f04661e0c3cd81af107e1d4a29cc2c50a7219c2339d0ab0f563aba29cc5b5024e0b1433985390cfa1a2c344c263211919f634590ac8ce708ac2fa4671a046177480c45f5a0f6177483845398a72423a12cc5bd04b1040617e81008ac70c542b143618afe0d82102c2050d8916162da88dc82a3005c0a8425d84ba16122bcd27b0af10a4e0018292829716f40a544218bea1082335c381055914ee1c0800e8a3b16dc28e41458a7605120cdc0170e7503ce0cd80f2897b005c25e43bd897e0ef229cc5dd215d14367b789071e210d8629c81a108f108163638a09040a0d820b5c57f02d614340a746698d164112333c12d07bd18ae31584ac81370a3c04d86f28cc73ec43458fb28cc31a2c7c2465b9f3e19663458f9c8caf1a2c7d246538d1a1a3c7de43bd8b6a13141de40e186b220ac16a82bd01c1191e345913a8c83432c34590cc8c731a2c8934633808a3b02318c30b074518be2318ede85cf0b9c860462d955a14644158359060e041c16482d5054a1bbc0a9462b854e2172225c6b90895189e1da80150e4e207c3ea84a50f7a0d2a1c8c40d072118961df8edc8c3b1a2c766461b8d163ba230bc86d2371184e774868b1dcd183e74b868b1d2917b6777868b1dd9177e769868b1da9176689281271f45172625682090455171e2ee85958d1600e22b5c54d21ad159687f868b21f9157e8f592350b25157630d828682632f040989180842310541084557803a18422a6c68b21a9152636d85390de1146e88385138d164412265c68f07f71a348ab43ab849e4604289813117810e8e20d8ee286171a3c3468ef485cf1a2c8614155875646c208cc37d0231050e0e283e6820b41143459046814f145423d84c508f200142fe830b051a0e8c0d084cb07f60b9a03bc005058a0b9a02dc05b0a36195c02b837f00ee0c1c053814280b7016c28d86570bfa04140aa4547856221720aac30702aa15ac370415586b20c1c4c481548a27093c33e410580b6146c1bf807706b20c1c007810502a90d361da834c885f1a343d243e7825a0f8e1f183df87be41721f1c12d10710f7e345905e84db3a9c3458ea481b71c9c06d415b80a217f413683e307ce144c0ad426d80a210bc1ef815b04d914d630891108a430bf4144451782c2446a274cecd0d163b3a261c567108104b600a81f10259124e00e896484471e6c3c78222869f1b641a786de890f1a3487944858d1e45d2231c68d1dcd10d634685568867457c20ec68b22b90f4600e878485cf0bdc2cd85150bfa131417343ad802a07c421a430b9192166c262851505ee17f41468153034218ac20e84ca85cf0c2c29f86df05ce1b62151d12f052b1a2c89641f38d16432a0ecc8790f96065602781d881a70cb415240bf81a607640ee83a5051612b415384d7001210cc0f985a5052a02fc0ca429585160a9c0f9801d0329077614a83ac83b307640ee8433052a034c239801d075a0f4422b85bb0546103426c43d187660f4480a8413935a08821e8c01d0717060c38b41dd83ba034c2de845701a616e42198295030e0eb41c582a2875b40243459006871700542094295809e0a5406985b30716404c3478ffe8717))))) (q (q (q (ReplayFast.packedGroup 6 0x18b40068195023e415475090591ebe063c80e903d0562005c42e418fa07a16f40c3c0170ce1047e0ca800d023e061c0379155075a427a0c3c11f001a05b60968090826f04b4842411f801a0e342de81ad023e3b741a29107003a19c208fc00d077e00342de81ad094a00bc16982a70a2600744198656821b231406783050ab9039e1c285e481c7427c048c68b213901be755812d1d4100b608f850e801b00340168017002604e201dc01705b100b60068011005a16e40918281021a04dc10682a115a2167c2d68285074a0ba417e845d020e0b040ce875f0a3e09ac07380e3092a055c037827b0cea1b5423d84a50076005c274403b850a0a9c04881a7007605b40c3403b831e005c7ca8f8f007608b20d3c49b055605b60ba8b4b026504de006802d021a02b40968017020904362dc8123005e0b4c15d82b7006305b405b402d806200b4150849715a20a841428349054e0ba410685af0666167400680110b920b042a2845d020e069c28f819d09fa038c1178157021a06bc09b80171d3106be0ee87652312074c00b8188821b04343b481370556061e18b8186821b1fa43cc8593043a005c85f402d801a00c40e681af005a0f34086862d032906be0568011079a2a9c0ca810d094e13f40d7812d04a50436056812d12f2094c108810c8063003400883cd0b7a00bc0d682d30276117c55384a5054e07340ca822b02ea03ec3ab881d002a00c4129841501290b96753801d1d9d0b660098f308557005c7e74253802e410a00cc019003a006c7864019a08e006479a4235931e3cd2115c01512f1088e00b80131e35021e00a808683ef005481540ad802a02b20eec0171d51073600a80171d3d063e00b8f96821b005c82340ad802e4062006c0ad001a03762648aad0219003600680dd0c1d003605680eb01ba00340e381cd03ba047c0c741dd801a073428780dd031f063c3458ec5006a3bca0e6c0ad01ba0df42dc8629039a1a2c77785dd1d9d073606e80ad06fa16e43148eed0bba3b320cec2a10046174c142418f9de200d476140ef8f1e1e6c41740dd839a02b400681c701de06742f880dd023e07ec0c7841503ee07747ac41f784ae105490f885d105a07da0cec00d039a03bc0568205033a04347dd850f1eb210540eec3ab1f0d067610280ef039a02b4006810d0a1e0772086c75f099200b419984a7021a11dc106850b09da128a0c7c1211f0503be0e680ad001a071c07580ef0be207ec08f818f033a105412b86e7006a3f9a0cec12121e1063e00680ad01de0ac490f878f03a207bc047411f874a12b4182829905820d4412d40ef839a003428780ef001a0734287811e81df067401a80ee823f151c077d21f044643a42ee90be81bb132401684a7155a14440c784ed08aa129c288802d09922ab40c784770b5e0b14011811f01ba03ba0fbc6b30ca10736056800d038e0df42dc866b0c52048c101861904561c5417481cd243e1e6c3f3819c839b07340eed21f044619820e6c2b1039e17bc0c341af84ae164c2a987e502e646248de920a817f19244ca8598815b0034096826d015a0034096862d0ebe06bc05f81cd208502fe0d7862d0ebe0f3400680bf025a11ac1c68415075618ac7ad83e1241613f4153855e839b04b47b384c90246482c23b84b9054e11f424141af801a0f3431680bf02ea1c6c40e81af243e02b40968223009e40d20d7c4150ef102b6006812d04da16e4091800d025a06bc05681cd1ed61a2c7ca41cd825a071c2dc81230b92487c3c78223207240cc1588870815b16e4091812d015a035e7b5868b1ed102b61e6862d017e071c2dc81230b9204b405684a5243e035c1119038815b16e433583cd155a11ec23b80ad017e13f423e8727026a279c3ea815707d20e241d88293074d06be2dc81230cd6003409681c7079a1704162862d0c3202fc38a81af05d2411c7ae82b10bdd06be1e6862d017e186409681c70e2a0ba40d78f6b0d161b920d7c7270bde0734158906883570a2c1ca419da1861774876416782be0732030c5890b0212fc0b3400d801a01842de837d1632048c09d819d03ba18140e681ab0d1607dc77e41ab83ee3bea0cec061001a00bc09d85bd05a60df458c8203054e06b4252819d04a606ba0cec98f0355040e15b82bb0af208d405b400d80c20aac2de80cf033a048c00681030c1e0b947b58fbb05b23e1a172c68b1f723da47c282d984aa07f42b942af903220b42e786a50ca1040e0068061035a00bc2de82d302060df410183cd03b20a9c252867109d20abc3458ea70776104a157cea5131e104419b8e91051611f428142ab86fa01842de8203079a07640ce802f024614cc00681af0556183c16c868b1ed63eec1578f8685b33ee47b48f85055f08cc23642ab8b7a19c4155868b1d8a182475342ab9d4a1824761400d80c216f41be8203079a0764091800d0c2619c4331425380c216f433885dd09d108c604780b5053a0802104c31105490676030802f0b7a0b4c15b82bb035a12fc006837d0bee0ab424885b104120bd417286ef0ac6142c0ce4209805e16f416982b7057602da0cec899033906be2de81230bda19c40ee406180c2040684680f38d16423a032d0810d1641fa030c06100ca168c0fd875f01e6482c264802d057a168c0fd875f021a13b42b0845481e701942d1806101e606bc24d81fb0202) (ReplayFast.packedGroup 6 0x48c006863f026e075c82841dd85ba0a920ebc00d03631a2c8274047931e006c00082a914822efc08b84a5096a12ac13b81db08120ec41ea804700920fbc1f581b082e720e40b941d3860621820e7c321142209c207cc11701f22b2c29241b184fa1e820d7c7df0c2906b61f8861e82e7199c80f413782e604da0afc15f05661f8424441a78b6e117a0d2c5b703ad067600891ae82e7048c0828173002e061e1da839082ef17c423d8479069e14fc291417382e642f20a5c47b029611e20b9c1c50245052e252849e8287071481e413985f6283a09bc13720d904ce0b984a502b901860268060825f004c022412784a2074a091c83907bd047e20b8576821f105c44440fd89da125414d850281db42f40a1809081cb1a2c81440dd87660d7a06ac3b7103d02a6000881f23920c92048c0912051029e79284471d8902662ff82ce80ef003479582591e7d01862c9841504aa0264392402987d21c6c3b3881d02ea20ec09983cf02ae0cfc04a401989ea052a006c00d0932003400c84c908ee11f40538127123600a428d807700c24534215848080c3003400c84c91236049c053847708fa00a428d806100ee1a2c8a5835322a501de00c84c9014e00a40d680e280c300642648127014e06b423b847d0052146c86a90d120ea069486b4029801a00a41be8a4f00c20064006837d00ee02a41778019024e04b4264800d08ee11f423d84fd0052246c22a84ed09de04441d482a708120f643f2918901aa1a2c241906481ab41ac2ad906281530064264800d08ee11f40d6812706fa02a434590a920520bbc293828f1e3102a6053801909922ab40ca847708fa11ec27e81ad024e00341be9027214e04bc29382ef01521f4414581730ece197c143407780ee04b40684077803213240d6806480c3003400c84c908f613f40d681270052246c199806100ee0b9c1068455078213b41d4811108120a9c1ec87e5231203543458871222d035688a855b223901de00c84c9035a0402030c101025a041200cc00d0932039409180dd00ee01840768019220e41647d38f3d03e2455c147848b01a9006607680610246006406e837d01fa03742da8061001a00a4162812d0ade41a207ec0192186411c01a80bd0a2e447a076c11f01bb0034014837d149e0372072c00d005203b206ec06101ca0374091812d20ca3dac786890f20dd0376030812301fa0372072c061208e04b4030800d0052423c2de81ad05a612941538447046a3e5a06ec019211e42a48148f190e9a3dea030c00d00520df45278060817712ec23c4061801a126406e800d005202ec2da8387077a162c1b084c500c203940e3837d058a04b40d8850b021e15c41c98087056a11f417482fd05a20fd40bb843708fe03242fb83b10baa1a4c1c4824d0f9e1f448c491a11386087c7ad40dd81ba039205dc00d027211fc1e083cb0b16246c31680ba8273048c04380e5025a04e40c3819d08ee11f40d382b1006a120c83041a79ec60d4c7b3419d8c5a02ec0728123025a021c09c858b021e11f434590631e16176c7b441879e0e40cc11f8f5a827304e401a9042827304b48154123888e0032072c0e5023f003401485b5070e0ef42c58361098a129403b806106fa0b1428581b1021e0e4c16482b5010e11f417482fd02460b441fa850d027205dc21b847f019217dc1d885d50cde093408f821e82ef0a342cf8376827341ec2b79074824716d4014857505a50396072809101fb18b409140e58c5a039409180fc81cb039400e862d0d16048c00082a9001a00a41be804b0f86092478b8745214d02ee006804b005212fc262817705e602ea091c00d0096003401485bd05a60adc0d684c524f6064425f8579016e0a0c19682c90a1603d422182ea81cb1814345908d001a00a42de81ad05a61294153898f088e04e206ec12d0cd10246345902680df0394438402da2f21a2c8bb400d814e0034312806f005a16b42da800d06fa0e34093926f0cd6024406e85d91f163dfc00b803481bb0244037802d0b5a16d4335837d24de003406e81a7220d0376158819d0f1e487c00b8512805b048c06e81870122071c075802d0b721722016c18701d602440e3802d00dd061e091818701bb003406e8fa6830f048c04881c700de00341be80eb220e435c12781a70b7219ac31486190e2a0ba418b81871781069e86b9155062e00d40c3c2a1030d06768f589a921a5048e006819d0b72048c32b8091038e06742dc812306fa01bc314866b0c321c5417485c9001a0ac434581cf21a9067604881c700de00341be80dd031e11cc3af802d0cae05d415881c704de153412781e1094a11dc1fb86a714f1063e10185a303f5061e00d8f3c812302440068187213d02460068091030f01bc0b6ca87071e49ec05b40dd81ba01ba09bc68b20d5047e5ae838880df029c006806f023e3a8481e85b902463d7c09b901d02463d7c2e49059205e21f4427878e826f18b40ca85b9030d047e0068625001a01bc096811f02da427a08fc62d032a00542dc86710b72048c32b8fa680df003408f806f20aa40f400684c9035a4074093905308ee11f47508257090101be08f84c9035a0034037812d213501be08f84c9035a0034037811f099206b4093800d026e427c88383d1229904de006811f024e13240d6813708ee11f40969099025a003418f909c823f)) (q (ReplayFast.packedGroup 6 0x45c00e808d00a201742dd811b08be1c9c7c087e1096e139202ec5f9000a0074862805d04c205340c6812b032e3e647f7822f05d205d441d89ad148213f43c1881d106e0f948cf840907d2025402089d480a301440468ee3011a106c028c08d022e019c0e781d300a23eb4099916880a317f4401845f026616dc8ad801d00a2036a0e9c1cf00ce023408b801d06de43747c0845f0b6e1aec86c41cf80ce02340eb912f011a074c10981cf1f59074e7d681d321c1075e0468067023f0a5434585bd08be3eaa033c08d022e047c0eb8067003a016c8b483972005019e0eb801d21c20174300872700cd075e00e84b702530ed440f411f811a045c00e805b023e0dbc870819f22d2400c094912e833f16f4897411f811a045c08f868b00b600748969167200216f4094c02f018e09541538508823f1a2c1b790de811b023408b811f06fe046c0b785bb055a067c00e8727017a1f843ea81290b76117c7db817d1f66169c7de412987f204a20cfc01d0e4e02f43f085970251047e0028434811b067c08b830b023e075c08f81db06de49ec00e921f0f061a3c7dd82710119076e00e8727017a1f842cb868d007223242db88d883af105c099801d1276194a08fc36f003a075c08f90f11f0612bc22f881f0b6e0ecc871411f86de007408f845f0b6e1a3c35d90e6823f047c7c341d786de150c258801d0c89067e0cf830a83a70afc190802f0b7a074c14484490a6e09720cfc117033e10d40e4c5bd035f117c329419f80b600740cf868f086a1a3480a87170b7a00bc34680c7054e082c12a917c833f0dbc02d801d0002472434790cd1fce16f406382a7106612940ed846f1701063613085fb0f81062e3b986452205047e3ec811e82f315ec25b88132289056e144828b05d21952099c255082e21841748379026606320acc7730c8a434a0a6c02b057e15f208dc4d7001249ec2fb8261060a163c40641178a6a1844298411190f60762067c5bd019e0c142ff84ad144a0aec386832d050d03663ea83008157178475f40a9808a3baa053c40f230211c43b940a183de113a04cc2e902b1019e1da87e10faa0282031c21b1ff9015638f80670e0d011e0eb904c8067062c0a640318b7619aa00cc031003200cc2f885bd0206031a019c0310b7a072404c837d004e00cc02a806321b645948a1910b08be012c3e18fa900ee396c72e85bd004e022416982a7008d018e0198055006216f40e4809900c6433c85d845f07e23e042238f1f022e182c86f406380aa00cc01885bd03921ee412c853480ab00cc018801903c900ce02a8031006616f400c845f0dd2111c031868f1e9a45bc2f98fb680c716f401382d3042215e42cf828b033e1a7c2c2837702360d0a02ac0310b7a0264019805508be0224223806309661a3c05390e70be63e1a031c0310b7a009c16980330032026410885790b3e0a2c0cf82450b0a0ddc1a181ef0762018c2594055806200cc02a868f04b214c202ac0310b7a07242654033806200640eb85588063015405580a900660a8c10e83df006244448af916b0766104a018c21d0b76117c31e82bb04ce200c25b83df004e0b1c018868b02f24572055c033054602a42f88211015600cc06c811102b6155c20e84b70d1605e62a5910e822302a4055803301b217c4108811102b744448b4914922be45ac1d9840d035d04462f88211004e200c20e886108be0afc03a82f50b4a0a2c02587c3054a0b7c08884a507310476212828481570dfc01382ed015217c408e80ab01d613441bf817d06ce05e40f185790f2e0a9416f82e1078a13ec0ad41798be204742ce879124f60dfc0be805700b6009c2b68541080201ac31b411d804e080a055c033100a02a41bf82ef10c20bd403a82a503ba252447b80ab11d502a60198801015216ec22f84d1006605e4036873d03de18f415d85bb08be099c01382c70bee0f7c0fd8031044a442c8b284b7023a07c42a5915883e316ec15685c10b2900c601881f0844b08cc39e863d05760c6422e839d12c907ee7d08fa903f63e32054c033100200cc05482a282f300cc15140a98066036405491650466124c88840a980660364054868b0c22459c8b1817922b902a6013927b0b6e0b4c15b80b708ba1a2c3f7861122c613843274033886a05bc01985bb08be20e4054821d0d1e00543468fbd22420cd48ba42218bee154418c421d8bee1cf431e927b0d0216ac18c85790dde0ca431a40a9907202a4019411d911615e42a78283110e085444740a98d1e1cf40f7806d0bee099c013868d22f6455c0fd9120806700cc0b7408d80ea141c475403380660234347868d22ae45f425e9120811b17c4108868f0f220044346917522420ecc0544033907202343478033003a14c2019c11d043a00ca08ec2330d1a45f48ab840d023a24ec15f8fbc811b1e44008868f017a023210ec0750516218417486550119084601385b70407040c1694033a2f245440198fb683f700742dd823303f60fc43e48504835f06bc11041fb86f6477432741e583ae416a036c06d0f21036609b904a80ab015412f802703f6168c2db80d904520c8c17c80b7056e13cc0f241fb80aa097c01387430b1a0aec05b82f1050e0ca411241f1803a19ea0bcc3b3052d039e07385e680db015c218826702f2009c03680b082e305c423c41e1801a06c60d8905083af) (q (ReplayFast.packedGroup 6 0xbe014862d00c200a402e85bb08be00bc1c08043038a01dc0b0822b001a023434584db1f4e3ecc26c8f96811b3e547d28fb1081e136203bc5bb08be0714046868b00ed02367d38fb704c63e5a03bcf951f4a098c7da40438052018402e802f038a07642dd838100ee058402184b7002a024c8a680dd220d010e00a817510661c5c1539295050a03dc40f828b008646d203bc5bb00ee12dc00a80bd0126454203bc5bb002a1c9c05e80930fc21394880406782d611ec23c814f01be148a030c02900ba16ec22f802f023601847c3811b0b76117c3304061838a046c03084a5096e11ec86b84fd081e064c8c04061806216ec22f806100c7003437584fd0c8624a437d84a107b501860e2811b0ad50176014862d005e0174014875f00c249ec031806700e70afc47b8797016d019e7dd868b1f71018e20b81330c0a007432284a508ee11f41da84f880bb00a43af8061005e01540318067003a01748698f83081e069c26c90e280cf018c04690be80c7018c00e805d00ce0574252815880cf01147bf405d803a46cc02e4063811a3df4015845f02ba168c85c835700ee11d41a74061805218b4031801d00aa0184017802903b21c9c1cb87ed00ce129425b847b22aa13f40394067803a1c9c3ea8833054e0a24174883b09fa11e423e834a80c700a4316805500c200bc01481d900c6129425b847b09fa447c0ba8405220d018e0178055002a062a030c02900aa01840178063003a487c3c1805d21e2011486b405da4f6151402e4063811a430a030c02f005212dc03083cd081e204c3ee9225001a10fc25b80eb0c5a49ec1f681d90a8a05d432e8ab9155e0a9c3568285064e2ad2030c06700c200bc00e806280c3007401480eb00c1019e033809521720ffc8804063896e018c0ac4095805e12dc1b781f70c8a42fa033c02f00520154006843f0c0603ac316927b07da07642a2817500ce143c8694067896e105c55c86b307b901560e28028805f00a402a85bb08be003432d802900aa00bc0508067003a16ec22f800d070202541e68263227605848a091350126065404d8f3b003e0594074847d0a4e0a2c08e4067814200bc014805500ce003486685e104c214bc89d40a1805200bc0284095801a07148944067838a019a017c029005e0152034c15b050900be31681c5032a00bc2dd800d00d20054049d21f12ca1e6c04982a7050a0a2414582e9236a028410f4093845e1c6c40e87270fda05d441985ef094a085423d809309fa02e409a83d702ae2dd2034c11b03e5015606d801d0052003402a83cd087e18b43af8195012a0234034800d079a18b40ca927b227e15140634095a4f600340468095014e3e6c864802b08be1834430815d11ee098c2d184c1098e44dc0a4817f0c761b4c03b8478814f033c015845f10c205742d182e9014e161c27e847900ee0d3a067c00d0cb1025693d8545003a00340ba80cf082a025455c40db8052003487d801500aa00a41e6862d009e036c93d8545032a031e12a84150262031a06dc00d216d033e345913c818f105412a840506f213f417486dd0dc217c40a940a7811a00340f940958e3e489435886b301f5023625685ff020501a600690cc80ab01540148069005e071404640778a7e0afc165852280d3003403b8069225101de00680690c71017625683a5021a0c142ff81e300b901a6075801d00c3003428a82f70bfa166c321847d00d20b0a02ac029005e014600690fe805f00340e28638805301541d1802f0052015402881172292103c00e816280bb06ac113402f80ba00bc2dd805508be201202ec029096e045c00e877300a201543d6402f805e00a402a804f0fea200c09987ba805f0154014805102f2045c00e87d880530154030912f00c20154028805d00ee00bc014914880ef067c22f8fac805f045c02a806100ba0144017819f08be00748a4809503b220ac3d7802f06fa04944158055022e01dc2f880a6812b1eac8b4405d80ba438203bc02f04b20df48b18125013601da030c055023e014402a87ad00c2025414a80298bee16ec0758051022e0df401780c7054e0adc01481d910560494053c2a5009a20ac0b4832d061a08dc3da4029803a259438b8a37045e082c10a8028812b046c3fa406180a201543d6804f00c20a5402a8051022e007412c868b012a076441585bd005e0b4c15b837d22c6049408c8208812b1eac8b340618fea015602a830a80bb046c0674055822e007402a80a70129015608b80510d1e025402e805500c216ec0d7406180aa01847cf913f10c2215417481d90a02161a030c1c900ab10d400e80bd00c216ec4b2802f09521a340638039054e01540ec882b0516104202ac7170a02082c10a805480c31c5c907921f0f361c9c3f6868d22fa1eac03081d880bb1a3c02e811b090d0256347805107f5023689485bd08be3e9a033c11b21ad018e02c8111095901763478487019e10d2028c08d0746045c046805d00ce01441bf801d0e4e487c05e87d510361e0c8b2817d22be45ac1d983630df1014608b808d00a2017403385bb08be200c02d85f90b760dfc00e84b7012a0a2421182e90012018c41d842d113d025625b805b06fe0074153883300c735bc6b584e50fbe02540be8063200102567fd844b2001019e0288005011a44bc028808d000a0a5202ec08d00a2017408d90e080bb) (ReplayFast.packedGroup 6 0x14d40d480b90016122c1f8876d0d5502e60118031000214d41ce81a901722a0c35740b98d162a0c8b240ab844643642e290ba8153263401a87d522c2459c526910c8147132c3dc40a185fa027e2fb80a88003008c04f807b0001027e000868f0d1a45d43c49120800300040188801004212a404cc0310132026e3a587c48133008c1ce4001804200c440082a30866008c3f78013017e1c5c0c18000811b00840468309129222f443340858b5a0a6410381c280e30e4c4d284f080cf004c1c540498b22026a018c023006208141838af90a322ab42f884bb099a0b6a018c1c5006208ec19e40318092023c1fa81ef0062008c1118a870e2e46240e882a700e20a22024c0310046088c543804905ce01bc02b800d00cd01be15e8520809300c4006802304462a1c05381c7012a142c288809b0b220f041cf840705ce01bc0248067899e019a024c02100920314041406f80462a1c053800d006200840e3804b010a012426a80679e3a432c863831d219901261c085ad01921114342813f030100c60e28021004600c41ac882b009a2a9c57c8519155a0424266831b00cd00c654381c700de015c04f80230062005c543806f00ae003404c804901423cdc79c81671d1d028600681211da23b4c18e8ed4813313540184049950e01bc0108031002e0e040e380b700920fd414c8715013206f2018ca8700de015c0e38031013f023c028ca53016900c61c0800d0042027c02484e9006243f43458050806300c428d409f950e01bc02b800d0046027c79380130155027e0108a8700de008c05381c70e2a025417486d50dae142c288809b0b22101c051809f009602dc0428299045e028204fc213038e062410f879b013e487c01881508147164402b80a70042003405b8299147611142ce86230cda0a4c21e80a30a75015e01085ad00ae1112037c3810046071c17e8289050e0a9c15e809509fa01bc2d7808f048e2c640f78a530ba2074493b878f07d247741eb884f013f2604794406f8046008417e8289057a0254288850b013616441cf83c106aa0a9c143836b001a071c30c8a170b4617dc1a1820f038208bc04f806f0156003439380350fda1f548928adf226d02ae87f90f71f1207d430b406f85fa0a24153828706aa285c2fb809f057a0254288809b0b220f0430c85a30a160e7c1a1806f015600d439380d91e8d02ae05580350e4e03647d740ab850e0a2c14482a701f101be17e8289057a0254288809b0b220f0430c828706aa285c2d1850b073e17dc1a1806f1e5a3bdc0788f3480df0bf4143828b05120af415380f900dd027e04f89a6814f226c0b840a1850a0a9c4d38adb013f094401d409b801a249204ac479099a0182039c90308f501c617e80b680af0a6405b4049809646da000d21f0f1e0004154912f1dc6457c7a281f5076e03543828871009212947d682a700ad01be7c580451f25015e08a891c804701bc0e2806f06de083401181a905420a14153811700ae01c445e8073012a1e9a039c20d05420a1415385ad00461a3404a913280e30a8403883170c6101c608b8023041a0a8414282a7012a01c202bc117004608342d785ad00de0a8414282a715a2167c04a8071062e18bc02b80a700e61e3c09391710d1a456a038c5ad21b21a34466406f8142008c10685af0b5a01bc038809b05420a14153800d002e025489185dd2261026e011820d0b5a01bc03882a1050a0a9c56882e90352025404d90d922560c5c45e8ede81371a3421790e5117a026a04ac871012a1e3a038c06f022e00342b2406f814201c426a806e80e301bc10685ad0b4201c48609105222a00c476682ef224203c47ca40718d1601bc1508285054e08342d781530c321174038838d0b5a0c641e283b703ea0d943488b1a80e308342d6911680df08342d781a9022e027c05580b905420a14153806f00e21aba037c3f100dd02e610685ad090a4572055c09f228e1a3c8ab409f822e08342d685af0d1a1a2c04f916522be0a841f88285054e01ba04fc68d0f71023604682751292027c18440a98dfa01da053c05708620dca050c30515a1026e00b8bc1049e118a04ac1f50776066a049c1470381018e031917c811b0f4c046409182820702046c94906121c8c06540778a921b82039c0170699018e00b874a80c30034321405d8702063a02ac1372099006600c8028808f09b4023802902e5011e023804f01a1011e014800d036203b40488031881e057a017c137008d00a6014826d005e00c401481e0806300c40148055207e04dc2dd845f02863d7482384b7026e018c33540558052015409b85bb08be035a02ac02900aa017400b81370b7619ac0e290590e4e036434586e280bb005c207844080ab00a4018905f096e005c0944039802e0d7a018c029107100be0918029805218b4014802f24f600c43af80730c1d00c6014807700ba00bc02a81cd00621c9c05e84e901b200e403081a50c350186345806080ab00a4017805500ee0174046801d0c3a0b92046c727017a02340d2809301b23b5c0228ee481273b1c0228eca811b02a476c407780520154017809300ee0e04046811b1d6a3b1475c84b70a9602ac0b08ebc811b49ec2a2808c812700bc0e6408d811a18cc75c408d8bfe0e942568305021a0a2c0f1815480ef00340278eb680c302f4777405d805200bc021c00d0bbd)))) (q (q (ReplayFast.packedGroup 6 0x12404a859f0a160db492783130b8500b615f8068802f0014027803f03520004020802d215641ec021800b002e061c055402d870200b4050800a805b06a4002804f005a010c876868b21d500b6002802c80870ecc3b7841706e209543ed87df0cca20748d088290332025c392810f124209e418783390e1208e43cf848d253e28541a381ff055d0106002916d0d1645ba01fc627026d00f643082f500de0e3c05b403785f649e2002c005007a0014000801b000a0004006804309aa00da01ed27b046100de0028021007a17c40028381006e2c8c93d8084807b00f40028001006e422c0069083211e028c543817709fa1454071840d07b21f948d285691ede01bc02b403d800a00dc00685f1070216fc5914037800a00042f88381164616ec080400f809e0192002c037025a00140078100806f003c002809e801f00140068381001e008c056803720361c9c0b080d9204100ce0068042801f04b4002801b0d1602c2002d27b001e00142a2400f811e16ec93d8029009a06940e385f10066180c027800d070215e4081828b0f2e0a2405b82e907ea0a6c16f82e111da00bc0bb80a7049a144436983f3045e012c03c83c5033a003c48b81b300d619dc22686870efa1dfc05784bb1012209c8d080eb0432026c01e80b30116010401f8962807b085c05a80b9007a25844de899d03fa1ab426f8341014900f601e80cd0b9a3c8205cc52d163902ce1c180b30c9642fa05ac8e1122622bc48881fd048102ce214838304fe193485f408f809a00a42f883810846023c1338102811f0e042f8804d084649ec0f48221020500162dd800507020584059808f005102ce011800d00361a2c84b902921520bfc84740b1801a425c3139028808b191c89c4015802a189c022908a8157114407140a1804e293a04fc0232031024e05981eb03210246011848e811f01342dd87108093160c024408386d2027a03dc3690141019e019820480b7000402cc12d026d0136013802880871a2c84b4033804600cc083830715a2006403d40358d164202019c82b06b20b5402d83070be2024c02185af054a0064069836906560ca405584fd009a01642f583e900ce00cc043803501c623f4058801a80cf20ac1ac82d5054a0da4049801905810166026882b06b20b54183862101060f1c01982c080870d642f8830710560b5402180d30db60d54049801905820db4415835905aa01342f8806701c206dc1fe82a4808700042f880930086215403d4043811e17c40498367150e000402c830706b20c6493d813911fa010c58c80910b6a0e82048c24700020a442688bb3183a2d9410a80908163473429540ab8be20c1c2b14093860e146404986de8133000403b4091a0e641c47b681bb20ed01764158165009a0a6c14f84f7016d01460f6802880370144846809900363c5c02e90270122083204cc091004a42c404c83c9214d0266006909501ba4232048c00d212a423402e90270b5a00e4853405d80ba009485890b500ee42840068099212a429c00a81fd076e035490f86a710d50176856807721420174046c1c501c50176027868920fd009602e80e3004a0714850405da11a017425e909480bb0034028404387020df40464037826e406a015c01b0bb9002e02181c5012200a409d86250156002c779812f1d25002e055805d012200a43af800b0d1602c2005d27b071e00ac306807508320afc01b800a816302ac7788091005249ec2a28e95096e475427e8095041a028c1ed40ab89d2024401485f7030a184c01cc3b30071024601a81f880db01b401440858b5e0e3c0be8085012102a625b80d4814716bc106400b8216044c57182df0015026e23087d7162102661c08160812702ec23c847b099a0682046c36709a223f4148889c810b050410086ef07e5014e02980b080f7201c03bc68d0049019e2dd80770002019a03bc3e70b76019e02885bb0d1a018e34590a280a342d434790a080771454006847b05ee139c269857f0985009634790b4804704b40118001001a048a011c12d004600040d84023825a008c26a8024806b000409680468063092c2a79274804b00041f14023825a00040824013881a06b2005c2e3037d001e1c08025149d00162f88b4c8003071c00085af0be2001418284e3047a108412d828901fe0d4416b81a304e50016000808d000e05bc0038021000a00ec0058007800a00040188023000e091486790dd217602ac08c84bd2189001e0038005800217c405a829d0532004c2d986810009004e000808f038e0142002c0b705fa1bf433f8288800300041b7800502de018c002c02300ce01ec002806700261a3c346803522f9019e00280078062008c3f7803100460e74010809b0b5a00c4011839d006a456c8b38793221900160028007001500160038001000a00c401187ef054610cc4c687d500ce44441ba916a800300042ff84e3060a01dc04980850dfe1c3426e409386aa12b2042c30509c60e9414c809f016d0006000816f0002018e0188800802300840494001804200040038011007716b401d921f01de1a343478063223900ee2d68023007603bc4c0807a8023000400380310046021400887b901521fba042c001000e16b404c400782f6001c0428a87014202da000c03101460004005c0230a5201ec347868d0f1245d2000c03100461fbc01180310002) (q (ReplayFast.packedGroup 5 0x18402e839b09fa0934134871505d2008c0718763001d000e0018029009a0e04176800b070216ec156800300521cf40f7806d009a117c00285b10bae15e40ce84090516002404a84fd236a035c39391810fc2077c82c4009a36a0782001c57900060aec15b829d016d000e00585bb0c7a0a143cb82d3005200240018299054202dc01b8265014e079c0da807c8017002c0088289050a004c2db802680270714012805b01c60044142800500260a8409b800f002e00548554017804a016c00d80f3038a009402d80e300220a1400982a1026e00740c34013804a016c00d80050022004c00b802b026e01a401f402b80220a2417e879700ae002a00bc01105120bf43cb800b00ae0242009c02500b6071400980e2802b098c8454011838a009400b8137002200ac00a80e280270094002804f20f641f400990708057009402c8017801616b410680010022005c0718021088a0a7402b82bd012a13f4080800b0b5a08340008025000a00b420690ab00563c52016c02507b21f948d28614802f14540178011001616b4106802d057201c400b85a3057a003423c88e700e60cc425d853d037100be1fa802d057a1242016c0050075005e00585ad001a17a400b85e4802315e415d82830a8a00142ae82b700160044014804d0576069c2db802e804b00cc00580250b6e00b2019c00b004a0adc00880290b6e069c15d804d005e167c081402f80e202dc0058005005e075401983430bc6012422d84690396024a019c00d07820f0c22c84670b06014c474402f81ce22442f4401788ca005a016c289050a009e02882990181005e1e083c2801700cc02180170016009c002800d226e0714008912504c60152013c00d002e001402280330072002c00680330086005c1c080a1005e098c22886072245002e00680330086005c002838121ee43e487d90ff0cf201ac005804b0142009c3e1802f010e07f4793897d0efa20242e586a90d4e00b44c78f8880d7022401c4033802e00960068023212600cc0124043809e00343208017802e010c01cc0110051005e0218039002e01bc09b8027000a0e040ce8075017a01aa03ac381004e067400282bf00ea0a2414582e90caa13ac889406f80860e04050406ba236444c0548f908087008c00b81008083001401fc68b215d00f6000801a8073013c1738017809e00e401e801700b641e200bc039009e00f48718017007e04dc00e83b50296145420190d0807f013c01f81c521a100fe027838101423af41da835a807b00e4011803d00361a2c854403d802e004409b801d017900461c78021000a019c93d81c502a62a1c01e8147040204ec00881bd014e) (ReplayFast.packedGroup 3 0x404001804f04c600d2004c0230012000c00d80030d1602c484740098016003c04a8009000600141c08a4f00220a4c0a280830e2900461c08a4f0042002c0078095009200240258003000a17dc03d80670e2a0cbc36a809d075d003e004800b000a013c00785830872144423d8567002200c41ed820c8023007c1c082ed0096002c0028081013a17dc1d7400f80160014006807b08ba003c23b84d301fa02da007c0610006002c002805d00f61c5417484fd003e0024025804f092a03d421380c300fe0e6c0408157049a00c40008065043e1e6c121845680131144005804b000600141f482cd080e160c02484270186))) (q (ReplayFast.packedGroup 2 0x7e4002801b0d16003484790af001e3c62006c007008e0004001800d212d004600380470002000c0e280e30022006c00381f9001a2b441508285027a1a2c8479097087642a2008c00300020022007c05f23962932004c0410035001e0118005001211440038003003600fc001801b01ca000c005c01b01c6) (q (ReplayFast.packedGroup 1 0x6a4003816d000e0264001800100c600f2003c0030245001603b88070007008c0018009000607140058007008e0004001808d0022000c00380470002) (ReplayFast.packedGroup 0 0x23000a000400180188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36060 : (runProg 6 (evenMask 217) (s36060,get4 s36060 0) p36060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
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
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h88 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36060 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3733,(R Z7471 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1017,Z5072,Z1017,Z1017⟩,⟨(R u70 Z1960 70),Z5695,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2726 113),(R Z6485 u123 123),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z296 70),Z4212,(R Z7576 u123 123),(R u70 Z296 70)⟩,⟨(R u32 Z1221 32),Z5242,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,Z5837,Z2145,Z2145⟩,⟨Z2867,(R Z6680 u122 122),Z2867,Z2867⟩⟩,⟨⟨Z547,Z4850,(R Z7743 u98 98),Z547⟩,⟨(R u125 Z1508 125),Z5360,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3264,(R Z7199 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z743,Z4970,Z743,Z743⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R Z6342 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3493,Z7336,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3816,Z7495,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1070,Z5127,Z1070,Z1070⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨Z2772,(R (R Z6562 u98 98) u123 123),Z2772,Z2772⟩⟩,⟨⟨Z336,Z4732,(R Z7615 u122 122),Z336⟩,⟨(R u89 Z1341 89),Z5271,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2187 u98 98) u122 122),Z5869,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z2962,Z7087,Z2962,Z2962⟩⟩,⟨⟨(R Z612 u68 68),Z4879,(R (R (R Z7766 u98 98) u122 122) u123 123),(R Z612 u68 68)⟩,⟨(R u96 Z1546 96),Z5388,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R Z6226 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3324,Z7232,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4994,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1801,Z5557,Z1801,Z1801⟩,⟨(R u113 Z2509 113),Z6376,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7370,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3858,(R Z7526 u98 98),(R u4 Z160 4)⟩,⟨(R u70 Z1131 70),Z5164,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2027,Z5775,Z2027,Z2027⟩,⟨Z2795,Z6602,Z2795,Z2795⟩⟩,⟨⟨(R Z377 u6 6),Z4757,(R (R Z7649 u98 98) u122 122),(R Z377 u6 6)⟩,⟨(R Z1411 u123 123),Z5306,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2219,Z6114,Z2219,Z2219⟩,⟨Z3077,Z7114,Z3077,Z3077⟩⟩,⟨⟨Z652,Z4926,(R (R Z7794 u122 122) u123 123),Z652⟩,⟨(R u32 Z1579 32),Z5429,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z6270,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨(R Z932 u81 81),Z5020,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1865 u98 98),Z5580,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3615,Z7399,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,Z7553,(R u70 Z277 70)⟩,⟨Z1187,Z5202,Z1187,Z1187⟩,⟨(R u112 Z2070 112),Z5807,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2829,Z6638,Z2829,Z2829⟩⟩,⟨⟨Z505,Z4789,(R Z7671 u123 123),Z505⟩,⟨(R u96 Z1452 96),Z5338,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),Z6150,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7155 u122 122),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R Z695 u6 6),Z4942,Z7823,(R Z695 u6 6)⟩,⟨(R u32 Z1628 32),Z5486,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6312 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,Z7313,Z3434,Z3434⟩⟩,⟨⟨Z979,Z5051,Z979,Z979⟩,⟨Z1918,Z5649,Z1918,Z1918⟩,⟨Z2674,(R Z6454 u98 98),Z2674,Z2674⟩,⟨Z3651,Z7429,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7477 u123 123),(R u65 Z24 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z5076,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨Z2750,(R Z6536 u98 98),Z2750,Z2750⟩⟩,⟨⟨Z300,Z4384,(R Z7592 u98 98),Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5257,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2153,Z5849,Z2153,Z2153⟩,⟨(R Z2892 u88 88),(R Z6696 u123 123),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z558,Z4860,(R Z7748 u98 98),Z558⟩,⟨(R u125 Z1512 125),Z5367,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨Z2326,Z6200,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7205 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z749,Z4974,Z749,Z749⟩,⟨(R (R Z1736 u33 33) u50 50),Z5542,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6352,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,(R Z7353 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R Z7499 u123 123),(R u65 Z127 65)⟩,⟨(R Z1091 u81 81),Z5139,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2014,Z5752,Z2014,Z2014⟩,⟨Z2776,Z6574,Z2776,Z2776⟩⟩,⟨⟨Z345,Z4737,(R Z7621 u123 123),Z345⟩,⟨Z1368,Z5280,Z1368,Z1368⟩,⟨Z2198,Z5882,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z7097 u98 98),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z618,Z4904,(R Z7774 u123 123),Z618⟩,⟨(R u96 Z1556 96),Z5394,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z6242,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,(R Z7249 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z883,Z4999,Z883,Z883⟩,⟨Z1813,Z5561,Z1813,Z1813⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6384,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3534,Z7378,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3863,Z7531,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u70 Z1141 70),Z5186,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u48 Z2039 48),Z5787,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6612,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z470,Z4762,Z7656,Z470⟩,⟨(R u32 Z1420 32),Z5310,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨(R Z3103 u123 123),(R Z7130 u98 98),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z660,Z4930,(R Z7801 u123 123),Z660⟩,⟨(R u96 Z1599 96),Z5454,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6280,Z2401,Z2401⟩,⟨Z3394,(R Z7280 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z941,Z5028,Z941,Z941⟩,⟨(R Z1869 u68 68),Z5584,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2648,Z6424,Z2648,Z2648⟩,⟨Z3619,(R Z7408 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4012,(R Z7559 u123 123),(R u70 Z284 70)⟩,⟨Z1194,Z5212,Z1194,Z1194⟩,⟨(R u112 Z2076 112),Z5813,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z6646 u123 123),Z2833,Z2833⟩⟩,⟨⟨(R Z510 u73 73),Z4802,Z7678,(R Z510 u73 73)⟩,⟨Z1466,Z5344,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6158 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3181 u61 61),(R Z7161 u123 123),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u70 Z705 70),Z4946,(R Z7828 u123 123),(R u70 Z705 70)⟩,⟨(R u96 Z1643 96),Z5496,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z6320,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3446,(R Z7317 u122 122),Z3446,Z3446⟩⟩,⟨⟨(R Z985 u81 81),Z5056,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2678,Z6462,Z2678,Z2678⟩,⟨Z3666,(R Z7446 u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,(R Z7483 u122 122),Z35⟩,⟨(R (R Z1041 u68 68) u88 88),Z5082,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1991,Z5711,Z1991,Z1991⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6544 u98 98),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4536,Z7598,Z320⟩,⟨(R Z1328 u25 25),Z5263,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2161,Z5859,Z2161,Z2161⟩,⟨(R u57 Z2947 57),(R Z7050 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4865,(R (R Z7752 u98 98) u123 123),(R Z562 u73 73)⟩,⟨(R u32 Z1522 32),Z5375,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u125 Z2333 125),Z6208,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7217 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z773,Z4979,Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5546,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6363 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,(R Z7357 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3826,Z7505,(R Z139 u68 68)⟩,⟨Z1096,Z5145,Z1096,Z1096⟩,⟨Z2019,Z5757,Z2019,Z2019⟩,⟨Z2780,Z6582,Z2780,Z2780⟩⟩,⟨⟨Z349,Z4742,(R Z7627 u122 122),Z349⟩,⟨Z1380,Z5287,Z1380,Z1380⟩,⟨Z2204,Z5934,Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R Z7104 u122 122),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z634,Z4911,Z7782,Z634⟩,⟨(R u96 Z1561 96),Z5407,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R Z6254 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,(R Z7253 u98 98),Z3337,Z3337⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5004,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1818,Z5565,Z1818,Z1818⟩,⟨(R (R Z2574 u98 98) u122 122),(R Z6392 u122 122),(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩,⟨Z3566,(R Z7385 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3873,(R Z7537 u123 123),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1161,Z5194,Z1161,Z1161⟩,⟨(R u48 Z2047 48),Z5797,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6620 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z478,Z4770,Z7661,Z478⟩,⟨(R u32 Z1431 32),Z5327,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u123 123),Z6134,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u125 Z3140 125),Z7139,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨(R Z667 u73 73),Z4934,(R Z7810 u123 123),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z5470,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R Z6288 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3417,Z7295,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5032,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5608,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2661,Z6434,Z2661,Z2661⟩,⟨Z3635,Z7416,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4072,(R Z7568 u98 98),(R u70 Z288 70)⟩,⟨(R Z1198 u88 88),Z5225,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u57 Z2095 57),Z5824,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2837,Z6658,Z2837,Z2837⟩⟩,⟨⟨Z522,Z4816,(R Z7683 u123 123),Z522⟩,⟨(R u89 Z1497 89),Z5349,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z6170,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u122 122),(R Z7167 u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z720,Z4950,(R Z7837 u122 122),Z720⟩,⟨(R u96 Z1650 96),Z5503,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),Z6328,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3454,Z7323,Z3454,Z3454⟩⟩,⟨⟨(R u4 Z992 4),Z5062,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1930,Z5678,Z1930,Z1930⟩,⟨(R u125 (R u113 Z2712 113) 125),Z6470,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,⟨Z3675,Z7456,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7491 u98 98),(R u1 Z43 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5092,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1997,Z5724,Z1997,Z1997⟩,⟨Z2764,(R Z6554 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4612,Z7606,(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5267,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2183 u98 98) u122 122),Z5863,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7072 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z573 4),Z4874,(R (R Z7760 u98 98) u122 122),(R u4 Z573 4)⟩,⟨(R u32 Z1532 32),Z5379,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u125 Z2340 125),Z6218,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3320,(R Z7225 u123 123),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z5550,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z6370,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,Z7363,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3830,(R Z7510 u123 123),(R u4 Z155 4)⟩,⟨(R Z1121 u6 6),Z5152,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2023,Z5764,Z2023,Z2023⟩,⟨Z2784,(R Z6590 u122 122),Z2784,Z2784⟩⟩,⟨⟨Z353,Z4751,(R Z7644 u98 98),Z353⟩,⟨(R u89 Z1389 89),Z5291,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2210,Z6106,Z2210,Z2210⟩,⟨Z3054,Z7110,Z3054,Z3054⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4922,(R Z7788 u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5417,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z6262,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩,⟨⟨Z923,Z5014,Z923,Z923⟩,⟨Z1832,Z5573,Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6404,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7392 u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3877,(R Z7544 u123 123),(R u65 Z237 65)⟩,⟨Z1170,Z5198,Z1170,Z1170⟩,⟨(R u112 Z2061 112),Z5801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,Z6632,Z2822,Z2822⟩⟩,⟨⟨Z498,Z4778,Z7667,Z498⟩,⟨(R u96 Z1445 96),Z5333,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6142,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7147,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z677,Z4938,Z7818,Z677⟩,⟨(R u96 Z1607 96),Z5478,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z6300,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,(R Z7305 u123 123),Z3427,Z3427⟩⟩,⟨⟨Z969,Z5036,Z969,Z969⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5618,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2670,(R Z6440 u122 122),Z2670,Z2670⟩,⟨Z3644,(R Z7424 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z4128,Z7572,(R u70 Z292 70)⟩,⟨(R u32 Z1215 32),Z5232,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5833,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2841,(R Z6666 u123 123),Z2841,Z2841⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4822,(R Z7736 u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1503 89),Z5356,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2287 112),Z6180,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,Z7181,Z3236,Z3236⟩⟩,⟨⟨Z739,Z4966,(R Z7844 u123 123),Z739⟩,⟨(R u96 Z1657 96),Z5508,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2463 48),Z6336,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3462,(R Z7329 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z1002,Z5067,Z1002,Z1002⟩,⟨(R Z1950 u6 6),Z5684,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2719 113),Z6480,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3706,(R Z7466 u123 123),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7472 u123 123),(R u65 Z19 65)⟩,⟨Z1019,Z5073,Z1019,Z1019⟩,⟨(R u70 Z1966 70),Z5696,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2734,(R Z6486 u123 123),Z2734,Z2734⟩⟩,⟨⟨(R u70 Z297 70),Z4216,(R Z7588 u98 98),(R u70 Z297 70)⟩,⟨(R u89 Z1281 89),Z5252,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2146,Z5840,Z2146,Z2146⟩,⟨Z2869,(R Z6684 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z548,Z4851,(R Z7744 u98 98),Z548⟩,⟨(R u89 Z1509 89),Z5362,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2316 u61 61),(R Z6194 u98 98),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7200 u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z746,Z4971,Z746,Z746⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z6343 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,Z7339,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,Z7496,(R u65 Z69 65)⟩,⟨Z1082,Z5128,Z1082,Z1082⟩,⟨Z2009,Z5745,Z2009,Z2009⟩,⟨Z2773,(R (R Z6564 u98 98) u123 123),Z2773,Z2773⟩⟩,⟨⟨Z342,Z4733,(R Z7616 u123 123),Z342⟩,⟨Z1350,Z5272,Z1350,Z1350⟩,⟨(R (R Z2188 u98 98) u122 122),Z5870,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨Z2965,Z7090,Z2965,Z2965⟩⟩,⟨⟨(R Z613 u68 68),Z4900,Z7770,(R Z613 u68 68)⟩,⟨(R u96 Z1547 96),Z5389,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R Z6228 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3325,(R Z7235 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4995,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3530,Z7373,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3859,(R Z7527 u98 98),(R u4 Z161 4)⟩,⟨(R u70 Z1138 70),Z5183,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2028,Z5776,Z2028,Z2028⟩,⟨Z2796,Z6604,Z2796,Z2796⟩⟩,⟨⟨(R u70 Z383 70),Z4758,(R (R Z7650 u98 98) u123 123),(R u70 Z383 70)⟩,⟨Z1413,Z5307,Z1413,Z1413⟩,⟨Z2224,Z6116,Z2224,Z2224⟩,⟨Z3078,(R Z7115 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z653,Z4927,Z7798,Z653⟩,⟨(R u32 Z1580 32),Z5430,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6272,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3388,(R Z7275 u122 122),Z3388,Z3388⟩⟩,⟨⟨(R Z933 u81 81),Z5021,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5581,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2645,Z6418,Z2645,Z2645⟩,⟨Z3616,(R Z7401 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3883,(R Z7554 u122 122),(R u70 Z281 70)⟩,⟨Z1189,Z5203,Z1189,Z1189⟩,⟨(R u112 Z2071 112),Z5809,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2830,Z6640,Z2830,Z2830⟩⟩,⟨⟨(R Z506 u73 73),Z4790,Z7674,(R Z506 u73 73)⟩,⟨(R u96 Z1456 96),Z5339,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),Z6152,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,(R Z7156 u123 123),Z3158,Z3158⟩⟩,⟨⟨(R Z697 u6 6),Z4943,(R Z7824 u122 122),(R Z697 u6 6)⟩,⟨(R u32 Z1629 32),Z5487,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),Z6314,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,Z7314,Z3437,Z3437⟩⟩,⟨⟨Z980,Z5053,Z980,Z980⟩,⟨Z1920,Z5652,Z1920,Z1920⟩,⟨Z2675,(R Z6456 u98 98),Z2675,Z2675⟩,⟨Z3661,Z7430,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,Z7479,(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),Z5077,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1980,Z5706,Z1980,Z1980⟩,⟨Z2754,(R Z6538 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z308,Z4400,(R Z7593 u98 98),Z308⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨Z2156,Z5852,Z2156,Z2156⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z6704 u122 122) u123 123),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R Z559 u73 73),Z4861,(R Z7749 u98 98),(R Z559 u73 73)⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,⟨(R u125 Z2327 125),Z6202,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7212 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z761,Z4976,Z761,Z761⟩,⟨(R (R Z1737 u33 33) u50 50),Z5543,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6354,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R Z7354 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7502 u98 98),(R u65 Z128 65)⟩,⟨(R Z1093 u81 81),Z5140,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2015,Z5753,Z2015,Z2015⟩,⟨Z2777,Z6576,Z2777,Z2777⟩⟩,⟨⟨Z346,Z4739,Z7623,Z346⟩,⟨Z1370,Z5283,Z1370,Z1370⟩,⟨Z2199,Z5887,Z2199,Z2199⟩,⟨Z3005,Z7099,Z3005,Z3005⟩⟩,⟨⟨Z621,Z4905,Z7776,Z621⟩,⟨(R u96 Z1557 96),Z5399,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z6244,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R Z7250 u98 98),Z3331,Z3331⟩⟩,⟨⟨Z894,Z5000,Z894,Z894⟩,⟨Z1814,Z5562,Z1814,Z1814⟩,⟨(R u113 Z2549 113),Z6386,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R Z7380 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3864,Z7532,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1143 u88 88),Z5189,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u48 Z2041 48),Z5788,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6614,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4763,(R Z7657 u122 122),Z471⟩,⟨(R u32 Z1424 32),Z5312,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2236 u123 123),Z6124,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3104 u122 122),(R Z7133 u98 98),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z664,Z4931,(R Z7805 u122 122),Z664⟩,⟨(R u96 Z1600 96),Z5464,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R Z6282 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R Z7284 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5029,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5585,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6428,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3620,(R Z7409 u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z4056,(R Z7561 u122 122),(R u70 Z285 70)⟩,⟨(R Z1195 u88 88),Z5216,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨Z2834,(R Z6648 u123 123),Z2834,Z2834⟩⟩,⟨⟨Z512,Z4804,(R Z7679 u122 122),Z512⟩,⟨Z1480,Z5345,Z1480,Z1480⟩,⟨(R u112 Z2274 112),(R Z6160 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u61 61),Z7163,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R u70 Z706 70),Z4947,(R (R Z7830 u122 122) u123 123),(R u70 Z706 70)⟩,⟨(R u96 Z1644 96),Z5498,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),Z6321,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3447,(R Z7318 u123 123),Z3447,Z3447⟩⟩,⟨⟨(R Z986 u81 81),Z5057,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1925,Z5668,Z1925,Z1925⟩,⟨Z2679,Z6464,Z2679,Z2679⟩,⟨Z3668,(R (R Z7450 u98 98) u122 122),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R Z7484 u123 123),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1042,Z5083,Z1042,Z1042⟩,⟨Z1992,Z5712,Z1992,Z1992⟩,⟨(R Z2758 u53 53),(R Z6546 u98 98),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4556,Z7601,(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5264,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2162,Z5860,Z2162,Z2162⟩,⟨(R u57 Z2949 57),(R Z7051 u123 123),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4866,(R Z7754 u98 98),(R Z564 u73 73)⟩,⟨(R u32 Z1523 32),Z5376,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u125 Z2335 125),Z6210,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3317,Z7220,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4981,Z774,Z774⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6364 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,(R Z7358 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3827,Z7506,(R u4 Z152 4)⟩,⟨Z1102,Z5146,Z1102,Z1102⟩,⟨Z2020,Z5758,Z2020,Z2020⟩,⟨Z2781,Z6584,Z2781,Z2781⟩⟩,⟨⟨Z350,Z4743,(R Z7628 u123 123),Z350⟩,⟨(R Z1381 u25 25),Z5288,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2205,(R Z5942 u122 122),Z2205,Z2205⟩,⟨(R u57 Z3012 57),(R Z7105 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4913,(R Z7784 u122 122),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,Z5412,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z6256 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,(R (R Z7254 u98 98) u122 122),Z3339,Z3339⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5006,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1821,Z5566,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z6394 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,(R Z7386 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3874,Z7540,(R u65 Z231 65)⟩,⟨Z1162,Z5195,Z1162,Z1162⟩,⟨(R u48 Z2048 48),Z5798,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2817,(R Z6622 u123 123),Z2817,Z2817⟩⟩,⟨⟨(R Z480 u9 9),Z4773,Z7663,(R Z480 u9 9)⟩,⟨(R u32 Z1432 32),Z5330,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u123 123),Z6136,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u125 Z3141 125),(R Z7142 u122 122),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R Z669 u73 73),Z4935,(R Z7812 u122 122),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z5473,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),Z6294,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3420,(R Z7297 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5033,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5610,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2664,Z6436,Z2664,Z2664⟩,⟨Z3639,Z7418,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4084,Z7569,(R u70 Z289 70)⟩,⟨(R Z1199 u88 88),Z5227,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5825,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2838,Z6660,Z2838,Z2838⟩⟩,⟨⟨Z531,Z4818,(R (R Z7685 u122 122) u123 123),Z531⟩,⟨(R u89 Z1498 89),Z5351,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),Z6174,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7168 u123 123),Z3211,Z3211⟩⟩,⟨⟨Z724,Z4951,(R Z7838 u123 123),Z724⟩,⟨(R u96 Z1651 96),Z5504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z6330,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,Z7325,Z3455,Z3455⟩⟩,⟨⟨Z993,Z5063,Z993,Z993⟩,⟨Z1932,Z5679,Z1932,Z1932⟩,⟨(R u113 Z2713 113),Z6472,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,(R Z7458 u122 122),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3800,Z7492,(R u1 Z44 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5104,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2002,Z5727,Z2002,Z2002⟩,⟨Z2768,(R Z6556 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z331,Z4620,Z7608,Z331⟩,⟨(R u89 Z1336 89),Z5268,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R Z2184 u98 98),Z5864,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u57 Z2956 57),(R Z7079 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z574 4),Z4875,(R (R Z7761 u98 98) u123 123),(R u4 Z574 4)⟩,⟨(R u32 Z1533 32),Z5380,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u125 Z2341 125),Z6220,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3321,(R Z7228 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4991,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,Z5551,Z1798,Z1798⟩,⟨(R u112 Z2487 112),Z6371,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,Z7366,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3831,(R Z7522 u98 98),(R u4 Z156 4)⟩,⟨(R u70 Z1127 70),Z5154,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2024,Z5765,Z2024,Z2024⟩,⟨Z2785,(R Z6592 u122 122),Z2785,Z2785⟩⟩,⟨⟨(R u4 Z359 4),Z4752,(R Z7645 u98 98),(R u4 Z359 4)⟩,⟨(R u89 Z1397 89),Z5303,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2211,Z6108,Z2211,Z2211⟩,⟨Z3055,Z7111,Z3055,Z3055⟩⟩,⟨⟨Z646,Z4923,(R Z7789 u123 123),Z646⟩,⟨(R u32 Z1576 32),Z5422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6264,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,(R Z7263 u123 123),Z3357,Z3357⟩⟩,⟨⟨Z927,Z5016,Z927,Z927⟩,⟨(R u4 Z1834 4),Z5574,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2614 113),(R Z6410 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3595,(R Z7393 u123 123),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3878,Z7548,(R u65 Z238 65)⟩,⟨Z1173,Z5199,Z1173,Z1173⟩,⟨(R u112 Z2064 112),Z5803,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,Z6633,Z2823,Z2823⟩⟩,⟨⟨Z499,Z4779,Z7668,Z499⟩,⟨(R u96 Z1446 96),Z5334,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6144,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7149 u122 122),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨Z678,Z4939,Z7819,Z678⟩,⟨(R u96 Z1608 96),Z5479,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z6302,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,Z7308,Z3430,Z3430⟩⟩,⟨⟨Z970,Z5042,Z970,Z970⟩,⟨Z1899,Z5621,Z1899,Z1899⟩,⟨Z2671,(R Z6442 u123 123),Z2671,Z2671⟩,⟨Z3645,Z7425,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4148,Z7573,(R u70 Z293 70)⟩,⟨(R u32 Z1216 32),Z5233,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5834,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2864,(R Z6668 u123 123),Z2864,Z2864⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4843,(R Z7737 u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1504 89),Z5357,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2292,Z6182,Z2292,Z2292⟩,⟨(R u125 Z3251 125),(R Z7185 u122 122),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z740,Z4967,(R (R Z7846 u122 122) u123 123),Z740⟩,⟨(R u96 (R Z1658 u88 88) 96),Z5511,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u48 Z2466 48),(R Z6338 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,(R Z7330 u123 123),Z3488,Z3488⟩⟩,⟨⟨Z1004,Z5069,Z1004,Z1004⟩,⟨Z1953,Z5686,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6481 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,Z7468,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7474,(R u65 Z20 65)⟩,⟨Z1024,Z5074,Z1024,Z1024⟩,⟨(R u70 Z1970 70),Z5697,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2748,(R Z6488 u123 123),Z2748,Z2748⟩⟩,⟨⟨(R u70 Z298 70),Z4236,(R Z7589 u98 98),(R u70 Z298 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5253,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2150,Z5847,Z2150,Z2150⟩,⟨(R Z2890 u88 88),(R Z6692 u122 122),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z555,Z4852,(R (R Z7745 u98 98) u122 122),Z555⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5363,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R Z2318 u61 61),(R Z6196 u98 98),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7202,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z747,Z4972,Z747,Z747⟩,⟨(R Z1734 u33 33),Z5531,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2475 112),(R Z6344 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,(R Z7340 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,Z7497,(R u65 Z125 65)⟩,⟨(R Z1089 u81 81),Z5137,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨Z2774,Z6570,Z2774,Z2774⟩⟩,⟨⟨Z343,Z4734,Z7618,Z343⟩,⟨(R Z1359 u122 122),Z5274,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7092 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z616 u68 68),Z4901,Z7772,(R Z616 u68 68)⟩,⟨(R u96 Z1548 96),Z5391,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6234,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z7236 u123 123),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4996,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1809,Z5559,Z1809,Z1809⟩,⟨(R u113 Z2513 113),Z6380,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z7374 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3860,(R (R Z7528 u98 98) u122 122),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1139,Z5184,Z1139,Z1139⟩,⟨Z2029,Z5778,Z2029,Z2029⟩,⟨Z2797,Z6606,Z2797,Z2797⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4759,Z7653,(R (R Z404 u68 68) u88 88)⟩,⟨(R u32 Z1414 32),Z5308,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨(R (R Z3099 u122 122) u123 123),(R Z7116 u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z654,Z4928,Z7799,Z654⟩,⟨(R u32 Z1581 32),Z5448,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6276,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,(R Z7276 u123 123),Z3392,Z3392⟩⟩,⟨⟨(R Z934 u81 81),Z5025,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5582,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2646,Z6420,Z2646,Z2646⟩,⟨Z3617,Z7402,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3885,(R Z7555 u123 123),(R u70 Z282 70)⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨(R u112 Z2073 112),Z5811,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2831,(R Z6642 u122 122),Z2831,Z2831⟩⟩,⟨⟨(R Z507 u73 73),Z4792,(R Z7675 u122 122),(R Z507 u73 73)⟩,⟨(R u96 Z1457 96),Z5340,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z6154,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,Z7159,Z3176,Z3176⟩⟩,⟨⟨(R u70 Z702 70),Z4944,(R Z7825 u123 123),(R u70 Z702 70)⟩,⟨(R u32 Z1635 32),Z5488,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2432 112),Z6316,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3443,Z7315,Z3443,Z3443⟩⟩,⟨⟨(R Z983 u81 81),Z5054,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1922,Z5665,Z1922,Z1922⟩,⟨Z2676,Z6458,Z2676,Z2676⟩,⟨Z3663,(R Z7431 u122 122),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7480 u122 122),(R u65 Z30 65)⟩,⟨(R (R Z1038 u68 68) u88 88),Z5078,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6540 u98 98),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4512,(R (R Z7594 u98 98) u122 122),Z309⟩,⟨Z1325,Z5260,Z1325,Z1325⟩,⟨Z2158,Z5857,Z2158,Z2158⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7043 u98 98),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z560 u73 73),Z4862,(R Z7750 u98 98),(R Z560 u73 73)⟩,⟨(R u32 Z1520 32),Z5373,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z6204,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7213 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z771,Z4977,Z771,Z771⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6356,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R Z7355 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,Z7503,(R u65 Z129 65)⟩,⟨(R Z1094 u81 81),Z5143,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2016,Z5754,Z2016,Z2016⟩,⟨Z2778,Z6578,Z2778,Z2778⟩⟩,⟨⟨Z347,Z4740,(R Z7624 u122 122),Z347⟩,⟨Z1377,Z5284,Z1377,Z1377⟩,⟨Z2202,Z5895,Z2202,Z2202⟩,⟨Z3006,Z7101,Z3006,Z3006⟩⟩,⟨⟨Z622,Z4907,(R Z7779 u122 122),Z622⟩,⟨(R u96 Z1558 96),Z5404,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z6246,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R Z7251 u98 98),Z3333,Z3333⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5001,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1815,Z5563,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,(R Z7381 u123 123),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3866,Z7535,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1148,Z5192,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z5792,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6616,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z4766,(R Z7658 u123 123),Z472⟩,⟨(R u32 Z1426 32),Z5324,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,(R Z6130 u98 98),Z2237,Z2237⟩,⟨(R u125 Z3133 125),(R (R Z7134 u98 98) u122 122),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R Z665 u73 73),Z4932,(R Z7806 u123 123),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5466,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z6284 u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z7285 u123 123),Z3397,Z3397⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5030,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z6430,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,Z7411,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4060,(R Z7562 u123 123),(R u70 Z286 70)⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2084,Z5815,Z2084,Z2084⟩,⟨Z2835,Z6654,Z2835,Z2835⟩⟩,⟨⟨Z518,Z4807,(R Z7680 u123 123),Z518⟩,⟨(R (R Z1488 u25 25) u61 61),Z5346,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨(R u112 Z2275 112),(R Z6162 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z7164 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u70 Z714 70),Z4948,(R Z7834 u122 122),(R u70 Z714 70)⟩,⟨(R u96 Z1646 96),Z5499,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6322,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨(R Z988 u81 81),Z5058,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1927,Z5669,Z1927,Z1927⟩,⟨Z2680,Z6466,Z2680,Z2680⟩,⟨Z3670,(R (R Z7451 u98 98) u123 123),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3764,(R (R Z7486 u122 122) u123 123),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1044,Z5085,Z1044,Z1044⟩,⟨Z1993,Z5714,Z1993,Z1993⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6548 u98 98),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4560,(R Z7602 u122 122),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5265,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2166,Z5861,Z2166,Z2166⟩,⟨(R u57 Z2950 57),(R Z7065 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z565,Z4871,(R (R Z7756 u98 98) u122 122),Z565⟩,⟨(R u32 Z1530 32),Z5377,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u125 Z2338 125),Z6212,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3318,Z7223,Z3318,Z3318⟩⟩,⟨⟨Z775,Z4983,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5548,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6366,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,(R (R Z7359 u98 98) u122 122),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3828,Z7508,(R u4 Z153 4)⟩,⟨(R Z1116 u6 6),Z5147,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z2021,Z5759,Z2021,Z2021⟩,⟨Z2782,Z6586,Z2782,Z2782⟩⟩,⟨⟨Z351,Z4744,(R (R Z7630 u122 122) u123 123),Z351⟩,⟨Z1385,Z5289,Z1385,Z1385⟩,⟨Z2208,Z6102,Z2208,Z2208⟩,⟨(R u57 Z3015 57),(R Z7108 u98 98),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4916,(R Z7785 u123 123),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5414,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6258,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R (R Z7255 u98 98) u123 123),Z3341,Z3341⟩⟩,⟨⟨Z920,Z5007,Z920,Z920⟩,⟨(R u4 Z1822 4),Z5568,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2604 113),(R Z6396 u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,(R Z7389 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,Z7542,(R u65 Z232 65)⟩,⟨Z1164,Z5196,Z1164,Z1164⟩,⟨(R u48 Z2050 48),Z5799,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2820,(R Z6624 u123 123),Z2820,Z2820⟩⟩,⟨⟨(R Z483 u9 9),Z4774,(R Z7664 u122 122),(R Z483 u9 9)⟩,⟨(R u96 Z1440 96),Z5331,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u123 123),Z6138,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u125 Z3147 125),(R Z7143 u123 123),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R Z670 u73 73),Z4936,(R Z7813 u123 123),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z5476,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z6296,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩,⟨⟨Z967,Z5034,Z967,Z967⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5611,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2666,(R Z6438 u122 122),Z2666,Z2666⟩,⟨Z3641,(R Z7420 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4092,Z7570,(R u70 Z290 70)⟩,⟨(R u32 Z1206 32),Z5230,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,Z5827,Z2110,Z2110⟩,⟨Z2839,(R Z6662 u122 122),Z2839,Z2839⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4820,(R Z7734 u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5353,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u112 Z2285 112),Z6176,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u61 61),(R (R Z7170 u122 122) u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z735,Z4957,(R (R Z7840 u122 122) u123 123),Z735⟩,⟨(R u96 Z1653 96),Z5505,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2459 48),Z6332,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩,⟨⟨(R u4 Z999 4),Z5064,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1946 u6 6),Z5681,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u113 Z2714 113),Z6476,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7459 u123 123),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3810,Z7493,(R u1 Z45 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5105,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2004,Z5732,Z2004,Z2004⟩,⟨Z2770,(R (R Z6558 u98 98) u122 122),Z2770,Z2770⟩⟩,⟨⟨Z332,Z4652,(R Z7609 u122 122),Z332⟩,⟨(R u89 Z1338 89),Z5269,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2185 u122 122),Z5865,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2958,(R Z7080 u123 123),Z2958,Z2958⟩⟩,⟨⟨Z588,Z4877,(R (R Z7763 u98 98) u122 122),Z588⟩,⟨(R u32 Z1534 32),Z5381,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R Z6222 u122 122),Z2343,Z2343⟩,⟨Z3322,Z7229,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4992,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5555,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z6372,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R Z7367 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3832,(R Z7523 u98 98),(R u4 Z158 4)⟩,⟨Z1128,Z5156,Z1128,Z1128⟩,⟨Z2025,Z5767,Z2025,Z2025⟩,⟨Z2786,(R Z6594 u123 123),Z2786,Z2786⟩⟩,⟨⟨(R u4 Z360 4),Z4753,(R Z7647 u98 98),(R u4 Z360 4)⟩,⟨(R u89 Z1398 89),Z5304,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2214,Z6110,Z2214,Z2214⟩,⟨Z3056,Z7112,Z3056,Z3056⟩⟩,⟨⟨Z647,Z4924,(R Z7791 u122 122),Z647⟩,⟨(R u32 Z1577 32),Z5423,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6266,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,(R Z7270 u123 123),Z3359,Z3359⟩⟩,⟨⟨(R Z930 u81 81),Z5018,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1850,Z5576,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6412 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R (R Z7395 u122 122) u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3879,(R Z7549 u122 122),(R u65 Z239 65)⟩,⟨Z1185,Z5200,Z1185,Z1185⟩,⟨(R u112 Z2065 112),Z5804,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2827,Z6635,Z2827,Z2827⟩⟩,⟨⟨Z501,Z4782,Z7669,Z501⟩,⟨(R u96 Z1450 96),Z5336,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z6146,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7150 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z692 u6 6),Z4940,(R Z7820 u122 122),(R Z692 u6 6)⟩,⟨Z1624,Z5480,Z1624,Z1624⟩,⟨(R u112 Z2428 112),Z6304,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R Z7310 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z971,Z5044,Z971,Z971⟩,⟨Z1900,Z5624,Z1900,Z1900⟩,⟨Z2672,(R Z6443 u123 123),Z2672,Z2672⟩,⟨Z3647,Z7427,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z4172,Z7574,(R u70 Z294 70)⟩,⟨(R u32 Z1218 32),Z5236,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z5835,Z2136,Z2136⟩,⟨Z2865,Z6674,Z2865,Z2865⟩⟩,⟨⟨Z543,Z4846,(R (R Z7738 u98 98) u122 122),Z543⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5358,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨(R u125 Z3252 125),(R Z7186 u123 123),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z741,Z4968,(R (R Z7849 u122 122) u123 123),Z741⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5524,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R Z6340 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,(R Z7333 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z1005 4),Z5070,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u70 Z1954 70),Z5692,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6482 u122 122),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3710,Z7469,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7476 u122 122),(R u65 Z23 65)⟩,⟨Z1030,Z5075,Z1030,Z1030⟩,⟨(R Z1971 u98 98),Z5702,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2749,(R Z6534 u98 98),Z2749,Z2749⟩⟩,⟨⟨(R u70 Z299 70),Z4348,(R Z7590 u98 98),(R u70 Z299 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5255,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2151,Z5848,Z2151,Z2151⟩,⟨(R Z2891 u88 88),(R Z6694 u123 123),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z557,Z4854,(R (R Z7746 u98 98) u123 123),Z557⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5366,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R Z2319 u61 61),Z6198,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7203,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z748,Z4973,Z748,Z748⟩,⟨(R (R Z1735 u33 33) u50 50),Z5537,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6350,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,(R Z7341 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R Z7498 u122 122),(R u65 Z126 65)⟩,⟨(R Z1090 u81 81),Z5138,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2013,Z5749,Z2013,Z2013⟩,⟨Z2775,Z6572,Z2775,Z2775⟩⟩,⟨⟨Z344,Z4736,(R Z7620 u122 122),Z344⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨Z2193,Z5872,Z2193,Z2193⟩,⟨(R u57 Z3002 57),(R Z7093 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z617 u68 68),Z4903,(R Z7773 u122 122),(R Z617 u68 68)⟩,⟨(R u96 Z1549 96),Z5393,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6238,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3327,(R Z7248 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4997,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1812,Z5560,Z1812,Z1812⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3533,(R Z7375 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3861,(R (R Z7529 u98 98) u123 123),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u70 Z1140 70),Z5185,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u48 Z2035 48),Z5785,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,Z6608,Z2807,Z2807⟩⟩,⟨⟨Z459,Z4760,Z7654,Z459⟩,⟨(R u32 Z1419 32),Z5309,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6120,Z2228,Z2228⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7129 u98 98),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z658,Z4929,(R Z7800 u122 122),Z658⟩,⟨(R u32 Z1582 32),Z5453,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6278,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7279,Z3393,Z3393⟩⟩,⟨⟨Z936,Z5027,Z936,Z936⟩,⟨(R (R Z1868 u68 68) u98 98),Z5583,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3618,Z7407,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3886,(R Z7558 u122 122),(R u70 Z283 70)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨(R u112 Z2074 112),Z5812,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2832,(R Z6644 u122 122),Z2832,Z2832⟩⟩,⟨⟨(R Z509 u73 73),Z4793,(R Z7676 u123 123),(R Z509 u73 73)⟩,⟨(R u96 Z1458 96),Z5342,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6156,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3177,(R Z7160 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z703,Z4945,(R Z7827 u122 122),Z703⟩,⟨(R u32 Z1642 32),Z5490,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),Z6318,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3445,Z7316,Z3445,Z3445⟩⟩,⟨⟨(R Z984 u81 81),Z5055,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1923,Z5666,Z1923,Z1923⟩,⟨Z2677,Z6460,Z2677,Z2677⟩,⟨Z3665,(R Z7432 u123 123),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3761,(R Z7481 u123 123),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1040 u68 68) u88 88),Z5080,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1990,Z5710,Z1990,Z1990⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6542 u98 98),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z4532,(R (R Z7595 u98 98) u123 123),Z310⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨Z2159,Z5858,Z2159,Z2159⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7044,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4863,(R (R Z7751 u98 98) u122 122),(R Z561 u73 73)⟩,⟨(R u32 Z1521 32),Z5374,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u125 Z2329 125),Z6206,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7215,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z772,Z4978,Z772,Z772⟩,⟨(R (R Z1787 u3 3) u33 33),Z5545,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),(R Z6362 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,(R Z7356 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,Z7504,(R u65 Z130 65)⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨Z2018,Z5755,Z2018,Z2018⟩,⟨Z2779,Z6580,Z2779,Z2779⟩⟩,⟨⟨Z348,Z4741,(R Z7625 u123 123),Z348⟩,⟨Z1379,Z5286,Z1379,Z1379⟩,⟨Z2203,Z5930,Z2203,Z2203⟩,⟨Z3009,Z7102,Z3009,Z3009⟩⟩,⟨⟨Z628,Z4910,(R Z7780 u123 123),Z628⟩,⟨(R u96 Z1559 96),Z5405,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6248,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R Z7252 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5002,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨(R u113 Z2555 113),(R Z6390 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,Z7384,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3868,(R Z7536 u122 122),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1160,Z5193,Z1160,Z1160⟩,⟨(R u48 Z2045 48),Z5794,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2811 u53 53),(R Z6618 u122 122),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z475,Z4768,Z7660,Z475⟩,⟨(R u32 Z1430 32),Z5325,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u123 123),(R Z6132 u98 98),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u125 Z3134 125),(R (R Z7135 u98 98) u123 123),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R Z666 u73 73),Z4933,(R Z7809 u122 122),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z5467,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6286 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R (R Z7290 u122 122) u123 123),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5031,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z5597,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),Z6432,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,(R Z7413 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4068,(R (R Z7564 u122 122) u123 123),(R u70 Z287 70)⟩,⟨(R Z1197 u88 88),Z5224,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u57 Z2086 57),Z5816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2836,Z6656,Z2836,Z2836⟩⟩,⟨⟨Z519,Z4808,(R Z7682 u122 122),Z519⟩,⟨(R (R Z1489 u25 25) u61 61),Z5347,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2279 112),(R Z6164 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3193 125),(R Z7165 u123 123),(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨(R u70 Z715 70),Z4949,(R Z7835 u123 123),(R u70 Z715 70)⟩,⟨(R u96 Z1647 96),Z5501,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z6323,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3452,(R Z7322 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨Z1929,Z5671,Z1929,Z1929⟩,⟨(R u113 Z2708 113),Z6468,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,Z7454,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,Z7489,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5087,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨Z2763,(R Z6552 u98 98),Z2763,Z2763⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4576,(R Z7603 u123 123),(R (R Z323 u3 3) u5 5)⟩,⟨Z1333,Z5266,Z1333,Z1333⟩,⟨Z2169,Z5862,Z2169,Z2169⟩,⟨(R u57 Z2952 57),(R Z7066 u123 123),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z567 4),Z4872,(R (R Z7757 u98 98) u123 123),(R u4 Z567 4)⟩,⟨(R u32 Z1531 32),Z5378,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z6216,Z2339,Z2339⟩,⟨Z3319,(R Z7224 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4984,Z777,Z777⟩,⟨Z1796,Z5549,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6368,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,(R (R Z7360 u98 98) u123 123),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3829,(R Z7509 u122 122),(R u4 Z154 4)⟩,⟨(R Z1119 u6 6),Z5151,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,⟨Z2783,Z6588,Z2783,Z2783⟩⟩,⟨⟨Z352,Z4745,(R Z7643 u98 98),Z352⟩,⟨(R u89 Z1388 89),Z5290,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2209,Z6104,Z2209,Z2209⟩,⟨Z3018,Z7109,Z3018,Z3018⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4921,Z7787,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5416,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z6260,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z7257,Z3351,Z3351⟩⟩,⟨⟨Z922,Z5013,Z922,Z922⟩,⟨(R u4 Z1828 4),Z5571,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R Z7390 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,(R Z7543 u122 122),(R u65 Z233 65)⟩,⟨Z1167,Z5197,Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z5800,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,Z6630,Z2821,Z2821⟩⟩,⟨⟨Z497,Z4776,(R Z7665 u123 123),Z497⟩,⟨(R u96 Z1444 96),Z5332,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6140,Z2242,Z2242⟩,⟨(R u125 Z3151 125),Z7146,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z671,Z4937,(R (R Z7815 u122 122) u123 123),Z671⟩,⟨(R u96 Z1606 96),Z5477,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z6298,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3425,(R Z7304 u122 122),Z3425,Z3425⟩⟩,⟨⟨Z968,Z5035,Z968,Z968⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5612,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2667,(R Z6439 u122 122),Z2667,Z2667⟩,⟨Z3642,(R Z7421 u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z4124,Z7571,(R u70 Z291 70)⟩,⟨(R u32 Z1209 32),Z5231,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5832,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2840,(R Z6664 u122 122),Z2840,Z2840⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4821,(R Z7735 u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨(R u125 Z1502 125),Z5355,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2286 112),Z6178,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3235 u61 61),(R Z7178 u98 98),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z738,Z4960,(R Z7843 u122 122),Z738⟩,⟨(R u96 Z1654 96),Z5506,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6334,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,Z7327,Z3460,Z3460⟩⟩,⟨⟨(R u4 Z1001 4),Z5065,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R Z1948 u6 6),Z5683,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z6478,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3703,(R Z7465 u122 122),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3813,Z7494,(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5107,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2006,Z5743,Z2006,Z2006⟩,⟨Z2771,(R (R Z6560 u98 98) u122 122),Z2771,Z2771⟩⟩,⟨⟨Z333,Z4720,(R Z7610 u123 123),Z333⟩,⟨(R u89 Z1339 89),Z5270,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2186 u98 98) u122 122),Z5868,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z2959,(R Z7085 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z594,Z4878,(R (R Z7764 u98 98) u123 123),Z594⟩,⟨(R u32 Z1535 32),Z5386,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,(R Z6224 u122 122),Z2348,Z2348⟩,⟨Z3323,Z7231,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4993,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1800,Z5556,Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z6374,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R Z7368 u123 123),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3854,(R Z7524 u98 98),(R u4 Z159 4)⟩,⟨(R u70 Z1129 70),Z5160,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2026,Z5771,Z2026,Z2026⟩,⟨Z2787,(R Z6596 u123 123),Z2787,Z2787⟩⟩,⟨⟨(R u4 Z372 4),Z4754,(R Z7648 u98 98),(R u4 Z372 4)⟩,⟨(R u89 Z1400 89),Z5305,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2217,Z6112,Z2217,Z2217⟩,⟨Z3075,Z7113,Z3075,Z3075⟩⟩,⟨⟨Z648,Z4925,(R Z7792 u123 123),Z648⟩,⟨(R u32 Z1578 32),Z5427,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6268,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨(R Z931 u81 81),Z5019,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1852,Z5577,Z1852,Z1852⟩,⟨(R Z2626 u123 123),Z6414,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3614,Z7398,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3880,(R Z7550 u123 123),(R u70 Z276 70)⟩,⟨Z1186,Z5201,Z1186,Z1186⟩,⟨(R u112 Z2067 112),Z5805,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2828,Z6636,Z2828,Z2828⟩⟩,⟨⟨Z504,Z4788,(R Z7670 u122 122),Z504⟩,⟨(R u96 Z1451 96),Z5337,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z6148,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7152,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z693 u6 6),Z4941,(R Z7821 u123 123),(R Z693 u6 6)⟩,⟨(R u32 Z1627 32),Z5484,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R Z6310 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,Z7312,Z3433,Z3433⟩⟩,⟨⟨Z972,Z5046,Z972,Z972⟩,⟨Z1912,Z5647,Z1912,Z1912⟩,⟨Z2673,(R Z6444 u123 123),Z2673,Z2673⟩,⟨Z3649,Z7428,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z4192,(R Z7575 u122 122),(R u70 Z295 70)⟩,⟨(R u32 Z1219 32),Z5237,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,Z5836,Z2144,Z2144⟩,⟨Z2866,Z6676,Z2866,Z2866⟩⟩,⟨⟨Z546,Z4848,(R (R Z7739 u98 98) u123 123),Z546⟩,⟨(R u125 Z1507 125),Z5359,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨Z2310,Z6186,Z2310,Z2310⟩,⟨(R Z3262 u123 123),(R Z7192 u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z742,Z4969,Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),(R Z6341 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3491,Z7335,Z3491,Z3491⟩⟩,⟨⟨(R u4 Z1009 4),Z5071,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u70 Z1959 70),Z5694,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z6484 u122 122),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩,⟨Z3716,Z7470,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36060 ok36060)
