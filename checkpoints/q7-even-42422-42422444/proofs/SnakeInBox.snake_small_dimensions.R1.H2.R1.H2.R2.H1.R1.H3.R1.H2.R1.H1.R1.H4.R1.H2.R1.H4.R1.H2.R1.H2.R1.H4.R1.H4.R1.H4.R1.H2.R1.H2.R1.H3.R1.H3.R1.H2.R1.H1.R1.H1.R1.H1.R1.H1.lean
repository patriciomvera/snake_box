import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30032 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 104465350049934) (lf 1135039060579942512) (lf 104465350049934) (lf 104465350049934)) (node (lf 5436416017) (lf 8043735281518988918842) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086666477846582) (lf 107763280150566) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 82209907356971112272592904) (lf 1080953531236483100) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 7822194189957278826520) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 7231754255613330292744) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664527037) (lf 891820483057057842) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 981871590655615114) (lf 981879287706239020) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325179) (lf 9371909846634584522782) (lf 17114325179) (lf 17114325179)) (node (lf 1826977) (lf 7231862344203410636812) (lf 1826977) (lf 1826977)) (lf 3490079)) (node (node (lf 1035923583082487970) (lf 1135009371618508858) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1044945627757707400) (lf 7822239236948668891180) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 738675006787321882) (lf 139104127639757) (lf 139104127639757)) (lf 3490133))) (node (node (node (lf 109962438246537) (lf 981891930814890000) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686313) (lf 8043492064049366286352) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230532) (lf 9371909873022863589454) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 909818389697478694) (lf 2039929) (lf 2039929))) (node (node (lf 12147990681) (lf 918841536971112478) (lf 12147990681) (lf 12147990681)) (node (lf 9150418326558640242840) (lf 8043492070646436053020) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1810525) (lf 91268592222216) (lf 1810525) (lf 1810525)) (node (lf 1153061708849987774) (lf 1098989367538040882) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12684861581) (lf 963865988708352046) (lf 12684861581) (lf 12684861581)) (node (lf 1548465) (lf 7527055300772736909352) (lf 1548465) (lf 1548465)) (node (lf 1597603) (lf 909804095509250060) (lf 1597603) (lf 1597603)) (lf 3457325)) (node (node (lf 92919941079177) (lf 1135017068199903304) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688581) (lf 9371909854331165917228) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523472943) (lf 137449289236506) (lf 8523472943) (lf 8523472943)) (lf 3162467))) (node (node (node (lf 95117487743115) (lf 918823944382414872) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864357) (lf 6715398548333900709904) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577667287) (lf 78073983025166) (lf 16577667287) (lf 16577667287)) (node (lf 9445854497302812229816) (lf 111063828348996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14362787992) (lf 810740302842593320) (lf 14362787992) (lf 14362787992)) (node (lf 4094124061) (lf 9298077833243826683932) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 137448081276936) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 1044942872669470788) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592731) (lf 954862087988478004) (lf 122608365592731) (lf 122608365592731)) (node (lf 112163609419970) (lf 7527172394363048755240) (lf 112163609419970) (lf 112163609419970)) (node (lf 1621361843598065704) (lf 8560027918612425900046) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3440961)) (node (node (lf 8560118005452542083208) (lf 963883583041880142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629901) (lf 9298113871936450363438) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 91270471270436) (lf 7852679219) (lf 7852679219)) (lf 3408241))) (node (node (node (lf 43433863667727) (lf 878297595318222876) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 8043618164838932889616) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901657) (lf 409633) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134010) (lf 134153975529546) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 2080612379) (lf 1116985077504344104) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 1125974681821265928) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9224471044914414518380) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 981884785264377910) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8855401018067335692328) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 129751902421006) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 130303739076749) (lf 1144030864524427348) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 7822338320538517733428) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 909817289648783396) (lf 139104933028083) (lf 139104933028083)) (lf 3539321)))) (node (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 1144052854756982908) (lf 3288719377) (lf 3288719377)) (node (lf 63228026200147) (lf 9371927876426256826426) (lf 63228026200147) (lf 63228026200147)) (node (lf 140204444672215) (lf 134151559610406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 7527055291976643887128) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 6051171642093026263048) (lf 138003542139083) (lf 138003542139083)) (node (lf 8523833463) (lf 1062957271447273522) (lf 8523833463) (lf 8523833463))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 9371927861033094037534) (lf 12819226783) (lf 12819226783)) (node (lf 1153043565163249824) (lf 8707610877302113878028) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3227941)) (node (node (lf 26940786663461) (lf 918844288233209928) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 8043618180232095678508) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127393965) (lf 7453232287984164061210) (lf 139104127393965) (lf 139104127393965)) (lf 3490135))) (node (node (node (lf 10403029131) (lf 1135014318145765392) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 7600815242275805528080) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206597) (lf 9372081014206750490710) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445145505848) (lf 1125991174495682598) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12080873624) (lf 963859941058854942) (lf 12080873624) (lf 12080873624)) (node (lf 67623924949019) (lf 8043537106642709839900) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 7453232278088559411208) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 129749620506674) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9371729708147047514152) (lf 1450145) (lf 1450145)) (node (lf 15638257831) (lf 909804096046317580) (lf 15638257831) (lf 15638257831)) (lf 3506485)) (node (node (lf 101716168335497) (lf 927853686511222860) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 9371756733043346669614) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1062934181702942746) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 981874339165716504) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136868) (lf 7822203192758487072784) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16577650887) (lf 10805788698) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979483) (lf 134153572876356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1261056277933719577) (lf 900827139132686376) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107765) (lf 8855419025868775440412) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 74772294025224) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 9224434994127162933316) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843104910) (lf 981891933230809140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 7600977385056530694184) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 7305658328797149446158) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 26941055082509) (lf 1117005968225271886) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 9372080992216517935150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332435) (lf 8560036937906308562980) (lf 8255332435) (lf 8255332435)) (lf 3178869))) (node (node (node (lf 113809185431691) (lf 900809546141335580) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669479) (lf 8043681215233716191248) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 1318994) (lf 14564384921) (lf 14564384921)) (node (lf 9372076526007534436538) (lf 15838576722) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6107144219) (lf 783720904101576748) (lf 6107144219) (lf 6107144219)) (node (lf 4228341807) (lf 8043618172535514284062) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 5682236762817187397644) (lf 17114587351) (lf 17114587351)) (lf 3490073)) (node (node (lf 160532187676709) (lf 1135007172595253302) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125765) (lf 9372080988917983051816) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846266603) (lf 891790796242960398) (lf 16846266603) (lf 16846266603)) (lf 3260747)) (node (node (lf 1062946280693858444) (lf 1135024764781297750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999912930287337614) (lf 8043618185729653817398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104664330421) (lf 7305793448880598712356) (lf 139104664330421) (lf 139104664330421)) (lf 3277179)))) (node (node (node (node (lf 1188989886728896521) (lf 810737552788455440) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703085) (lf 6420151563962208682000) (lf 7583703085) (lf 7583703085)) (node (lf 7718232147) (lf 9371900862525073948744) (lf 7718232147) (lf 7718232147)) (node (lf 136905775308983) (lf 1062940778772709414) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6493974569610265067656) (lf 783715955963707422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 8043618169236979400728) (lf 12416639129) (lf 12416639129)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889951) (lf 909835981346619442) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10478164998020239958042) (lf 819750800632234030) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 6641602578033813061672) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 111060070252556) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 26940786663433) (lf 954873085252239432) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486246157188972619) (lf 9371846803936382615596) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135037413930401964) (lf 107762474844186) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163))) (node (node (node (lf 13624369291) (lf 756694357796782104) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 6420241635954756255760) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716100) (lf 738665114336788488) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775456473) (lf 13556596786) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14228553884) (lf 1080953531370700830) (lf 14228553884) (lf 14228553884)) (node (lf 138001528610971) (lf 9297942725255005323292) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369933) (lf 9127215112) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 1062977062656868402) (lf 2105585) (lf 2105585))) (node (node (lf 10551960982613844549658) (lf 1144009973803499566) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1663171) (lf 7896017203845363302440) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 9224434963340837355532) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 101716168319113) (lf 981896882039767116) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849541) (lf 8043618181331607306286) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663525096) (lf 8707745992987516633114) (lf 140753663525096) (lf 140753663525096)) (lf 3309929))) (node (node (node (lf 918820095555379338) (lf 1134996726496591896) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058213) (lf 7527082309176361648144) (lf 12685058213) (lf 12685058213)) (node (lf 5973401673) (lf 90163309215777) (lf 5973401673) (lf 5973401673)) (node (lf 114248065300118170422165562) (lf 127556637229126) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1515673) (lf 927848736896958504) (lf 1515673) (lf 1515673)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 1107960283043086344) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 9076843028238220197958) (lf 3244303) (lf 3244303))) (node (node (lf 270361) (lf 1144013272338382900) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 9371864816135868874792) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465800) (lf 9002758783581515202574) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3293509)) (node (node (lf 11068532865974057410596) (lf 963886879429279828) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 5302214727) (lf 7896026217641687826484) (lf 5302214727) (lf 5302214727)) (node (lf 16846332147) (lf 111061680865316) (lf 16846332147) (lf 16846332147)) (lf 3277175))) (node (node (node (lf 113811198828687) (lf 927831143905607708) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577454263) (lf 8043492068447412797464) (lf 16577454263) (lf 16577454263)) (node (lf 16711885001) (lf 891820487016497220) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 129757942218856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 900814494413422636) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 7600977379558972555294) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 8707502790911056789516) (lf 17114587295) (lf 17114587295)) (lf 3440925)) (node (node (lf 98967322140834) (lf 918836589504331834) (lf 98967322140834) (lf 98967322140834)) (node (lf 119310502125705) (lf 9371729710346070769708) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 1125977980355887118) (lf 68727060930637) (lf 68727060930637)) (lf 3440973)) (node (node (lf 1433647) (lf 1080983768276009050) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 7822347328837284118582) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 8560181053094384680996) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3441021)))) (node (node (node (node (lf 110512261177481) (lf 918823943845543952) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 7822104113566684741648) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369477) (lf 8043744298613848326220) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372063017957968232630) (lf 882796791933206566) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 792721505079361672) (lf 878304192522305566) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622837) (lf 9371864807339775852568) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253801626) (lf 7305649318299359805448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1153061709118619870) (lf 1126008766681628722) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12684861595) (lf 918829992434565166) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 7895981175048344272936) (lf 1564857) (lf 1564857)) (node (lf 1925315) (lf 134149814779916) (lf 1925315) (lf 1925315)) (lf 3424553)) (node (node (lf 89462576903014139050622984) (lf 981894683016511560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634058123378647646346) (lf 8043699245025388494892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584178223) (lf 127553684439066) (lf 7584178223) (lf 7584178223)) (lf 3473761))) (node (node (node (lf 42334217707533) (lf 819744752580083736) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 7822194185559232315408) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 10805673996) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641238713) (lf 16375513138) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905055) (lf 1144003926154002462) (lf 14429905055) (lf 14429905055)) (node (lf 137451705688218) (lf 9371783744745506291740) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832853197) (lf 9127477256) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 1126035154961088562) (lf 3482023) (lf 3482023))) (node (node (lf 12819095707) (lf 900827139937992756) (lf 12819095707) (lf 12819095707)) (node (lf 178126521434181) (lf 7822239234749645635624) (lf 178126521434181) (lf 178126521434181)) (node (lf 66527500509225) (lf 693632413443768334) (lf 66527500509225) (lf 66527500509225)) (lf 3506491)) (node (node (lf 128105521160329) (lf 1135019269370642508) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 7896125293534955274286) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1098962979259039770) (lf 1990771) (lf 1990771)) (lf 3211631))) (node (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 7379517363785671557136) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901717) (lf 891802890870751265) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140411) (lf 137452242026566) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14564139161) (lf 981877088682983464) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 6862963501421172195358) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 9076680864566774104072) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 1126029657402867794) (lf 3440913) (lf 3440913))) (node (node (lf 1319065) (lf 918834390481076278) (lf 1319065) (lf 1319065)) (node (lf 1035945575462789314) (lf 9371873823335123632168) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117024664621220008) (lf 108861181181966) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227975)) (node (node (lf 130304007577765) (lf 1080980469741125716) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302181903) (lf 7600959377255090946100) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 134151425392676) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 927837191354318991) (lf 963859940924637212) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655861) (lf 7895963151853741735960) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 137454792163436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407194837147) (lf 927836092177694764) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 8043708244528061857822) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 7231817308207136849932) (lf 761945) (lf 761945)) (lf 3359007)) (node (node (lf 161631296618535) (lf 981886984287633466) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 7896017206044386557996) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749316948012) (lf 8707773007988211138574) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277139)) (node (node (lf 855780697969049742) (lf 1135026963804553306) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 9372026953419035902006) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 1125990074984054820) (lf 69827109511223) (lf 69827109511223)) (lf 3359103))))) (node (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 1144046257687216240) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 8855419042361449857082) (lf 7583965201) (lf 7583965201)) (node (lf 13798705064518622036022) (lf 111061815083046) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 82209907429036952849072140) (lf 1080971123422527516) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 7895981166252251250712) (lf 3825639449) (lf 3825639449)) (node (lf 67626072629275) (lf 630578720125583368) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345000124) (lf 909834881834975282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983952629915) (lf 981891932693938220) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 8855419026968287068190) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 7453223273088327909388) (lf 1810649) (lf 1810649)) (lf 3522847)) (node (node (lf 1035927981128999074) (lf 1135014320964337722) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1044953874296258696) (lf 9371765739143089799212) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091597) (lf 8707601877799440515098) (lf 139104396091597) (lf 139104396091597)) (lf 3359063))) (node (node (node (lf 109962438312073) (lf 1080953530431176720) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879686289) (lf 6420223621556246741008) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 9372081009808703979598) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 9224281855247157641254) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295474329) (lf 927831144039825438) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 9371657643955939688476) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 747672308289945608) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 1107996566926999602) (lf 1056895) (lf 1056895))) (node (node (lf 14832345229) (lf 963877534318641198) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 7822203205952626606120) (lf 1548449) (lf 1548449)) (node (lf 1089999768120737954) (lf 1062926485121548300) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3506477)) (node (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 7379508373079091216430) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386740367212622) (lf 882790193923768346) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3195235))) (node (node (node (lf 112709673787531) (lf 927831143637172248) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 7379481334988652527632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 882783600947789838) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302006923448) (lf 13154009156) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14362787998) (lf 819747502097350696) (lf 14362787998) (lf 14362787998)) (node (lf 8389107771) (lf 9298086840443081441308) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 882780298319118344) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 1098986069003223108) (lf 3293449) (lf 3293449))) (node (node (lf 12819095695) (lf 954870335466537012) (lf 12819095695) (lf 12819095695)) (node (lf 116561655931074) (lf 7822320299542938452008) (lf 116561655931074) (lf 116561655931074)) (node (lf 136905372803303) (lf 9002749776382260445198) (lf 136905372803303) (lf 136905372803303)) (lf 3473729)) (node (node (lf 8560118009301034123400) (lf 981897979403911246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1062970472097464516) (lf 9371900848231422787630) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8255365235) (lf 747687701452734500) (lf 8255365235) (lf 8255365235)) (lf 3457393))) (node (node (node (lf 1216014783430656015) (lf 810737553593761820) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 93696104730989123407855654) (lf 7527172381168909221904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 1318962) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501002938) (lf 135253487173706) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673631771) (lf 1134999476013858856) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 7527082316872943042590) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 9003056017858387312648) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 9224480056511715786868) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9371909852132142661672) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007723) (lf 134149948997646) (lf 1007723) (lf 1007723)) (lf 3162443)) (node (node (lf 130304812884109) (lf 981902377450422358) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439694991) (lf 8043699249423435006004) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028053) (lf 90165456814116) (lf 139104933028053) (lf 139104933028053)) (lf 3187075)))) (node (node (node (node (lf 40133852274697) (lf 756694357259911184) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 1144052856904466556) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 7822338331533634011208) (lf 6107603027) (lf 6107603027)) (node (lf 140204444672183) (lf 135251071254566) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316511015053) (lf 1144003926019784732) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 7379508360984463310872) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 6124958618387998687240) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523833407) (lf 1098986069003108402) (lf 8523833407) (lf 8523833407))) (node (node (lf 33537051025421) (lf 1135014320024813612) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 9298239963929923944478) (lf 17114325167) (lf 17114325167)) (node (lf 942187) (lf 9395650572) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 31338833174565) (lf 927851485340483656) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063703115) (lf 7527172396562072010796) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1135039063399416012) (lf 747682206042079258) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 1144003925214478352) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 7822176171160722800656) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 9372081028500401651824) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955257345633878072) (lf 9076843010646034153510) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14228357272) (lf 963877533244899358) (lf 14228357272) (lf 14228357272)) (node (lf 94905178124558541550665754) (lf 9371702679952213475356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 747672310437429256) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 134148203888690) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870927) (lf 1116988376039227438) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 7379508369780556333096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 8707773006888699510796) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 128105521160359) (lf 954875282128011340) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 7379517380278345973806) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194665) (lf 1125984577425653786) (lf 7584194665) (lf 7584194665)) (lf 3342691))) (node (node (node (lf 112711552868493) (lf 981891931351760920) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 9371729694952907980816) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621101254) (lf 747687700647411745) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979451) (lf 135253084520516) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774792) (lf 918826693899681832) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 9150566931048665137180) (lf 4094009373) (lf 4094009373)) (node (lf 9298154428528259072156) (lf 1044909887320375304) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293453) (lf 1107994367903809606) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 1080962877555081268) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 7822338313941447966760) (lf 179225630408775) (lf 179225630408775)) (node (lf 136905372803241) (lf 7453232281387094294542) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 59926672416805) (lf 1135020366734786638) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097415308) (lf 7379517383576880857140) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8255332403) (lf 11006263332) (lf 8255332403) (lf 8255332403)) (lf 3277173))) (node (node (node (lf 96217938927759) (lf 900827138327379996) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577405111) (lf 9371846788543219826704) (lf 16577405111) (lf 16577405111)) (node (lf 14564368585) (lf 2105426) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 16375513170) (lf 2072701) (lf 2072701))) (node (node (lf 50031738724379) (lf 810742501865848876) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9297996769550045495326) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 6124958620587021942796) (lf 14967038111) (lf 14967038111)) (lf 3522841)) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 7379481350381815316524) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 909805195020877838) (lf 15906726091) (lf 15906726091)) (lf 3293515)) (node (node (lf 1062952877965025420) (lf 1135024766928781398) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 113813011087502) (lf 9371846809433940754486) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982863572) (lf 8560172045895129923620) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3375485)))) (node (node (node (node (lf 1188989886728962057) (lf 819744752043212816) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 6641512492847125954576) (lf 3288670225) (lf 3288670225)) (node (lf 7718264915) (lf 9371909869724328706120) (lf 7718264915) (lf 7718264915)) (node (lf 140204310192311) (lf 1107976775717503014) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 720655664502898824) (lf 810737553727979550) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622839) (lf 9371846792941266337816) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356763) (lf 90169080578056) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578889919) (lf 108857154650162) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 85837127663781805736280076) (lf 837765199141748782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 7379472340983537303592) (lf 401441) (lf 401441)) (node (lf 1892547) (lf 9395912716) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 31338833174537) (lf 963880282359513160) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416455883) (lf 7600977387255553949740) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399170220) (lf 108861986488346) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3375457))) (node (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 6715389541134645952528) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 882780302412906504) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 671794) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282224793) (lf 1116982328389730334) (lf 12282224793) (lf 12282224793)) (node (lf 104466222637210) (lf 9371765730346996776988) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 1108015258624950322) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798350) (lf 819754099167117364) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9371756729744811786280) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 9224470992137856385036) (lf 66528037642313) (lf 66528037642313)) (lf 3359035)) (node (node (lf 128105521160357) (lf 1080976071694614604) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 7822320302841473335342) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663525040) (lf 9224254827052323602458) (lf 140753663525040) (lf 140753663525040)) (lf 3342697))) (node (node (node (lf 918828891648401546) (lf 1144003925751349272) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859460773) (lf 7822230214356251344912) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 90168610930724) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 129755660517446) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1777817) (lf 954855490918711336) (lf 1777817) (lf 1777817)) (node (lf 12685107373) (lf 7527028273677414498334) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 1125974681821003784) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 1062960569982271562) (lf 3326223) (lf 3326223))) (node (node (lf 270353) (lf 837769597188259894) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 7822347321140702724136) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465768) (lf 9224119712466432475150) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342661)) (node (node (lf 11068532865974057410572) (lf 963886881576763476) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 9371765743541136310324) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846348531) (lf 11006525476) (lf 16846348531) (lf 16846348531)) (lf 3309943))) (node (node (node (lf 783713206245908618) (lf 927848736091652124) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577388711) (lf 7379454317788934766616) (lf 16577388711) (lf 16577388711)) (node (lf 14564270233) (lf 1044942874347372612) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672121417788) (lf 134155988795496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 900827139401121836) (lf 6107389979) (lf 6107389979)) (node (lf 8523341879) (lf 7896125284738862252062) (lf 8523341879) (lf 8523341879)) (node (lf 778333) (lf 9076437672385918910476) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 98967590576290) (lf 927843788759089210) (lf 98967590576290) (lf 98967590576290)) (node (lf 128106595147913) (lf 6715425585324827770924) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 7453367389375915655182) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)) (node (node (lf 3154436111) (lf 1080983770423492698) (lf 3154436111) (lf 3154436111)) (node (lf 5436465225) (lf 9298086854736732602422) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982617780) (lf 909817290185850916) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3473789)))) (node (node (node (node (lf 110512261243017) (lf 927831143100301328) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 7895891089861657165840) (lf 11879702697) (lf 11879702697)) (node (lf 51132995625029) (lf 9371909871923351961676) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 8560172046994641551398) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417819) (lf 900809546275553310) (lf 417819) (lf 417819)) (node (lf 12416524441) (lf 9372062965723380514840) (lf 12416524441) (lf 12416524441)) (node (lf 1126021967399051418) (lf 7453223270889304653832) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1153061709118619838) (lf 111056177938482) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14832345243) (lf 927837191689322542) (lf 14832345243) (lf 14832345243)) (node (lf 1564849) (lf 9371720700947792756776) (lf 1564849) (lf 1564849)) (node (lf 1925283) (lf 135249326424076) (lf 1925283) (lf 1925283)) (lf 3522857)) (node (node (lf 89464347826477860678565896) (lf 1080973872671359048) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634058124478159274122) (lf 8855355984270085161004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523751503) (lf 129752707727386) (lf 8523751503) (lf 8523751503)) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 837759151089598488) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 7895981161854204739600) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822150) (lf 882782501436162060) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641107641) (lf 16509747250) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12215107736) (lf 774711505823563816) (lf 12215107736) (lf 12215107736)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 127552476479496) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 891820483862380612) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 918833290969448500) (lf 14966579355) (lf 14966579355)) (node (lf 178126521466949) (lf 9297978760649094119464) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621361844068098120) (lf 6125057700878335901710) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3350935)) (node (node (lf 6789194545579406164104) (lf 1144026466477916236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306960629957) (lf 9371864819434403758126) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1107970178647998490) (lf 7986913395) (lf 7986913395)) (lf 3244399))) (node (node (node (lf 25840603766799) (lf 774708756574732316) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 7527091316375616405520) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1044925280483049505) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 13556662346) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12416393353) (lf 981891932425502760) (lf 12416393353) (lf 12416393353)) (node (lf 12685058205) (lf 7527046288075924013086) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 8560181037701221892104) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 1108019656671526994) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 927841589735833654) (lf 1319057) (lf 1319057)) (node (lf 1035945575865442498) (lf 7896161319033439420456) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 111060204470286) (lf 1925227) (lf 1925227)) (lf 3260743)) (node (node (lf 130304007577741) (lf 1117009266760155220) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 7822320306140008218676) (lf 6375989263) (lf 6375989263)) (node (lf 66528305913909) (lf 137449960325156) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 927837191354310794) (lf 963877533110681628) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655849) (lf 9371702677753190219800) (lf 3825655849) (lf 3825655849)) (node (lf 67626341195859) (lf 6124949611188743929864) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067245757) (lf 135256305746036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120409073885339) (lf 954857689941966892) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 9371873817837565493278) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 693631313932140556) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)) (node (node (lf 161631833489447) (lf 981891933633462330) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906121) (lf 7379517379178834346028) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788191944845393964) (lf 9076897040647423164430) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293523)) (node (node (lf 104465417232550) (lf 1144034163059310682) (lf 104465417232550) (lf 104465417232550)) (node (lf 7583965261) (lf 8043681238323460374586) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 9076843009546522525732) (lf 66528440148023) (lf 66528440148023)) (lf 3383707))))) (node (node (node (node (node (lf 13020446858) (lf 734170311808974864) (lf 13020446858) (lf 13020446858)) (node (lf 3288719405) (lf 1135043456478969976) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 9150566947541339553850) (lf 50033618231379) (lf 50033618231379)) (node (lf 13798732086116386258998) (lf 11140743206) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 82209907429036952849072136) (lf 1116982328255512604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 9371720692151699734552) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 8559919828922833928200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 107757643006002) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 981886983818403978) (lf 1080958479508570156) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292319) (lf 9150566932148176764958) (lf 12819292319) (lf 12819292319)) (node (lf 1810593) (lf 738667310205927436) (lf 1810593) (lf 1810593)) (lf 3178789)) (node (node (lf 1035927981531652258) (lf 1144016570873266234) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874296242312) (lf 7527109346167288709164) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091565) (lf 9224110711864247484442) (lf 139104396091565) (lf 139104396091565)) (lf 3408215))) (node (node (node (lf 900812294652559497) (lf 1116982327450206224) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 7379454313390888255504) (lf 16174686381) (lf 16174686381)) (node (lf 14564368581) (lf 9372026969911710318676) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950943320) (lf 1044926379995054118) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14295670937) (lf 954852741804097566) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450035) (lf 6715371533333206204444) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869901) (lf 7231871349203642138632) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 1126010965704917042) (lf 1056893) (lf 1056893))) (node (node (lf 14832607389) (lf 981880387217866798) (lf 14832607389) (lf 14832607389)) (node (lf 1515697) (lf 7895990182247599030312) (lf 1515697) (lf 1515697)) (node (lf 16577798375) (lf 1107962482066341900) (lf 16577798375) (lf 16577798375)) (lf 3391797)) (node (node (lf 97318121824393) (lf 1144024267454660680) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 7527082325669036064814) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043382935598) (lf 891797393312727066) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3228003))) (node (node (node (lf 112710479093899) (lf 954852741401444376) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136882) (lf 7527055287578597376016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038151) (lf 78073983287310) (lf 14967038151) (lf 14967038151)) (node (lf 9445854496202495295672) (lf 127556503011396) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 837761900606865448) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9298113862040845713436) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 891787497708077064) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1126007667170099268) (lf 3326217) (lf 3326217))) (node (node (lf 14966579343) (lf 963869287243235380) (lf 14966579343) (lf 14966579343)) (node (lf 116561924366530) (lf 7896107275837910876200) (lf 116561924366530) (lf 116561924366530)) (node (lf 136904835915977) (lf 91268994875406) (lf 136904835915977) (lf 136904835915977)) (lf 3506497)) (node (node (lf 8560118009301034107016) (lf 1080977171206242382) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 990904631520952460) (lf 9298122879135705120814) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986896979) (lf 7231871364596804927524) (lf 7986896979) (lf 7986896979)) (lf 3482023))) (node (node (node (lf 1216014783430770703) (lf 819744752848519196) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11437512784544570728486) (lf 7822320286348798918672) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384969) (lf 2105394) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034554964132026) (lf 137452510462026) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859676187) (lf 1135014319756378152) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 9076842994153359736840) (lf 14967070879) (lf 14967070879)) (lf 3424537)) (node (node (lf 160531650773029) (lf 1080971125167358006) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259970569) (lf 9372026945722454507560) (lf 57729259970569) (lf 57729259970569)) (node (lf 876619) (lf 137448483930126) (lf 876619) (lf 876619)) (lf 3195211)) (node (node (lf 846773498580074636) (lf 1080981569252753494) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 9371864822732938641460) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 1044925280483164196) (lf 139104933028021) (lf 139104933028021)) (lf 3219847)))) (node (node (node (node (lf 40134926016521) (lf 774708755769425936) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 6198790635077291409424) (lf 3288703017) (lf 3288703017)) (node (lf 7718215763) (lf 9371864833728054919240) (lf 7718215763) (lf 7718215763)) (node (lf 136905775440087) (lf 91264968441894) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 97316511015049) (lf 756694358199435294) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639157) (lf 7527082313574408159256) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139035) (lf 78074452492296) (lf 138003542139035) (lf 138003542139035)) (node (lf 8523800671) (lf 1107993268392067122) (lf 8523800671) (lf 8523800671))) (node (node (lf 51129237069837) (lf 1144008874291871788) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 23757471850) (lf 107761535320076) (lf 23757471850) (lf 23757471850)) (lf 3326245)) (node (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156383649867) (lf 7822320301741961707564) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1135039063399415980) (lf 9224119719063502241818) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3391835))) (node (node (node (lf 10403045515) (lf 734172511369134104) (lf 10403045515) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 7895963147455695224848) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 88520082333708) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554793) (lf 13153894450) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 116560313417880) (lf 981874339568369694) (lf 116560313417880) (lf 116560313417880)) (node (lf 11585104751533025091610) (lf 7527046286976412385308) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 135247849734194) (lf 2105597) (lf 2105597))) (node (node (lf 52231030431771) (lf 1135002774548742190) (lf 52231030431771) (lf 52231030431771)) (node (lf 1614019) (lf 7527082322370501181480) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1062926485121810444) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 128104447402121) (lf 963882483530252364) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 7527091332868290822190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279994892218925104) (lf 7453367395972985421850) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3178857))) (node (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 6715425569931664982032) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 747687706754334756) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 111063962566726) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774792) (lf 918841537642201128) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 9298140883638609985564) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 1062924286098292744) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1126008766681727046) (lf 3326221) (lf 3326221))) (node (node (lf 270367) (lf 1116991674574110772) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 7896125290236420390952) (lf 179226167279687) (lf 179226167279687)) (node (lf 132506789159081) (lf 747675608972312590) (lf 132506789159081) (lf 132506789159081)) (lf 3195205)) (node (node (lf 33538124849165) (lf 1135020368882270286) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 7527091336166825705524) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 107763145932836) (lf 7718199347) (lf 7718199347)) (lf 3211639))) (node (node (node (lf 113810124972175) (lf 918823944650850332) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 7896125277042280857616) (lf 12819292327) (lf 12819292327)) (node (lf 16711885013) (lf 16778215457) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084845) (lf 16509747282) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959676955) (lf 819749701120606252) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 9371783745845017919518) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 78074720927756) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 810742502202319010) (lf 900822190994817082) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 110514274869385) (lf 7527055302971760164908) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 78070828908558) (lf 16846250187) (lf 16846250187)) (lf 3342667)) (node (node (lf 1062952877763625100) (lf 1144031964036055126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122059683872910) (lf 7822338321638029361206) (lf 122059683872910) (lf 122059683872910)) (node (lf 1135043461982863540) (lf 8707745998485074772004) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3391869)))) (node (node (node (node (lf 92919001391241) (lf 837759150552727568) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 7379382255796850196496) (lf 7583703081) (lf 7583703081)) (node (lf 12470512453668972429395) (lf 7896134317226884448332) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9372063017957968363734) (lf 1125991174495420454) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 792721505079378060) (lf 819744752982736926) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622761) (lf 7822338305145354944536) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 738665109035188232) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578693311) (lf 1044943972181000242) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10478164998020239958028) (lf 900815593925050414) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 7527046293573482151976) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 57727112241161) (lf 963880284506996808) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 7822338316140471222316) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8523751531) (lf 111061009776666) (lf 8523751531) (lf 8523751531)) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 7717953587) (lf 7379472327789397770256) (lf 7717953587) (lf 7717953587)) (node (lf 65427317907539) (lf 1107974028146950152) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775325369) (lf 15570108466) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429708441) (lf 1134996726899245086) (lf 14429708441) (lf 14429708441)) (node (lf 137451705696443) (lf 8043618171436002656284) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369885) (lf 108860778528776) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 1108019656671526962) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613844549646) (lf 837768497676632116) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 46734412161093) (lf 7379517376979811090472) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 6125012664882062114830) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)) (node (node (lf 128104447385737) (lf 1117004868713644108) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629963) (lf 9371846805035894243374) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663492272) (lf 9002920919765170602010) (lf 140753663492272) (lf 140753663492272)) (lf 3178861))) (node (node (node (lf 918828892453707914) (lf 734173611149213724) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443220149) (lf 7896017190651223769104) (lf 16443220149) (lf 16443220149)) (node (lf 5973401625) (lf 882795691481792545) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140459) (lf 134153707094086) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12416393353) (lf 954870334661230632) (lf 12416393353) (lf 12416393353)) (node (lf 12685107357) (lf 8043537107742221467678) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 882780299258789896) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 9224434997425697816650) (lf 3375377) (lf 3375377))) (node (node (lf 1319071) (lf 900819991971561526) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 7896134297435675148328) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1080992019110232232) (lf 9529868302) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3162439)) (node (node (lf 90673421238059478307602444) (lf 981901277938794580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534031) (lf 8043618184630142189620) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 927828394321764490) (lf 954852741669879836) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1107989974287311014) (lf 7527028270378879615000) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 135247849734177) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792886373586534460) (lf 137454523727976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87421711769739) (lf 918828892922937388) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228243487) (lf 8043699237328807100446) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 6051225687487578062860) (lf 778329) (lf 778329)) (lf 3490077)) (node (node (lf 1368103) (lf 954865386523361338) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 7527082324569524437036) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 8707745986390446866446) (lf 62129722466349) (lf 62129722466349)) (lf 3490125)) (node (node (lf 97318524477583) (lf 1117012565295038554) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 9371873831031705026614) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543)) (lf 3506557)))) (node (node (node (node (lf 92369178460297) (lf 963877532305375248) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702673) (lf 9371630615761105649680) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 9371927886321861476428) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372063017957162926262) (lf 891803991187963942) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 679963) (lf 900827138461597726) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 6346391615862070296604) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820175514) (lf 738665111182671880) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445881521099733975230) (lf 1044946171204288562) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386186381) (lf 927848737299611694) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 6715398561528040243240) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 137448349712396) (lf 1990851) (lf 1990851)) (lf 3375405)) (node (node (lf 97318121824421) (lf 1080973874818842696) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9371864818334892130348) (lf 1679437) (lf 1679437)) (node (lf 8523751471) (lf 134150754304026) (lf 8523751471) (lf 8523751471)) (lf 3514795))) (node (node (node (lf 1207006484530069517) (lf 878304192119652376) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 33538661834789) (lf 9371720687753653223440) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 738668412871671822) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360920) (lf 16778215474) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14362591384) (lf 783718705078321192) (lf 14362591384) (lf 14362591384)) (node (lf 4094124085) (lf 7896125283639350624284) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 134149546344456) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 909834882371895364) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 918841538447507508) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 9371765736944066543656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098088) (lf 90169483231246) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375425)) (node (node (lf 8560118009301034123428) (lf 954876383787122766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793800333) (lf 9298086850338686091310) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255348851) (lf 1125984577425915930) (lf 8255348851) (lf 8255348851)) (lf 3285391))) (node (node (node (lf 43432789811215) (lf 878296495806578716) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 7822239221555506102288) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901705) (lf 882796790993436705) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 127556905664586) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14563877001) (lf 1080956280485314600) (lf 14563877001) (lf 14563877001)) (node (lf 16980091061) (lf 7822194193255813709854) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 8560199052099731406856) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1126034055449444434) (lf 3490065) (lf 3490065))) (node (node (lf 1351843) (lf 954863187500105782) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8043735271623384268840) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 9530130446) (lf 893035) (lf 893035)) (lf 3293511)) (node (node (lf 103915460010125) (lf 1135023665269669972) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 7896107282434980642868) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 882795691481907236) (lf 68727329169461) (lf 68727329169461)) (lf 3473785))) (node (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 7379472332187444281368) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 76974940848136) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 137455329034356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120409073901723) (lf 954870334929666092) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8043735266125826129950) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 161631833538599) (lf 1080966176089964602) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044953874296258756) (lf 7527091331768779194412) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091627) (lf 90170288537626) (lf 139104396091627) (lf 139104396091627)) (lf 3391829)) (node (node (lf 96768768655502) (lf 1117024659922944112) (lf 96768768655502) (lf 96768768655502)) (node (lf 5436448785) (lf 7896125300132025040954) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 9224471005331995918372) (lf 69826975031351) (lf 69826975031351)) (lf 3408255))))) (node (node (node (node (node (lf 1122313) (lf 734172510832263184) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 1144050655733727352) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 9298140900131284402234) (lf 5839167571) (lf 5839167571)) (node (lf 140204444672231) (lf 129753513033766) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 82209907429036952849055752) (lf 1134996726765027356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 7379481339386699038744) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 8707493781512778776584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 1044942872669356082) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 981886983952621706) (lf 1116987276527599660) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325175) (lf 9298140884738121613342) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 8707601870102859120652) (lf 1777825) (lf 1777825)) (lf 3195173)) (node (node (lf 1384489) (lf 918844286085726280) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 7822257251347178405932) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 747682203894595610) (lf 132507057627309) (lf 132507057627309)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 1134996725959720976) (lf 9597722763) (lf 9597722763)) (node (lf 11879653521) (lf 7527028265980833103888) (lf 11879653521) (lf 11879653521)) (node (lf 16443449557) (lf 9372081013107238862932) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 1062940778772971558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14295670941) (lf 954870333990141982) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450011) (lf 7527028272577902870556) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 7305658325498614562824) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 127550328815666) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 981891932828155950) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 9297942731852075089960) (lf 1515681) (lf 1515681)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863)) (lf 3424565)) (node (node (lf 128104984289447) (lf 927853684363739212) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 7822230230848925761582) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386739964330030) (lf 909811792090644506) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3260771))) (node (node (node (lf 95118293082253) (lf 963859940656201752) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716797751741530148) (lf 7600842263873569800208) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16577716439) (lf 1098956383061966862) (lf 16577716439) (lf 16577716439)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 1261056276323049480) (lf 900812295390167080) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4094074909) (lf 9371900838335818137628) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 909801896485994504) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 9076843027138708570180) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 981883685752750132) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 747675606824828942) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)) (node (node (lf 1417261) (lf 1080977173353726030) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 9371909855430677545006) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 7305658340891777351716) (lf 7986896947) (lf 7986896947)) (lf 3506545))) (node (node (node (lf 87420906365067) (lf 837759151358033948) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639143) (lf 7896107262643771342864) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 671777) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 15570108498) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 1144006675268616232) (lf 3959660571) (lf 3959660571)) (node (lf 4228341815) (lf 8043600158137004769310) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 9224416946743304585224) (lf 14967038159) (lf 14967038159)) (lf 3473689)) (node (node (lf 160532187643941) (lf 1116992774085738550) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485877768) (lf 9372062974519473537064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255266891) (lf 882783596854001678) (lf 8255266891) (lf 8255266891)) (lf 3244363)) (node (node (lf 1062952877965025444) (lf 1117010366271782998) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122059683872966) (lf 9371900851529957670964) (lf 122059683872966) (lf 122059683872966)) (node (lf 136905641074869) (lf 1125990074983792676) (lf 136905641074869) (lf 136905641074869)) (lf 3244411)))) (node (node (node (node (lf 40134926082057) (lf 783715955024183312) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 6346364587667236257808) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 8855365006862502707272) (lf 6107619411) (lf 6107619411)) (node (lf 136905775440055) (lf 1044926379994791974) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 97316510998665) (lf 774708756708950046) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 7822230218754297856024) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 8559928836122088685576) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 1126007667169984562) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10478164982626875817996) (lf 810743601377476654) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9371806279240076607646) (lf 9372080983420424912926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 57727112241189) (lf 954873083104755784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 7896107278036934131756) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1080994218401956012) (lf 10335174682) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3440987))) (node (node (node (lf 13624270987) (lf 734173610880778264) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 9371702673355143708688) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416773) (lf 738665108095639560) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554777) (lf 13288128562) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14228553880) (lf 981891931754414110) (lf 14228553880) (lf 14228553880)) (node (lf 138001394393243) (lf 7822203199355556839452) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820701) (lf 9002758780282980319240) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 137447141425202) (lf 2105593) (lf 2105593))) (node (node (lf 10551960966121102983182) (lf 1135014320159031342) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1630403) (lf 7822230227550390878248) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 9003074034455920082956) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 97318121808009) (lf 981896879892283468) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 7822239238048180518958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057856689) (lf 882790194863439898) (lf 132507057856689) (lf 132507057856689)) (lf 3211625))) (node (node (node (lf 774704907479523466) (lf 1116982327987077144) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16443187381) (lf 7379508356586416799760) (lf 16443187381) (lf 16443187381)) (node (lf 5973401685) (lf 11006910500) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 13288226886) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253513) (lf 927833893154439208) (lf 1253513) (lf 1253513)) (node (lf 8389107741) (lf 9371927859933582409756) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 1098953083654127624) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 9003056051943247773766) (lf 3211535) (lf 3211535))) (node (node (lf 270365) (lf 1135006073083625524) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 8043699242826365239336) (lf 179226167328839) (lf 179226167328839)) (node (lf 136904835670185) (lf 8560036925811680657422) (lf 136904835670185) (lf 136904835670185)) (lf 3227973)) (node (node (lf 59926403915789) (lf 1144027565989544014) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 7822239241346715402292) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 113811198713999) (lf 918841536836894748) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322663) (lf 8043483061248158040088) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 891820483057057825) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 16778215506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107160603) (lf 837764099630121004) (lf 6107160603) (lf 6107160603)) (node (lf 4228309039) (lf 8043681222930297585694) (lf 4228309039) (lf 4228309039)) (node (lf 14966972575) (lf 639588116256112652) (lf 14966972575) (lf 14966972575)) (lf 3391773)) (node (node (lf 94569275629730) (lf 900827140340645946) (lf 94569275629730) (lf 94569275629730)) (node (lf 128107668906183) (lf 7822203208151649861676) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 1107963581577969678) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 8707709976289488437388) (lf 1144031966183538774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059683840142) (lf 9371864823832450269238) (lf 122059683840142) (lf 122059683840142)) (node (lf 1117027414004367540) (lf 9224254832549881741348) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3416479)))) (node (node (node (node (lf 110511187435657) (lf 900809545336029200) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 7526956208386795044880) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 9298113888429124780108) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 7453367402570055188518) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 792721505079378056) (lf 837759151492251678) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416622745) (lf 7896125281440327368728) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051466) (lf 7231862342004387381256) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204310257855) (lf 1107994367903711282) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10537361549) (lf 900827139535339566) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 7822194198753371848744) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 57727112224777) (lf 981894680869027912) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 7896125292435443646508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584178255) (lf 10335436826) (lf 7584178255) (lf 7584178255)) (lf 3440993))) (node (node (node (lf 42333143965709) (lf 810737553325326360) (lf 42333143965709) (lf 42333143965709)) (node (lf 7717969971) (lf 7527046280379342618640) (lf 7717969971) (lf 7717969971)) (node (lf 65426781003847) (lf 1125988426656464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238745) (lf 15838576690) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429905049) (lf 1135014319085289502) (lf 14429905049) (lf 14429905049)) (node (lf 137451571470490) (lf 9297996768450533867548) (lf 137451571470490) (lf 137451571470490)) (node (lf 14832853205) (lf 111059801817096) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 1126034055449444402) (lf 3449251) (lf 3449251))) (node (node (lf 10671579279) (lf 900818892459933748) (lf 10671579279) (lf 10671579279)) (node (lf 178125984563269) (lf 7527091329569755938856) (lf 178125984563269) (lf 178125984563269)) (node (lf 62129453998121) (lf 84671925010446) (lf 62129453998121) (lf 62129453998121)) (lf 3440955)) (node (node (lf 128104984289417) (lf 1135019267223158860) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 7822338317239982850094) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597586608) (lf 1062934181703204890) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3244397))) (node (node (node (lf 918828892453732493) (lf 878288799225069596) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443154597) (lf 9371756716550672252944) (lf 16443154597) (lf 16443154597)) (node (lf 5973385289) (lf 882795695575695396) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140443) (lf 135253218738246) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14563877001) (lf 963862690173468712) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 9297915704756752678942) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 8560172030501967134728) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 1062977062656868434) (lf 3408145) (lf 3408145))) (node (node (lf 1319069) (lf 900827140072210486) (lf 1319069) (lf 1319069)) (node (lf 1035941177416278210) (lf 9298086847040151207976) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1117020816129196200) (lf 107761669537806) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211591)) (node (node (lf 97318390243469) (lf 981901280086278228) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214671) (lf 7527172400960118521908) (lf 5302214671) (lf 5302214671)) (node (lf 68727597867093) (lf 129753378816036) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 927837190414786698) (lf 954870333855924252) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1515577) (lf 7822176175558769311768) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 1126035157578367094) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067245805) (lf 134156257230956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 102815008792731) (lf 918841537910636588) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9371864810638310735902) (lf 8523341871) (lf 8523341871)) (node (lf 778321) (lf 84671790792716) (lf 778321) (lf 778321)) (lf 3522845)) (node (node (lf 30239724216359) (lf 963872585778118714) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 7822230229749414133804) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 891790797048430606) (lf 68726792233005) (lf 68726792233005)) (lf 3359055)) (node (node (lf 105015105872015) (lf 1117012567442522202) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 9371900852629469298742) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 9224281854147646013476) (lf 69827109511255) (lf 69827109511255)) (lf 3539325)))) (node (node (node (node (lf 109961364504713) (lf 981874338628845584) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686383) (lf 6198817656675055681552) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230546) (lf 9298122896727891165262) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372058511608756486326) (lf 8560181054193896308774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 679987) (lf 918823944785068062) (lf 679987) (lf 679987)) (node (lf 16711622809) (lf 6862900449926877265948) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331803290) (lf 8560027915313891016712) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153061709118423230) (lf 1062960569982206002) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 121506572230797) (lf 954858789453594670) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 7379481348182792060968) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 882782497342373900) (lf 1990819) (lf 1990819)) (lf 3391789)) (node (node (lf 101716168335525) (lf 1117002669690388552) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 9371900847131911159852) (lf 44535388921925) (lf 44535388921925)) (node (lf 7583948847) (lf 135250265948186) (lf 7583948847) (lf 7583948847)) (lf 3539297))) (node (node (node (lf 1207006484530167821) (lf 900809545872900120) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384967) (lf 9530515470) (lf 14564384967) (lf 14564384967)) (node (lf 9445854497302812360888) (lf 108864805060676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117659959279768) (lf 878297596123529256) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124077) (lf 8043699236229295472668) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 135249057988616) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 9224281871739832057924) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 927840490224205876) (lf 122606218076303) (lf 122606218076303)) (node (lf 954875284611965122) (lf 8043618178033072422952) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621357445551554600) (lf 738668407570071566) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408193)) (node (node (lf 8560081976655523119240) (lf 963883580894396494) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886822541) (lf 9371873826633658515502) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 9224470999834437779482) (lf 7852679251) (lf 7852679251)) (lf 3309935))) (node (node (node (lf 43433863553039) (lf 783715955829489692) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307680295) (lf 9371765723749927010320) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 882796795087323174) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134042) (lf 129755928952906) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 1044909887320637448) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 1126035154961088594) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 963870386754863158) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9371900844932887904296) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 127552879132686) (lf 8255283307) (lf 8255283307)) (lf 3342663)) (node (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439695047) (lf 9371846808334429126708) (lf 122609439695047) (lf 122609439695047)) (node (lf 13724936101522781667380) (lf 891802890870865956) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3506553))) (node (node (node (lf 9346855575561) (lf 981891931620196380) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 7527046284777389129752) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 630578717978099720) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527069) (lf 137455463252086) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 837756402579759242) (lf 963877534184423468) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 8043744273325080887326) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 738667308058443788) (lf 1827033) (lf 1827033)) (lf 3473695)) (node (node (lf 100617059377319) (lf 1116994973108994106) (lf 100617059377319) (lf 100617059377319)) (node (lf 972888033719779464) (lf 7600878308063751618604) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873069) (lf 7453223280784909303834) (lf 132507057873069) (lf 132507057873069)) (lf 3424597)) (node (node (lf 104465417232526) (lf 1135039058432458864) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965257) (lf 8043699252721969889338) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477846614) (lf 11140481062) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p30032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1a39ec73d062940b618a87490e8d40ae09b8074a053009c0448052a04f063c0bd50098ace157c72f4eff8aba39e275cc02d20111eee3dd8eff1d72173476f4eff8b92172c7564eeb8ace10dc23e8efe8f7717142e385c31d5d08062868eeb0f7507f60fe831b040140961d18336a04715941c650218eae1c1a80fc70502c91e863d0850ca03b1594782501b9f1e0d3277ecefd07213e467c8834aa0333e3c19b4f79826e3de280bc41d06711b4e39d86d280cb01940be50158c46180a7bdc19502f51d6e1a786030eb61f463de87d08fd31ef43f44f0f87463c3a78cc1690e0b14347bd87048fcf15743d347a58ac619b478c86510fce1e9278ecf1d02f9404e3e787baa0231d2c19d500f8ace120c1c84ef18ac63bc2806c75d069d402e09b80c28f4f1e9c2864f179e2e05ea804c13700f51ee63f287b8a00f3c840be47ab8f5614323d1c7a30a194016219834ea0070d7c19b4eef8a1a3bbc1a540cd829e0a1c06650018016083c01a86b69fff1aa410a85370b593ff611180948f7f15942d2838d0ed61efa7fdc4e30d413fe6274844a9fef036c0574ff58456025a7f9c2e30d093fc625c85089fdf17a426086829fdb1ab414c85e50c813fae16786729fd313c418686a10d3e174c2928f389fcf11942738508875f0cd41fc83ae9f6f13ec7db81349fcb053c16080eb02210d162c483449fc71154064411582a600dc25981149fc3053c165803502293f7e35284ad0bba19d236dc28b08c213ec36d80c88e2f1c5c0bd4fdd8512066a7edc0cf00393f6601583ec9faf1f1c36ec79d0db93f5610b840301051ba63ce86e9019705440654fd38b9e14942914fb9896a3ee455c86749f9f0cbc1b683409f8305740024c0982a20a2c23080c91f8218aa567c4b5059e19d40888ab98fea1bd63ce86f48e071c0c5678ab901e22a8a381cfcf15da039460446bd8d7a1c0a7e8c53505123cb679685ac9f9f03ac0718b089f9b0db400f4fcb814a00927e4c2cf096a3f1e0a781149f6705447d94741862a032c3a086e58fb61b927e2c74106293dbe7b783148d6f054435b4fa98dca1f6c36c46bb82a21f7c35d8fa88f031aec3c047318d7a1cc2395c7fb0e553f0e1458627019a3f063ef8fbf8f3a1ba27dec20b0b593eee01780049f730b3c08a4fb78df21e4a36dc6e50fb61e5a35cc6b90db51be63fd86f89f073e0c3bf4fb5865a0d127d9c0cd0dde04523e6c7e50f993ec60d081709f5f033c0604fab865a3eaa7c2cf85067105c60ae81709f5b029c2f54fab885e0d127d4c6e901913e9e7d083369f4b0de41a04fa386763e867c281668dbf1af436f4f9f9dde14327cec2490e4a1b8a785c50d1e160e327cdc3371f0a0592377c6ef0fde1b8a3e1c6b90f853e6602080049f2f1f743b0c7c50ec11c6e35e871a9f2b00ac0024f938062001235bc0870db21adc37280ca9f230ce47c7cef70ea93e3610b84030b591fb63f787ec9f17175c22c84ad0c56107c3be87d69f130cec7c3c7530e1a05a2387c70f02f53e1638587518f221d427c1c7db0fe11bae35e86ea9f03006c0574f7f82d606f27bec3370e9714343a58f7b8fc61e827bcc02d020d3c7e09b81008d7f1f8c35f47178e2e3c7c1a64f77805a00127bac6ab09da14227b9c54b0c893dc6110816b03753dbe3ec874086b70cbc1ad4f5389f63d4c2104f6d89f61a3c7a787929ec7055c25e8f628ff31fe43fd87ea9ed7055c16a82fb06553b9e19283191dcd3da62e885229ecf0cf41bf4f65805200127b1c4e10a110fa619684e11ec20fa4284839308d60d122dbc6b10b6d3d8625b84b906891cfe39f83149ebf16ac2d243e987d214227aec32d06853d6e0ae815f03750fa61b483e88c3b0cbc00246198c32144430e4f598052013a7abc5d30c292a6e35186a715352d9e35e879e967b1a8c3538b668fb31adc3ec4b1d967a0bdc58e471f8fde1c7a7aac157098e01340934f538f2a1df63f7877c8f371aec3cd84fa9ea313fc1f447758f3a1dd27a7c7fb0ff137de6fc847f1bed1c963f787249e9b092418a87250fde1cfa7a5c4710c853d262b485909e8f153c3224f458ad2163a7a1c22105b205ac0f247278fb61c9a7a0c5d30a453cfe0b58f3d85b2096279dc2d904420caa79cc5690a453cde6328c6306553cd617d82b28d9f1b3c3f287648e23143438881789e673ba43b24f31859e3cc2032c0650e271c4c368c7cf0da11cce3fd87329e631a9425a8315022a1cfc797c7ef0ddd3cb618a87c30f8a1d0a3f3c7cf0fcd1e0e3fd87828eef1fec3bb47b58fc61ed2795c25702e53c7678e834a8ebb1e443ae4f298866030a793c17902ce1c3e788870e9e4b033c0554f239dfa0d2a35ac6b50e2d3c8638b834f1e3f1ad43af4f1b87a63c6a78ec75d0f221c5278dc5611e0b3c1428647678f9e1d9a78cc55d0a191c3635a870c8ef71e443bd47798f7a1de278bc50d0e231c443f287a29e2b0d7c1a54f13874e3c3a788c7e30e091b1e3f186c69e1f1584786c6b3071d3c2e77587669e130224783c02700ed3c163d4876b07213c0e77c83368ed71e443b546b38ed6143435987a89e030f4477fc391069e3bf63ab87649df70e3c19d8ef98ec63bde3f1874a9deb009c0024ef387460cea778c50d069e3bbe3d187578fca1d5a776c7a50a193bae3e787a49dd31f943884ee782be07e2772c35106f9) (ReplayFast.packedGroup 6 0x44a60fd8eb8980f00b48154acd980e038c56651278ac23c2a892c70502cd448e1d28f0a8b4f169c2e18200a24300a488fc11700a94216842857a95db1924576511d80161ada88dc0a5017944663d490749e470f4c7915117873a3c8a607c5ab07a2303a88ac42f06f9444e0f98710a2231ee42d2510f8dda1be4098510d82d6079a803c261200d442e0c78178a21306840b74c6b8b761432632cc6b013e3192883c6b50f6544161af8eee8bff188c2ff4f879f0e0cda881c75d069540562dd9014a20307cc0bc50ff8b7e107420a50fd91ba239c2ce88bca1f724c42cd8928a1f3057429150f78fda1e4a7ebcf711fae3e3287ac74b067143ce30087d10f4d43c62178f5ca1df0e4c24b50ed88920d6a875cee902f543a63d187a90a81439e1e885651e473c8c1c650e583420602871c0850516118436c86e5019543862b5802b07720e5a80cc35f2031437e7c7834aa03340641a550dd8ad6162a86dc76f0dad43662b58396a1af0a4c32150d5812a024c1138022a1a7049c16d80aea19701c486550d185be07aa867c21f0b6543360ff821b0305432e1848148a19316ac8428578a18f188c29e50c586ba1552861c30321830a4413a50bf80f601d485ec21d013142ee21b834ea1730f441c650b789da0f9a3b6c13d03ee01ea366c6cd0ed942d62a785eea16709840bd50b185fe0aca857c2d1056542b614b828d2157052405d50a985b2086419550a78cd2198425d908ea14b188c2a04f2b82ba3caa851c41d0bbd347e1d383a31a3d3dce776850d0ece1d747b9509b8a52426a850c3d30719427e067801ea13b10dc1a6509b8346060284cc24b02e109361268170a12f06d41b985549ff7057c7fd509586f23d72818c3a32061424e3338661060e3fba848c6690cbe0b5c343508f85ba1a1a846c2930c8142268448050a1170d740c38f9a9ee70f4c7b9834aa1130b7c0f3508788660d32818d05f0a1a0f343a89030a10b1ed43d0508388d60df2840c18f190941fe1b58340a0a33bb428687670ea2414283ec24f0bdd41ee28683d3201941e61e88f0aa0ef16cc2a850758b5614fa839c1a70301369604e809f1b4919961b68f5c8cc7149c1b583568a2f199428b8662a0e306340b2506f9f3e41b2832c52720c941b61e8834ea0d71c0418a50698262419e3808738a0cb0dac1ac50639f3e0d32830c4171f69417e1d18f0aa04b1d2c812505d88ce190282dc7ed0f81416619685229df33be41c6505784ea415614880bca0a7063438846038c0614e40bd50518676102c1c7504f81120082826c0cf0045412e1b1834c9f633ec40d082530302060c181832aa09304dc03950478746411623f8f0ca0830abc8205043849a067c0b8504185620caa81fc475015d40f632985228faf1f5c3f68670877b0ef47da503b874e00f603f803ca0730d841a6503798aa1d1a81ac20b1f8940ce23c8666a0630d5c1ae8336a05f0b8434350018ba219e43334fff87463ff6781838c9fd71d3c3d6857a9fd300a47f1c32d00093f4631187a30f9a180a7e1c09d1b0d3ef616981ea9f730cbc7c5c15d1ec93dce1c6835d073a0d027a3c029022e041279dc32f1ec93cc61d3838c98130f4c1a74acf822e02c23fdc7c30f2d1fbe00b80968fcb08547e847e38802400236dc1510db51f6e0a78fb88f9f1a9c7e146ab8d563fa23e5c14f159d1f263528f8a8f8b053c79840cd88b603323dec6a718110d1619683448f6f05447f143af89560eba3cec6a51fd51e463548fbc8d5f1abc7b94789852a3cea3a4c6af1e8d18ae353862a8c531a9c31446258d4e1892089c14f022504460a78110821f053c087468f8d461a3a040c1530101189e3538626810f054c043408382a6020a2d6c6a90b59031e0a880c68193054406446718d4a19c233ac6a50ce919be352866e8ce71a9433946f78e921bda39dc79d0f111c063ce87008d9b1cec36646c58e761b12365c7910d951b0e3c886c28ee71f143b947218f8a1c823c3c7db0f0d1dfe3ed877e8e5b1f6c396478d8fde1e323b7c7ef0edd1cd63f787348f171fec3c547af8f7a1f2a3d6c7cf0f6d1b263e786c88f531f943d746c18fca1b023cfc7e30f911e663f187ac8a1b1ea428644fb8f3e13ea3cbc79909f51e563cb84fa8f271e5427d47458f2613ea18ac74506291d0e3a183148b4f1a242b185a69ff70cb477a412f829a04ba098c14d026104ce0a68132810b054c0424135829a04d27fac5631dfd3fce1ff8ffe9fdf1aac7fd46ad8d5a3fba7a5c6af1e953f963568ff29fbf056c7fe4fd585923f7a7c6c1531fa912a62548fe49ee31aa47c64f61865a3d827b3c46b1ecd3cfe14a8f708d630a5479f409982b60262049c15b012502460ad8090812f056c04b4341865a0d0204ac15b0129049e0ab8126872f0cc41cb45b58d6216d22d9c6b10b6516c635885b0867f0cb419f4359865e0d621aac32f06a90d5e1978356872b0cc41ca439b86620e6a0c0c15f03010e6619883988d0f1ab434346458d5e19120c1c15f030506160af81848d431aac35046438d5e190a320c6af0c8118fe357863e8c7b1abc31e416f82ba05ba0b6c15d02d905ce0ae8172829305540a4469f8d561a7a34ec6ab0d391a6e355869a8d331aac34c46858d5a1a12341c6ad0d053e960ad8ff49eab0cb47d24b6785be3d5238cc7db0e311d1e18a84fb16ce)) (q (ReplayFast.packedGroup 6 0x3360aa81570206312407380f30199039e066815502ae039c0748a9e81cf03bc066c0e7065203340cd410b8fae18aa066c15901ce2a440668c0508c20a2c0f78157156a056c530815515d2052c19185050652085c201812d159a1a14343812b156e0b1c165810b17aa2e2435b8009221a2cfa095c97912f60564548815b14c20554574815705f204ac17a82f10e06438c5d88be9243a001c00491c3167d2ade10b91de825b085c230828b059e2adc09691de956f12d420186da819b07bc07381591522055c55a815b14c205545748ab70a0e0c9c0a583230a0a31dc066828704fa0a0c59f8be917aa48649118c030e06100c26e8c010d0e19043a48acd0bea2fec25a845f15bd30060ac8a9102ae2ad40aa8ae9029617542f385e518022b34257845b231d07be07383290d52066e2d98c02819b039c9188c77245605645488157156a056c530815515d22adc283832702960c8c2828329062a1cfc7e286dd1f7e2a843f6871917f648bc59f8009019a300491686870c8a2b342988549096a1e740cd8c0302c2100c2b98087171200cc0f7522f81ce48c463b922b156e48ba918c15515d2055c17c82f10e06488c5f44c7782ae039c55a815515d20c8c28282c7059e2f5463b8acca45f05645488157156a056c530815515d2141c0a583150e7e3efc3f68aa117f61d249168c0108b60322550cfbf08be2a82916c5d50bc62b3425a8670a457056c5308213042e2cfc90c8c02a453141c0aa828705062b5457285e70e914886283832702aa200c3fb868f0bea19042ea85e32441489e280831d244b1824350521f82aa055c17382ed15ce488c381508d850e487a63bc5e50d0d1a360aa815701c6488c381815b1442100c160850702963fb48468a71160e145c2ea8c770ce21fd4346879aa447140418e860b0d4148863388b069543002c06540e781ce2a8290fc00904261d0290ec501063a19547e986a0954305540ab80ed81da2a8290dc795160b1e1c21c4ab78c8e140418e869f156d2b2e56580e3160929c607184b5160d29be0aa815702b229c40718a6ea4330ca42a585b6956f05540ab8ab70e05485e35c8742956f141419186470d0a2bac55b815515d2055c0708ab4a42b09f4835d06b02692bae0aa81570c9e192c88c4ab782aa055c3248ab715d5400625c9000a42714542898f76a0c70d7c831521188b2175c313520f81f2483625e8126a417114426984faa413008c04b520784460262214c46f0861108e2118429065548161d98398a407173c291520185c208640f251ff8ba615a433451fd8ad2174433b8666a3f712e41e451f98f521c1a8fbc36d06b147d620b80b0a3e707a447a51f189e21a72848c56d21210da61b48f5ca3df43648f6c4e107313d7e77690131ebd419e17582ad20ce04ca8f5c52706d615528f4c1cf02c9479e2b18710a3cb056c0aa91e387c201d28f0c62d0bd9421633685bd2109443e8878110a3bf03243728fc4a3bb137417c8132a3b70b3c33851d98dca03228ebc2910305475614a828d030546de1b28623067246dc2a051d383c205ca8e8c37306ad07b67ef801c83d307a419081eca39f008c232832a9e2b0f6478a50b98aca42e28e6c003044e086c03b51cb865e0cc41f351c987fa12ac3ca51c7865a0cbc27f837c87430e7c1d08794a38b0cb419884c50cee0f0a8e1c28f043605fc0e151c18516189a8dfc46b08c60d628dec1df03b20ae28ddc1d703ba0ae28dcc30709d2184c35046ad85ba1ab28dbc7510f6146d601783e1072d46ce33b8660a36314a42aa51af868a17ca8d6c52d1e8146ae1368184a3530684294909b02e244248d3c18306060a3463251a5812a00728d1c6a10cd146861c28358a33346648cfc3d707b23a428cec30d233713c40a451999ad20f446b5519789c6197434e434388e211b41a15195860e1a728c9c21f0b6d45be26f916ea3230e9419b518fa1ee19c277cc3a51df20cea8c6c173052a05ba8c5c1b102e146261b28336a30f01fc00851838342460a74ace9506c23a1a8c2c4bf0655460e0b782d902e1460622480c0a2ff185c30f84670c8945f6276869ea2f71b143a9517986c20cda8bbc29b017545d62978184a2e706b40c051718c263fba8b7c4651fcd45b61eb8390a2d70f142c7516987620da4195516789de0fb28b2c22105a60ae28b1c15b02b2068400e50ed8a5643b28b0c21f0b69457e1af853f22bb0d2c8adc75d0f6145662978356a2af143c2da858ca2ab139c19551538c2242328a8c4670c851d2614e8748a29f0b9c13c873ea29b1c7c0e9514b896a00ec2bb914982262ae43395147850a1764313514589d20c1c309869ca1b30ecc86c514385c2162434251418456026289fc1950a82441c0bd513d88ca11cc060513b824202a2377c6ef019144e623a8644a26f14542a950a9877e0d02820c05500a2088c04b41ab835609a40c14c6598ca42a27d8cc651f613fc663290409fcf31947f84f6b98ca3f9a1f4cc6507d13d8e6328f628f1331943c4450998ca3daa195cc650a110ae6632832a856f0adc18b82b8a2332b345834ab781ca2ada7d0c39d21093db67d0833897ff16ac2bc4adf89ba0be47b64ad9a2321e8a55fcabf15ea038c5ff4a9d953a2b7c0758ad8a26b146c28f865f01fa1982899c089003d44c635c86f2a25f061c2a0512d88fa3c32895c19502f1) (ReplayFast.packedGroup 6 0x437e86f9178a29f0d7c64f4dc39bca06546e1514d86c20d2a7cdc365032e3e6a845d08b00391c263848578a29713f41f351438aba39a289cc21d057144c61ce901087830f0419551198866141a886c35d079a4562871c35d0866127a864c1170155428e25f9040a12f08941158052a11b0b640f3508584b241e616d80aa95b31594837415b95b2356a0abc15702b6013a834c32105b60b6482fc097009d4166361870aa07b0b4412c5025830e059a7f6c2970155194633686508f5b048c055457b82d215ec384c7ad0e113f961e08f8f824601527afc30b0c2d3cb61e1805498ef0bec15c4c498ac20d848124c39813634da61bc55d074641e261ac4831e1930b68aa839a980b099c8bb818298070bf40c24c018352060a5fdc55d0a192fa609180b097ab09cc0c14bb1843a025a3a9c75306752e260f181db05712cfe0918430960f15942864b0388d2008a57fc1ad00452bf62b28d5a95f30dbc21f835895eb10c423780a895df12dc25f839895d70e8c1c547b381b6008a31ec46d0c791b1636287b295d303140094ae786723e3c84e4ae5813e3552570c37306b12b7e224835895b3159c6b24ad5847e358a565c3b706552b268b7839a957f087c0fc4ab582a24852554c55d1ebd1a26354868881c305440704aa182a6423254fc55d21912a760a68ade94e3157456c4a6f8ac2417a3f2c6a70fc9039e0a980e694430fcc90548af82a647223fdc2bd229d1f8e2df90a28fb7117c3f146db8d4e1b6a3ebc2cf0fb51f3e0a887ce8f970ecc8f747c182ba47ca3cec2cd22951dd635287ca829717940a54115853a0452076c46101d91d2629287d683df14940f74743896a476a0e0c56b240906fe0e08325037d1c8e23091c08e0700bc8f141ab8a4a06aa357c30722e11a3629390968c0b12d43ce457f853a1aba28bc02f23c9141e297835a8a0b13b48e545018a4e474227ac30d23e1127e2978358893b458c8d443db88e21d221eac29f22710d0e196834286a7119c8a943298602465a193c4c522850c762648fe486230b842608684854f0cbc0af852f0a4505fe2e1860482b3127c27e849c82ab14b4139818482970b7414c812b8d06140c322411588da1aba086c1e102dd040e10d830302fe07e2076c28b0c51039e15f820f2059033607380cd01e6033407380e901d903be06584210efa1b8a076c0e7019a05540ab80ef153d0386230828b0e8103360ab80cd156a039c0aa80ec819b039c066856f02aa038453780e3020604540868311054e487c565846102562e24538879d0fe21b9406580e701c2038c0aa815b144229bc0818115021a0c44066856f054e04ac5388b890f3a1fd45508aef0fe61f0c1748ae105ce2b9c003800915aa470c298854d1ee20c9a095c0e701c229bc0718103022a043490f8acb08c205540ab82e915c20b9c573815b14420b04066856f0a02052c09583270806056454e858915ea00dc259831d0f8e1b743ba879b01060eb41ea8059070e0fb457c431d82b60554510840306520c742d6853515aa0c8e0bf81fa82b3100c01a81d30e461c7c36e87c1010e16b400380090a62470c56a412b82aa056c51081570b06161457a8057006e30e208ac15b02aa039c07080e3144203340ab86a90d4a0c9c58385830b0a2bd402b80371859040e0ad815501ce03840718a21019a14040ab831d041e085c54e83270afe1614081869f0d42174c333410382b6055407380e101c6288410b8327019a055c1078a9d0b0e2bd42c28a7117120b042b781030f3a1fd437a8114821b055407380e101c60b04537814b02ae0c8c282810d09ea13e422a845b08c2117c57f8afd15962bbc91392290e0640b4910864715d6178c341410d82aa039c07080e314de03342b78157021a09f4145828315ce2b2c57292230e0604ac5c48a710a2e2bac3ce87f50fd63d3c1a984d515fe18440ac868d064d0d4e0ad815501ce03840718a2102961e6c201868f064e17d40ac412b819a141c19185051fda17948ff8682821b056c0aa80e701c2038c51082c114de03342b785070296055c39f83151f7e2a845778aa9021a04ac3a38a71096612bc55f80cb15fa160c003833d064e0e1429887fa8257039c07080e302aa2bbc02c815501ce038407188ad115e03342808157063a0f6c57c83ed07de15ac1a8835315fe1354381869f0d42174c59f8666821b052c07082c10e7e2aa481687f70e861ae40ad815501ce038c51080cd0ade14040ab831d021a020c2798035006e2a7455f8589171219cc323812a9553056c0aa80e701c2038c51082c1019a15bc0ab83fd08062afc1938587153a00d48a6410d8e861d1c35c810d010529a625a867481c3039c0aa80e115d11fee10b84031e59129e253866e8d13100c3fd8f70864f05540ab8ac901c62c0a0acc15502ae039c280831d0d3a1c0c28383270c8629bc0ad81590a9615240128aa90d1200240078a68955305540ab8aa901c62b52344cc370d1230d2565c0e7159630125c4c0e702aa055c88c4acb82aa055c5654b3f8ad240f2584c52d0a452bb683482ac8ca7194c82c45a78ac6169a566cab9022518163448604956f15ac01583b907312a462e48f1894c344c4043497b836a05ba3ebc62d0aa107be31685528337157c842412d886e401a095c69f0207040c326864b1611040e5768ae881cf05540ab81031891))) (q (q (ReplayFast.packedGroup 6 0x1942971c4610d6d4b862e9861a9e63158479852df831a059a91dc4171f2131a62b2923a964f2c9c5ab806115ad2bc602d805f15e1318e6348c62a5bb0ecc1a052db87b20d2a389c0630e2605e296cc46125af0a2c35d8626a5ab09d405f52d386d63d724cec98d122e167c4ce52d18ba643e2634c09f18d144fe311913ea1f315a487c52cf83761552966c0ab0472105c7d152cb82020aca964c15f0c394b1e069842701554b166e9809d1af90da621283bd06d20caa212c42508560caa961c29d258308840e1503f88da40fa95fd2b9030a0c2415c4781835e1e0401252bd874a3bea95dc46f017d45960b8916502e54ae60c1821b03094ade0d281f503014ad67da837c9dcb119477252b39a960f446a452b182d617c2957c46309820caa8afc30501811fe626a864b0d1e1fe43384f9386623e4a89cc389094a1e4c3c6848686cf0d241b340f581ea052238dc71b0fc120f641d883d0009434616f81e49f1f0c0c89c4f2784460792124c7f10e4e092244cc89711320012762c21d03fd3afe16a82b29c47011c7ef4df78d3e18526f9c1af02dd319e182923698c308848684781844605ba394cc67013e31822ccc0cf015109160c7835f2032457c1a58f910eaa1d7c3ab84ab1e221e6435a81670a8205ec0bc82c504fe11642ed8231048a1ca43c0841f0b3236ce20687a28e43084439081d282af00ac0ab832b15963e3a63bc2f502651f361468c768c071f3477487570b9a10dc1308603213936be361875100260ce40628417015d07b606781ec9b5b02a405784c3024d1c5e21b87169b1b149c2914d81831a3c9a240cd811b1a11fc2408ebe9b1b3b142418ebc9b0336cc6d7847d1b5935fe6c68d851b0211f46bf4d8d9bee120c2408df29b1336247148d8b090638826c4cd8d090211f46c44d8d9c46363294ecaef25394ab627083eca5570a5c05d52a9857a4aa2401c4c9024d1cc63988802a5530a0439e52a784560252952c303043e0ae2951c5d10be217ac23882990c854a862c7858b05c24a7e2608682a53b118c616529b896e118c26f832aa533057c93b529788ce18bc948438f874a0e3a94ac1230995381e1d18e06a527155c2a882291eb54a4631d8475018202f4947c30504e94a3621385eea5170adc944c2b505fe0402943c001250b045c080528389d219a2940c515052a0a642ab527f926e24fc1a48944a4fb0b7412c51859eba0d042319184a4f703fc2728104a4f3027c70252779c0a49d604f8dfea4e707cc7005271925223a42b9892ca4df057c002526d84ae05c255ac2f115694876018921c8d13054c3444a9d8d462a728d6c15f235949ae2b28e5e9613057c58451d5866247522ffc5bb0bfd1f5e35287d6a49314b492451778b9a45da3e5c56b0f95478e01891e2a2e300c48b84af98a4e2be2570c52715c12b7e2958ade832707c40314191832606447a65269822e03fa933c29704b14996248839aa4c70cbc77a52618ba215a4153525f84420b840f5525d85a60aca92dc6770cbd49661b28197230d495e198852902be15b47b452558a5206b40c1439f873e106a929c2571ba149460da81708a2f00bc1f08516a45f057c7ddc3311f7547862e791e0a18b48bc8624f498cee3d22862c7571dd20d2c8628178a3c715b48f151718ada45c2812c23920490a860dc82a09a4b3a8c75990e11a493d062928f408e671ccc1564f9d9f3a032a927c56b1c6d4936231861aa49705c40b9819f2375492613781f70309491e2ab9245845216ca84dc5292135490e2e7862d0bd519462af86509613173c584524188fe399291fc6770b1548f60f08f2aa47711fc1c85239844e025a90ec56b2439455e288867723fa19848ab831b1fdd48a62f6918b245143160c390c4a46f0a3c13a5235861a1a82919c023003e48c611381bc82ff158c0bf522f8b521692916c5d11e71482e33b920b23f948ae33b85f0a45311b43215227830e05ea911c5631cdd488672d85671cdd487e2b18e649dab15942b18ed4819b0e6406683b506551f3e23087cea43b0f7c19583b509160e6290cc7830875388e23f8e22a393088c84647098e1205927b7cf6f0c4d458e274869e8e771cec21d50478ac2411a28bc3570a2e0d6a3e8d1c90c2915ee11c857a8837106c20c874682ff1e9c3e8817ea1cb458c8724ac98b9e2b2235ec6bd100547562b68f40959318b42f745178a2e0f8456491b4a34f10b42f851838c5a1852188c5ef062217b2884ce6f0b9638ca872d18321ca0684884818302e2086418191d50571426e84d81a302e2469c0b75215a3aa3192905c65f06021a82902c29922a147ce1548dda9d5b3ab42dd8eaa9f63442487282191f613006185917c84cf099c60051f18d3e187a76cc5631db1039e13d80e69f2f18a47cb836687cb0f9419551ef8636079a8f2cab90c09478e24a8398a3b7172474c47bf87ae1efa8e8c67115723f228e5c30303f145661cd9159072d472630d830722f945661c9915922de141a366c6cd071d470e14986449dfb0f4c77e8c088e171dfc20f46cb8d961c2a8e0c3cd2009463e8c78672a2f345e43d051a9844e02523d2c5cd09020aa43d246eb8dd61fda8cbc3ab2005463e3f5878b090d45e677b9002a1d743ac3a651778b82172c76e5171892a0e6a86fc36121bd15ee335857aa2ab08e40b3471784c21c5a8a9c55d1c6d) (ReplayFast.packedGroup 6 0x3b941a881ef0895354e11082190446053c2ea84a102ba14540f4856f07761f5c4ee89ff104e24b447186a908064bec4f48df51aa626840108555001a14dc6424d539aa63b926fac92d13fe167c4e54d5393fe140c27e853103de3f5c225805f06a2272a308c771098e0e1423c85d505b2140c27e815d0c2215bc1e083bb076a3d0c79381e50636080c10c8df48c23131c3b88881110e1a94358887502ba0b6428f85eb053202ac1c284790baa12840af800103d242341de804b076e0c6c10c8221100e4c2c42f885902a6100c97d88791f1a21a430881ef04ea219405a817702024762308c85f100e140c28f815f0a36190c77286110c1221c478388650cbe017c0bb8d529f1b2164403888102be14541ae800d0a6e00842aa8cad016e05dc432477182ba08942c3908c870b3e341c284c7097221f21c2c2d90a3e1ac42f585d51a721284000851b1f6a3ecc09191c900a202ac43a886d0ade162c1c2877110d13e3616c851f0d6217ac2ea8d390942000428d810901563e344fc89dd09723d844db8fb3239201442b7858b070a26843b8c457066a0ebc210877f0ee10e1628180170a920e127d9c51b02ba3ecc0f44f8d821234e416c84fd000205743eb8fc90ade1bcc37a81e9211a1ae43fa91c90636088c10c82250e8612e440f892513e2191c7c682b500b2016c0828149115934e616c84fd0a3605740198f4303d23c9c0f2856f0636080c1928219044a09642ea867f0b16131c25c83bb076a37d469c89f113f224943ba80df056640042ce869f13f534e616c80331e86057479381e90ade079418d82030432089419282590baa19fc28d858b098e12e41dd83b51bea053c35880ab09420004074877511c62774413892d13fe100c3548d3912d205dc8ec810125f602d44f452fb899e1014227870b0f2947660af851b056640046c44d39925a209c00080b7016627a40398101116a101402d8d389beb140c27e887d110e2164403885f11024c2c20184a70fe61ae43e18ff30f22167c434853110e20e141f6800700b20212358c51b02ba12fc26092fb0d6200cc6fa81e905b23ece2c5883d844a0792358c83d085a1ac241ec4c3097e05742b793070ddf47240f446b182ba029425b84c3098212fc28d800115de4c242c8858b05b23cf43588225063209dc14c81e500a247647d986ef109221447e486f50fea1814323864d056a20f27d9c9f5140a3f2437a87f50c0a191c32682b512fd1bbe0a784fd0942147c000851b0d4e118437789b713f2238c7d986470cce0acc06f8101261a4c3c4e54fb393f2057c000815d056a04144c08d7f1b120b040c68fb28ddf1bbc7e453118c8e057c0ae864d1afe36240c688c4a3b313f4250800110fa221c436882d110a1a940a88461261647643f886730586219c15980df02024c34438930f80da0fb2986c4d122730fc489c51d988c24762985c6470c9a0ad44335309898612fc97891c98002057402891c900a94bee27e84249beb4bec25f88f5260e146c26085911bea146c0008aef098212fc2c893071d3e027c769530789864bec25f88f50002015428d8aef09fa10949818d299a520e8c6864d299a52027c690530387560e9c72052fb8002130c25f80550982057497d9303039e4c166e9809f1b954c0e6899301813e342a97fd2f125fb397c6fac3a51c8d37b66f683a51be94bee28d859125f339a497bc09f1c6d4bd63268e78a5e7221c2bb886ca5e334b404f8d22a42312a408888ef01be42be17f90ae8e4710fc28a91bf02be05741ac837108e606fc45d80af227a14541ac8473106611c4483828b06e20d6c8df88fb089a13fc0af815d051a02f418282750bea4bc4406800901963efc3ef92110e4624242ea927ca5e301b40a490c901254bbe6568ce504c2332a976c46d01594bae270832a8083033c0f6804100394ba609b80bca57f040416a82b499c7033c05e41a9834a06a415c4c9f99c6327c11f8ccaa55f139c8c24f99865e05744bd81b51f32492e1b98020a0130c7c14a8dac9fb313bc0368149062e0c6418d8305012e02547d78fd924953b568048ed50ac23992952c09f1c614a766cb809f1b1d492e04b809507de0cbc7e080cf2496048c05480ab085a09628ded1bd07320124055529b9b260274727524b887e0caa4c4c56d0a2d261e4c389890a45485616882b898c7318c90a4f8f98c63e3a8c2cc63230910966318424a43b318c95751cf98c64a921b4cc6306d146f6631929c985b318c61651bb98c64a6a3e6cc630f9945966319164a2df318c95f516998c6492a1e0cc630781426e631909aa2b3318c90e4fb198c63ec2897cc6322b10f9663183e49597318c5654b8998c62e22211cc630845431e63191baa02b318c8de4ff198c6473a7f3cc6322dd3dd6631916898cb318c6324f6b98c63fc23e9cc631fcd1ec66318f6a87d3318c1f4478998c63dd2300cc630f110cae631832a8573318c15c45ff819e2bfa2cac52f0fa61ec431185ff0b2a431c29d818706ba060c24f825b086640522ffc6230a5e1f4c3d885ff0c0210cc12d835903060d7489752e787663ed2972c2250b69481e35182f31f8942fe02592068ab305bc0b883411eba161c2aa85590a4a11b42f382990c814116016813f217d3be62858ef88d971594822403d8d9600f28d6c569235949ae2ae926aa1bb0ecc86e46518b7a)) (q (ReplayFast.packedGroup 6 0x128428a814900da033c05a835b1386278c1bf8a21132d25860af815d0c52207c01a820f1a3225a407188ad019e02cc0dd896111b20b9c13d87c492d333e420e8cfa8e07039c0ae86b101560a5c12c82d10c220d4400084cb00aa1c0c4b48d3319ee00ec0e789b71bb219b46ed4cf799ee3472699c9810aee25c267bcc75136e33866868d0b07460aa4688848b19ed0a961528d0a98eb19b468c49698e06146c1a886110b22057435880ab052e096419088f512121dc62b887218b662412381c51b06a218442c8800100aa039c0ae86b101560a5c12c83210e0623d447d8d17006e203404c801711e20cd472347038a360d4430885910002015435880e702ba02ac14b82590642345c01a86f180762064314c0cf013103c609b80fe81cf03340ae86b101560a5c12c82d106420c5c30883510002146c42d887d10ea219c25c8f6100aa164443692f30952039c074848b01e1039e06f80e689533d8424480f1a5fa34bc693841d1a5903a60ae87911b05039e43680ab01d231d443480e725fa34c41548d2281d33b241548e8881cf21b428d80e7019e2154281815f01320dfc4038703007207e4678805b10bd039e28184fd0292033c8da837e819b057435880ab052e096416882bb064218441a8850309fa128428f815f0002146c23c84cb0cce0414074856f1fca03341dd84810952216c443887510ce18a4352864d01e219cc42a87f7019e02cc0dd809910ca216440382e701cd12a628f86b108f2146c0ae829704b20b44308866702be140c00084fd019a36246bf856f06420c5c28a84a90de218a407287211132190405a80b323e118a631487708de303ac6a98629883a365a254c9dd12ea12a432691e481d300040ae86b101560a5c12c82d108f2041428d851f0c22199c19086290de203a44ee89750f5b03ac69940e98a060a5c320851b02ba0964168851f0c2211e433380e9130203ac6cb8da1080a193c4f48609141103a628182970c82146c0ae825905a2147c30884790cce1eb40748da10c9226146ce86090cda25dc2028db68f5b03ac2058d968de3000423c81050a36147c33380ab02be0574443887510ce19346d080f110aa033c05a81bb10f221642028e291bf2063467046298002057435880ab052e09641688479020a18443d68629110a221c2eb88748c531ac430882d10f92146c28f84790cce0aec190831706a213f40a780eb09521bc437a87d91a66242450289dd0d4e11646d0864f14121a742fa8d97080a27a48a2896904fe0b9c18a8629042214c42db89fe9a6719346d047c9930225fc2eb89748f5b00040ae86b101560a5c12c82d108f2041428d851f0c22199c2658321062e0d4428184fd0f5a2b2c6998d5311de26046da89850c921f226dac4fd0d3d354e0758d9c9a67146c28f84790cce057442d888710ce19343e4cee11bfa073c69947ad800211e4082851b0a3e199c055815f02ba35fc6c487710e42221c433864d1cf91c860af800102ba03940758899019e02d405981bb0e411dc66da8db908fa36fa390c98112fe25d44bb8953118a101413f818f0f911846358815d05ba13243088fed04b1184625d851b000213141cc86b109920b741a88239094217542f2867f0cf2093c05586110e421dc408082ff02091dc618d8ed5000201547da815f02ba0adc6bf8d8909021dc43c887ad10ce31d4078886910aa1bbc18283091a732164432817710bd1eb616580eb12e225fc4ba803b08b20cd43d68fc68ee323d442d88fb120e23bc19a8d388e431284358835105ba12ec26284c90baa179433c867f049e057405586110002015428d83991f6a057c15c82b5020a35fc6c484810ee231d439088f5066a23ea63ac875066a21b23b8c51f0d6212ec2628fb50cf212841a882dd099217542f2867f049e057405586110a3600041cc82b5020a12040af8d891afe0ae41018ed500aa08e428a8d5310b6221443a88670f221a9c22c82bf01e21dc442a80b3016a219443c861b04fe0b9c20285fb18ea3f126a9c72111f6241c4778d3988b212a43d6c7710de11c8639080eb0f2333dc0e78d9a8ee31dfc3ec87711eda059c20f8f11081310243d04721859625c44bf8975007611647e386f10de61f643b888c5045225f42ba87208ee30a240c7862a8c2324044fa89d5135e21f416584590076053c7e386f10de61bd43ec877f0f86108419a89970ee20ad430889788ee31a9c172831b0dde2364106828906291bbe00d8f5a8c23057c0ae82b90406184414488d9044e006c114821b103e06fc4f8892507fa14c42ba87908c231a9c0af83150c4e0b9c2fa827512c10e1601a803711e90d460ae838506a21314264867f0ddd0e1616c86b102ba3cf419282970f5a07921a8c2d90d620e1423c8351252a3eca1a8c2d90a0613f40ae8351211a0f040f243518c221dc435882d90a3e17ac14c83850baa34e428184fd0a2a0c6c1018223043208846a983b71dca0d442aa864315be3c1c1f38df49e0f3f2437986f50d721fd43a186470c9a0ad4462897d12da100c00680869dcb209c7e486f50fea1d0c323864d056a20521a8c6b11a720b641c287710c2208641108d53076e080c18d814f098e11e42ea800106a23f2437986f50d721fd43a186470c9a0ad44be810508064c4404343518d620ef42ea850309fa12844ee89ff0d52100c97d89e91bea) (ReplayFast.packedGroup 6 0x221c4ee898113f20b2c07581131b2e072c376847b080a193c37c89e91412182434e84f505ca04c445a415782ae039c07484b9073e219c43e864d039634741db92411cdd072e00080e701d212e41cf81051b41055e1de86750002039c07484b9073e041408580cd0baa0d4428184fd0fae15bc2b986cb12f2225c07281cb02ae1bc66ca847d1b2d1b2e000864d13e222b407181cb0916013a33ac3bd01d212e427e86750c9a192c26589fa8ceb039c07484b9073e13f44bc8649130a132e186869e877b042c16680cd0baa12848e8410b81d212e4073861106a21ac448488fb077a042a254cab90e850e7e000839e877b0d44308890901ce216c16780e90972240428f80cd0baa1284000851b0c8e400432f874305a20c043fa82b30dea4844080410b8002042c477839f85a24a2a085c90110b6000415180eb0c9a04142058dbc81d3039c30883510d62146c7da84cb0b22042c07488f51212216c477839f006e20341de8571120a122e11585b2877b0ef472383a51c6e39e472f82a90916366a1dec48926064bf21cfc3510c2203a448480e710b60b3c08588ef0d6223d428d8591000201542658fb5019a1754250839f0c8e47421cfc39f1a2d03a6085851b06a218442c8800101ce015435884cb1f6a03a444389b7130200ec68b8d2909120e7e6708d1c854b34041d18d02839705743c88cf481d3042c28d83510c22164407380cd0baa0ef4436897101d2072c73c8e3705521dd20e5c0e902160ef44b880e710da12843588611019a1754000835100aa146c2c8839f059a1a9428f85eb09fa05742b989b303960e140e788191b96376c11592a7055216dc6be862d01fe04f434e41cb92e23474152886d029e00040ae929919fa342c0e582a90f22044c07f86f509ea0c54305825d12b103a61de80e710da12843588611019a1754000835100aa146c2c884cb059a191c244848d0e861fd437a80e91f8e10260ae81cf258903a60748e5f1cd238dc2e686ca877b146c1a886110b22000407380550d62132c7da8577077a122497f43bd894203342ea82cd0aee19d43fa86f50d621844073800106a2015428d85910996042c7da8e79077a345c97e848b01d20aa471b439f859a147c28d8661073e15dc33a87f50dea39e4204888b090700ec68b4409859a192c1dec86700763f1a1cfc15d12e226ec3258e791a3a073c6ed410b8a360d4430885910002039c02a86b109963ed40af82d102160adc15a848b01fa0b9418082fb05fa0ef4204888710ea21b4445886510aa217c97986a5059a13740a6820525fa349c6918d091a5634b412e839e88130ef4168810b056a0bf4180831b0c221ac407384cb056e03f406f80cd00020d4402a85d509420b2c08886ed0df210242418a09116a24b48ee805900b6025441344838aee1dd2204c9bb113e24648ee805900b6025440c43bd85a2042c15a830105ca184435880e709960adc07e80df06a21284484885b121a223c16784dd221d042e168851b06a218442c886b101ce132c32e848d05660c6c17e810b121a23a42ce872082170b4430886b101ce132c24682b305fa0c6c1728f350912191c06680ab0a360d442c8800100aa3ed408583bd25fa21b44db89591232053c1658605070a1a9410287f7103240b404c827b002a232a1dec15d039e374c9298dcb1b9a35f42e6904682170b4430886b101ce132c24682b30636191c066851b06a2164400080550baa128497892f305963f1c37a87f502161d0c4db410b8aea15dc1de40e78a3e184435880cd0baa0d4411c84a10a360b6c26384bd0236048c05080e705660adc180865e81cf146c00083990b223ed428f866701ce25e447789711a6603a497e8d2b090634c2073c51b0b223ed407389090e0612a2073c51b0b2200041cc8ed51f6a042c25480e725fa4bd44d7410b8586146c000839902ba240441988fb1afe193422d867102d21fc4788877f0812107a066c61106a21ac4250851f02be000428d815d019a0b6c26384bd0236048c05082590b220e6418c827705320a5415986670de22424480883311f623bc48388bb1b1235fc326845b0586175c0c7810a8de3146c28f866700020e647da815f02ba1bdc25487030de2039c3f892fd0dca26ac4d78841119636246bf845b031a032a381c51b00020e640ae89b713f24bf40e78d7e8953146c00083991a2e347425489b713f212041d18d10895315dc25446f79f6a25c469987c925fa34ba378c51b00020e6415f870301ce4bf433984a98c9a26ba073c51b00020e640ae81cf0aee35fc4d740cd82ba18441a886b10a3e000428d80ab052e096419082d1019a199c25c80550b22039c48489dd136e12a42ba83bd8b6627fa073c00106a2146c0ae86b101560a5c12c82d10a3e18440668667097201540738321077a1fd437a8fc9070a1bc4314880c877b146c1a8861102ba1ac4055829704b20b4428f80cd0cce12e42c8864701ce0c8430283bd0ee223d21dec5770ae616cc4d940cd81ce03340ae86b101560a5c12c83210c220d4437b8f61077a3ed41dd89f9120218a440f80350e07345c63a8d1c8def039c0a780cd02ba1ac4055829704b20b4415d8321062e18441a8850309fa12840008703097227e4082890113aa25e4352896100660f040278fc70dee25a445680e31b2e36846ce841d0cda36c24b4c50309fa)))) (q (q (q (ReplayFast.packedGroup 6 0x40858aef0986130425f84b701d213f4250851f01d60b4c0c5856f1f66191c32f803300a20c0415980df02020454987811b10e2221c436838909a20b248c7411b822a042c26084bf01d2128416381130de61bd43b987f50c0a26dc4e5838907e20eb208ac10b0986130425b80e9094227e443e82c92291039e28d800102162bbc26184c1096e036c28f815d020a199c0738979022a372c1548d7c8217033406d815d0162046c96240e981b60334000851b02ba192407484c7097a130c49d8fb5073237341d18dd081d30334058810b019a12dc0748628822b05746f391f31b0903a606684c310c612fc25b894f0a3604542b780e90b21045606684c310c612fc49d80db0002057407588eb00aa15dc01d8d0681d700040ae81e905a60492073c51f0002146c0ae81050cce35fa06dc0e701d6036c2b780cd0002146c0ae84c50976130408a893b07323ed40f488eb039e34a2073c0eb019a0904073893a84830334075894f01b615bc0ae85710aee252c475822503d2079c16f82d30c5212dc33a40eb81d6036c066851f047e0904085864d0d3a17c433a84891a311a76075823f085a0ef604f8e6a8483033412080eb047e0334000851b0c9a1a7457783bc8d3b033428f91a71cc119d60668be8877b0e6425e80b08217033412040eb819a03ac08582418982132405840eb8c9a0904000851b01d612ec1cc8e3081d7033449d80db0ade05744a785710aee252c07588ea8483036c2b780cd0482193449d83bd074e23ac6858577022a253a326c0cd01cf131c07343bd82ba15bc0f480cd127604544a78571129603ae11281e705be0b4c07584b7016103ae49a8863129e147c000851b128e041433380eb0c9a36aa120c0db04820ef468584898ade073c1d387c0877b090406d856f02160456000815d0992015402882e102290906262810b81b6033428f80010a36042c2f880b10246131c25e8fb50732090468f8e8307563482120c9b71356177471c418989120e62085c10b085a38e2092c051022b088c0f3410b8a360004577841701b613f471884250ac238b471980e5874616fc80840db819a13f4000851b253219240928aef097e130426184b7085a109405480e5047e38dc7188e2d1c66162c2c88225021611fc23e8d8f1c7a04140808f6b0c220a6c06d8051208232c4036818d119e0e24465410b8a3616442c58225048208fc94c887d13f226bc2ec83a513ea342c08a829f03c6236479b8189021503967308e491cd6039473e847d135e0e9433a40e58a3639dc2c8858b044a4a6428f86670cbe0b4c3088301077a0ae415980db01be32f40c680e48ceb21f43eb89f8824b1924066851f0a3602c40918125098e13247d985f10b22192e71b823f1ced192606680010a3619240588123024a131c25e84c91f6624ec7da83990b224bfa324c0cd0002146c25f84c1098612dc49d88630c5203a4475859100aa120a314c94710c6253c28f80010a3624d433381050f5903a628f851b05a6062c32f830101d111ee0ae822108f518460ae847b85a607921dec29b000201540288221002a3d6a1dbc58703d10d4614180ca83930b840ae8585044a079a074c2b301be03a20c5c0012515042e17287c481e7057c10c81fa81d3033449d894f059e128432382af0f3a181447587f51f661bd4019811281cf12fc05840e591c61dd442c40cd831603cc074851b019a039480082d10a3e184435885eb053212e432f83010572042c07383510a0613f40009299076e344c1e0804f1cd208ac113808f0392063465c43b78a3618441a883b7077a163497b43bd81e603a428d80cd01ca4004168851f0c221ac42f582990972197c18082b90566039c1a8822b1eb24c021dbc0f326024a640c586b101ce147c30880cd0bd60a64074851b01ca400416884b90cbe0c0415c810b06a20004027822b044e023c0e4818d013e32c20e4c8e30ae623720c5c15d260903ce35880e70a3e184406685eb053203a428d80e520020b4425c865f06020ae4159810b06a213f428f85eb02ba03cc9824157813e374a079d29901be073c97c851b0a3e197c2ea858d0456087c114920b0c1634e401a8775104d039607484b901ce13f41cf83b701e6062c0e480e50c9a21f40ab80e3099622b20abc0e909720edc0e480e50c9a039c43e815700020e7c082810b019a17541de856f0ee90ef6019815d077903960e480e701d212e4085839f02ae0edc079818b0066000408284fd02ba25e443380e50de20ed41dec7911af903964bc800101ca132c44c41c98002039c07484b9073e04146d0809b1c79062e0008105111627ec3d6898481e70edc07380e909720e7c079864b0c9225e2079c10b076e0b3435281570002039c07484b9073e041428f86110d6203342f582990baa0d4425086710fee3684079897910ce00d407288151132000428d8e6f08fe3f641cd8e6481e7147c2f5815f0a360574176929918da376c0e481cf01e640b473c887d0316163401a88d9103e152c91843b78002039c07484b9073e04143088887130227e407583b71412193c6d043b78c221ac44ee80e9097227e400080e7073e041428f8981110e03ac6cb840513d2042c0ab8035104e00cc06685eb09fa18248a2869d09ea0c6c0e5c6290175055e00080e701d212e41cf81050216147c30886b1019a17ac27e84a102ae) (ReplayFast.packedGroup 6 0x3f741ac505d819e02ea82cd1f71fbb4abc1ab41a3834649b2690c4c308611c6e29c845d1a421c6c7ee50478a5a492495c82b883ef07dc8d5503585f60c1407f502b94420c2407f501b813e332a6d5c5611b553b7675c91c120153b6e7718edd0b863b6a771c5c90b8a3b8a801c56522d91fee15e822f0ff61cd41554fed841a0b1418a47cd85a21f327f0c6571ead09262ee82491fa93f3657090951f9e140423184bf1f93139c1954d8d865e36327dbc46d24993e9e29291829f2b11141ef83549f1b0f4c1a54f8586623e527bdc5d10c76109c83e4bb180de2ec27b6c5bb0c4643a21c6c3d70aca0e941c64f61851a09d418b8258986b159c61a4f4d8a5e060a79bc2611ef53c8e2e385c11db53c1e14d81c29dcb41640084ee18b96157c76c4235846e08d43874ed9831e37f63d187a11dd23c446fe817a9d971dfc135861a9d930e947fe478187a2449a021c33d019e3f343c08043012a10942228ce3028a109274ac5651e153a062ae87a30eae4b6a153c56d0ba20a9a73bd13d2341398612d92269c9346ac1368309017538a604f8e0f8136365a6edc0af015606e46ed4dfd8462059a6fcc0cf1bcd37b61d590109bb306346ec4d91813636426f3c37d0045377e84280ae9bb70b6c12c4dd984c21c3a6ebd1f90a813736130913e8e1f1c3c0b34dc386420c9412c4dbf851a02ea6dcc3d1203136de2e08e6a9b6b0d840c68fa69b630f4c5374dab87463c8a583c3d122062c1a6d3c44904e603041ea861a9b3b157476c4d01887e0dc41ac4cfd873a478a2cbc19706c6059c38387570f520d2c2cb853e98370d7c80d90029833434c0554c1588d202aa5fec09f1c852ee604f8e5a95e71e241ad4abd89aa3402536c229051e0ae2530c56f0b651cde7f0803514c1193e0f590f903c906262b68188810b087c5dc822b14da08945cb832104060c6c36c8737010e021467e8033006a016402f8af3157a30542778149241e03dc06f8c1917fa0ba415f82ad0c8e193c34f8c1a9b3709ec0bb82649737100467e4b8588020ffc51b822b17352ab655680df09aa03e407b8b99170a10143278484955b128c2578b9901f22ab26c2c29b0375360e27690b707de00bc1cc4113896a0b3c0894d7f85e2136c09a4d7d801609f422f80ca9aa7162c900858e95eb0cb457a80b09a73138c24b4d338d521a945004d3189de139c05e4d2f800640aa696c29d057129a61678a689a57053c25a90f70c091536114854d0b6934a622b83351ea5349e2a48f4a9a470dd47ae4d21850a18aa68fc5e30c8919f619083170d3e19f42d94d058c6e0caa681c5830b6534062fb868e99ff178c3204cfd80b633ee10480848bb711642ed4cf9880a133c90d4cf789b63eda67ac4bf06553386013902905be0142662c475053e1902657c3490875329635490349937182482e4c9589ae443a648cdcf1ca6073c687470b88020a0c88e46718ce21c2c3f84c7582c63d32636c54f07b6190c2e785f098c7058c5f4c73f15df1c7c0ea4ab98c8a06fc0e182211e55288616882fd057127e62e4912c8e1315940e783a70b561c224f8c09f013a369a1f4c52f0302060c0b8816f0606318a0e0d0d903820fa496e49e38b8a3e7c84e471387b207cc38947418d4611540a882f90e81251e238832a903f207c4a388049387085410689049073246c4e2859d139d1bde37b88389367110c1ad49af864a0c640fd49ab9086003c4c5481392c63f5c4094981994632bc11f8c908eff0a7c14980c113020a7c149877e93030a7c149897188ce03024b4c00b118d25866e1818d032e383a4a3c00d107d24ee1ce80010a3605740e38163007215dc02985911a0d24060c78c9a8f5b05743d648fb831e325244bccc306be3312443c15f25dd21f60c78ca506be329a433cc99229e325a3d6c7ad1929219646788c70692235a40fc009001e205a40ac4e90cbd1f163e287f50f5b057c3d647f78fea330c662835f19951fd674a87c986c60d9474047c582ba32546ef83631bc91eb6651818f19951e4645e816311d11dfe06686f306551dc6275844a8e4321a443c834910e11c0e16080e3221d1bde418817710691bd606086f389d602ea378c15f246d1af609886bd0d1d1bb635482150e79189e26b84dd13d9176e2ed82850c4d1b2e17d90c08d63027c765469d80020adc17e92be8ceb057c0fe464d871238ea324c465065518a6233832a8813034c19543e5819a14541ac843f07c90fc62128f5c8713027c73642c9813e38ea163c15f017a430c06142a98a9e06fa152c3fd0962020c33987ed0dad09067c28168831728144ee85db129d037606e80aa824b05741c08115024a325c64c835f023504960af815d022a06546e283650237267c29a899a822b23744708533118d042e1108f5a81d327241a4899e81cf457c0a440db85ae0ad2066c0010a36057406d810b097e13042618aef01ce045402a859101d203344db89090076341c08d82a481d3146c08584c1097e039c08a85910002130c02a8aef01b60574436885b25e6341c2158dec819b146c08584c1097e039c08a85910002130c02a8aef01d2036c066815d024a0e140c58dd11bae37641d385d90cda1f0440c89b51bb615cc05489b3053e10241158f6a831710b4085412581b60574000810b097e130c073811500aa33fc04f8d04823710ac08541158a36)) (q (ReplayFast.packedGroup 6 0x1d1c3978a5714a6295426a86a30e7e0ff45284747947228ec51e86a309aa1cfc1fe8a368e831a8c17b8fc48e5f0a1c38cc2c502c63e7222fc22b043e0894101831b1436284c50c8a0f14220a0416285b10d42160c50e8a170d46135417b83f909561d1a0a5c15302a2284c5078a1502c6316c6178363032a316424f8c4a825718f42f0807905e6098c0e8814b0b6a0c9411591510c8618fc28184ff0256054c0a88a0c82571754115822504060c6c22f871902560e741fc872f0b6215bc35087970e822ccc58886a309aa00e434547418e821dca3cbca0d22c61354517474180721d023b9c4ab07f22c6c35184d51a511d0625583f90e160ebc53d876f0d4613543c9472f963229e45989183145904ae101822b08be04ac53c8b4d166228b42c1870b006643c41e5412b8456087c112832104060c6c22f85b10b062cb45908a75162a289c3508283058a1004005870b16a21f6c095874100662a9c252920f15a51c6622f8a770e320ff45a547199456002c2008b2f05062c5c36ac0390d6d117e22b845f14ed18f603c8b4f1a4d178611485b48297052c5a083fd8b0616c20a5c07905e62d0c13184ab029616d2179c5e30c79098e14c85e50c7d074623a829f0c85066614e81730379052e18d8203064a089410f822b045245443218d27163e2c4c5a284ff089a11d45958a2514e60a0c162815307fa04ac3508b4682571a8c17b84d50e8d01e62fa86070c1a14b4295860f0b6a16c41018225043e08ac114856f0b0617840a5812b0baa18bc2f1867f256a3ed419584cd00f2066413281d116262cac5a18b47166a2d145128279058a12ac351844f02a6463a0e8c265033213341fc81d1162e2d6c59c8b5f164628ac59784510d46054c13c82c50e8e12942d084e116a5074619a826305e60742132c26516390bce3518c5f18e231cc58d8b29145e07cc1b18039188630cc8148c3a84cb0bcc1778b2884c705340a98a1f144628bc2d084ef1451074625583f9099a34a20ccc4cd16822d2c5138b2d16422d4459b8b1508ae054c2008279058a0bbc3518747094a16842708b4880f313342ea816d04060664132827b03a21b5435182f30ee62e2c5ba8a37172e2e145b6845702a605dc38c826309462e6427284e100f22bc45c983491a91098e3cd87470e5e08f4131477385e61a8c26684ab0ee628d45c78b6b02a60ff4227879b0e5e366a3b9c4ab07f20cd4694815318ba05dc518473f87f212ac69446d597422dc45c88b9d147a113c0bb83f9066a12ac0a98c5f1ea5074626681d10e7e30345dd86d517c91cfe13d873f066a1dcc0b18ba914ae0bbc0bb8c5f07591dce19a83f90e32315c62a81770d1600e4525473f895609ec5358bdf18262ed40a983fd058a058c22782ef02ee31343a341d184f6133435182f303a21dcc25587971486293c5338177058a058c2278dc518961d1c39f83a915dd1e5e255827b08ae0fe419a8797147e05dc38c8c5d0d1607343a34797858a058c81b477394c6294452286d582c605dc38c41d185e61a8c13d84cd02a60eb43b98401001a07445d281770e321e5c0e680870daa1cac6cd47978802115c0a984cd062a1d1c36e84a317362f8c2728ae283a3054c17986a304f60b140b181d08ee709ec5eb82c502c6481c393823104850eb60a984ab07fa00e434583ad089e2f741628c62875b00e41fe81530f2e1e6c35c87731fda020c1d68ba300b2017c1c383eb17b11a2e25584570d1509961328a4d17a62dcc5e68bd11796054c35184ab07f200e4227868b8f2e1dcc1d7426584ca2df45bd8b83146612ac1fc86a302a634a2132c281058a058c52486a304ca2eb45d58a4109560fe419a845702a61d1c3458dee9493297c5f58bef0802003401c83af21b6021a132c6a305ee099452c8a5b08ae12ac1fc8335206d099617b86a302a6074639f871f03a106660cc8bf717022fb45d78a5d179e1a8c162816300720bdc0a9828117d106660b6827b14ca06645bb8be117ce2e9c52983f900720bcc0bb800d010e1b543958264833329940cc8a39001a00846564199858a058c38c81771786066452447199b8a37241af8dc683330bcc351827b02a60034903873f0e321c7c0cc81d502ee00e45db4a6584f62e346088c0b14ca2f6c16286a305e600e40a98c62995b219c43e8cad02ee2dbc0b18ba6a31f0ff43a3518380721c2a8b1c45b02a2289c5178a2509560fe419a86a31ea52d760c6818f197517862da8229044a05bc2d8867707aa16d4192864508da0c848af80ae8afb458c5ae85d30b6a0c8419285e10c8a140c2be8686a2db19dc2d84b5da2c6052c5ae85cf07aa45b418f82e325da19128b6c3d502961a0c26084c9015904ae1908325025515f62be8522a2c72d3c31f85e18bc22d76291857d0b612d3e19285b4894b2d3c25284ab16b92d3e5a784a31695160626285810d09457e14c85e504b112a617c868e822712a4089514f89d243e2836c7650eae41b28a4c09f197144fe65a833319264a640af8cbb037e0e040c7835f118d44b62e8922a8e1f063c38751278c5a143c3a48557045206ea881c5c90f4143e62e8856924b543a612b8f2b24da4b0c2f750d98c36185c1809162a1a7045c0544737841e1cda861c5110bdd03be22d80ee936714ac4d950c186320c7c15a5085888241f6223832aa01b2fec1ec900c9fbb) (ReplayFast.packedGroup 6 0xf6477846798aba2ffa27dc379212a49440da8fca84df2b7c224852704e605545ea80c30a9e0c2427d426984de09a415c465587664b742358fb48ca70ecc3e585e48c7f1954329463d86ba29c22f2c4251f6916161af90748647086c18183228aff14bc0c04559836a0de42ac457d822e3d6227dd0ed089214ac970917d0c3113266aa84c1813e3572240c6770cf20f2222fc3df084a0fc47ba8fb488b70dac7ee4435a5ca162a20dc34b1f221d5c6d9403f8d8e3bdc01f833b021247d220cc1cf20750f563ff878708750e8627f850321dd0bce0c281bc810b02143758fd4856f17743ba429385260adc25684af15810ade1498abb096a305a149c4ab096212cc562418390d61f5c4d140798a260bec601400985e640fc03c82d700120cb4179841b03060a4c05781d1088e02c415b80f7018609c415a4293a2da002419683d483070024196832b0992106c17980b080f30024198832d07fa0bcc20c8173065e000c289843506fa178420d83a108b6060c19584bb099219fc33c8105232616dc24081810456252446d89030042058c03c4183886a1784004832f065a0df40c18021033308ac2da4183886a116c2ea800906620cb41fe841b0742178420c818305e605cc197819908be130414988668983133419684c1013e3352260c32d065e065c1b188d5119a31bc638873e88bf027c760445b80120cb421a83d588360bcc1ea80ae8837178c260843087fb131420d43a1886a17840c18009065e0cb41be82f3083205cc28983a107fa16d410f822b030200840954419844a16142db43fd87420ff40b18943066a24f21fec8fd066a23da1d0c8d5066a2332149c32d065e0d8c1b28de88487000c93d41d58d222d3c3214199865a0cbc3fb418380120cbc196843506fa0bcc289896f127206644ab822f03aa0f542bf8de702e223240c18961193e23ec4c041d580120cbc196843506fa0bcc49c896f0332255c11782bd0bc626442f085d5065e0cb41be893912ae09e428e85190662144c0b888c9030625840ea85b70b06161433f898711e60cac0b184cd1bba31441218de31bc2314c20c872707410756464821f0456245c010817719450666004832f065a10d41be82f31272144c14990d70c8a06640b888c903aa089410f822b11e6060401081631baa37040ca8c9283ab0a4c1fe419985260bcc11485b703aa16141378198886b40fc179c2dd053217943228503211e16142f0816f04b10026004815d05e60d4616e915e85e700243bf80cd0a3e145481f86431a3e0cac05780b105e60d4427580b30c3d0d463bf903f0c86347c1a886448837160c1e143fd84e207521a8c0cd065602c417982e3099a05740af82470392000428a85b50b620c6c101821f045615bc2c186771f6a425c15a8803020e3d8c26f835b256a0eb41a888e7119e168445e43ad92a224fc2d0890e86a3008428a835b0a3e057c28d815d05020c7409588f1134a263c40b8987122a1a8c17b83ac863b1e440b1890d0b4223e2179c2e3019a000434884e309e21a5c18e82b50b6a160c0839097024d098e06280ba848f08a40de41d58b6e1a0415c40098afa00242da416d87e61a8c26c868a825701e4433836506c237c2056c20d040e2daa042c45b06a101e664b8deb032a3712004c12b0c7a178403c82f304c6074418d8203064a089410f822b22a2190c31f816d004a13fc22685d502961a840428009050207545438a7d015a2a4a0eac1d507fa1cbc1238a3487fb0a046088bb3171a1a8c17b86e91fd9091e1a886e50e5e2e3c5c884d50d4622bc1fe8b8a80131a845ed8a8b17ba293c5ef84d50d46002414380cb0dca22bc1fe8bd683ab0a040048a6b148628d4056c6a305ee0b1463a408580f2074413182f3015a0ff421a812b00f2074413182f30c7a0c948a885e1044a05b411580250c86140c27f844d0c7e175422f800d08020c6c350814b043e0c84101833f010a091c20d80870dae1b7c38f84fb058a058c0ea856f0b6113ee5418a81150a12ac35184d509f5106e200803915062a04542833509561a8c26a8f52848f0a04006870b006600e409380cb0dce1b9435c8247066a12ac0774247973e2dbc3a08b9b057a2b7407b8b86810b003420083250c86113410f82250406074439280850066021c36e870b05022a6453f8a8905ee3fb2042c281001a0c9431f85d50c8611342819151044a0c840e88127010a2e5438c8a94810b089400687250502100410f8203010a2a6454b8a7f15121354162816305ee325c20d8c9c810b089400687250502100410f80cb0dca021436c82468e4b1a8c618816317391b6626a84cf09ae1b6460e4247801a0a0406586e70d721b9420087950946091c5dd8c1d17361b6607c8af6848f003414080cb0dce1ae4370878b048e058c5b68aad17362b6a123c28101961b8c3928247013e327221ac12b00f2074413182f30c7a0c948a885e1044a05b411580250c8613fc226863f0baa117c006840106361a8410f8203086a0ff45468ba517ca2dd414382f70d461adc55081cd19251b5607380bc886b0894115816d004a052c1ce833f001a100411282030db210d45478b77050e1b5221ac401066a12ac66c8c81186633547a98039086a2de236cc00d0802080c01980870db21b943a38a8f050e032a3a3c3351965117e18d86a1044a08ac0a5845f001e))) (q (q (ReplayFast.packedGroup 6 0x5ac2b48b090b1618bc1da83291efe0b6415c86930cc20ac45b390f909724bac17f8a210f9a0b942fa856f0baa191c26684df0dbe09ec3938435089e1b1c0a784af0e4a0f3c5878bc91856018435483f519ed0f3e351868f0ffe20043c387010f3610ec1e783f5026a2c2a392cbf318462ef434787311b3510d622785050fd63d3c37c872b0f061a3c3968725029a04d421a843b1b360f3c5df47258d4a2a8c586872515f51cb63528bf515661c945fc472785b20a6415c82e50baa1c9c28287eb1e9e1be43478c2116022f1c03081348e4f2f1461485a1183d09ee16c829905720b94393827b0e5e1a3c5638bc3184e30941678d9b0e5a053c652472f8ffa1ffc3f6872d1b362abc3028bc08e4f2fdc5d785a117e11b7e36f87270d1e1ff440087ed0e02141459d8ad7164e35fc5ab472796c62da45ac8b651556113c352872587ea34aa36fcb5f164616845a943b5876a0cac247869121f10ca60ea831b0ba219dc2f5862f0ad2162c19483bb06561a4433090f909264972194c1d50432174433b85eb0c5e15a42c5816b225a15bc2ea83290cce198480084e325d6181c304860b0932148c06f80c101421b7c3ba8df48dbf220442f859f10e11a2e2278434865307540ed85d10cee17ac2b4858b0d16181c87c8329091a0f12345c1d503b605ac2e885690a4603341e24689819a0caa338c493065519be445885f0b4221c2282c4ad0cdd10d635284ad0ce10ca60ea8183863649720b5c1d50ba219dc2f58331065e0cb40b583290dd6060c21a44578a060f1221ac5690cce19842718499097210d20c1c1d502d6060c17f925c83070ca42e88677225a17ac0ea816b065e144c16c856f0baa191c12b82b31e6a0c6c18081e50066060c5b380ab0e4a187c0e841838d12053405d80a10306115c4ef8a0b13721a8c250c4dd0e7d115e3eb887708ae21ba194c5d10cee44b42f5829903aa0cbc16c85d5248618dc1948587044a152415c84a106020bfc3e690f91e52141426f844a8d13229c45b88a1113a115e22b83350dbd19c63c987ed0cdd141645589ad13d6274c4ca89ef029a137434544a1a25a075416c8329044a174433b85eb05321a240f2803305720b942a485870c6e490c19785690ade175432386670cc2138c2828ff9246a197425084bd030619c445589ad13d6274c4e0814d09b61a2e352873e8ce3060c228868b10ae0534338468b8fae260c45b82c101c63252344c25722590ca62e88677225a17ac14c81d5065a0cc42b4858b06524ac480a810d078a12e4800830121f10ca633b85690b1617442f59243065a0cc40ea912d05320ca45c483c50d0313f425c920a8653174433b85eb0ad2162c197912d0532075431b872502d62d9c29882d90ade175418d81e50066012c1e084cd06521a54270866105fa1a043eb89df140227ac414844f095e1a22340c88310c2167c439416b865a0cc489681d505b2174433b85eb053215a4340858b0e4e1cbc0b5926d0d161cdc9218b89078a13f4350416b85b218040b587368e5f0c2c632468b8ba219dc2f5912d0532075416c85690d02162c393926d065e1c942ea832f1a660cc485b868b065e0cb4375856f0c8e267439789bd11a2271c2568ff320b619ba397c3f3065a0cc42b786470e6e2e2439783c51246131c22884d31a56218239bc00306360c0418681e5009a03fa397c32d066215bc3238b89078a128427e866f0d42167c3f585f50c16259446f872b05de366a393c32d066215a433b85d10cc243e415884b917120f12345ca01139a167c49746818ad219dc2e882251ed60ae433386610d2a123432ecd050b6907562e886770bd615a47a481d506621a0436e84f1061a19743339001065618bc7f7467190ee222443d886b10e61a94256866f09a60fcc87b465d8d023d240ea83310dba0c3427885690cee163428285d10bd60cbc392832d000644b414c856f0baa191c168865d057216bc114821f04561bac91a80770c5e052419580df01ee1284345872710fe21dc42e888910d6101422b82cd0ce11c9e3ba89a3139a242c472882907ee003439b468b91fe27ac40e868b10f51b762b486770ba2198487c84b909ca03f424c46818ba219dc2f58f490ad216340ea832f0e4a144c89685690cee174406180bd08ea1a0433090f905a21f3425c85af0db91a0614c83070c16349c34086a08e4b119c38f90f90c123fe238fc4b909be0caa38cc00300f601d410e8a208dd711c41be4329a1f247f434a921483ab3d242b486770b1a17442f5912d03aa43e425c83290c6e15242a1832b0d021394374c4df01851a2e01a87d686533d240ea90f909720ca42b486770b1a0cac2e8912d09261984168868a8dbf12b42108f830cdd1b1e5618ad10b422ac2194c5d10cee17ac7a481d521f215a4330847509fe12e436f8499077230620eacf490ad219dc2e885eb225a075425c84e3065618dc233862f0652148c0af929083ab15a433b858d053217448fe82d106020ae42d781d5241618bc36346bb8d760caa0eac4ff03a91b7e24980fb065611d405546dd8656124c34546d985721f3417f80be8daf0fcc69546c78656181c35dc0cd0a450ca62b4832922ad1a2e2da831b05651a062b486770ba21a0424984e30cc20b4479a4681853213fc87c91fd060e1a443e690d704ea16bc0d3855481db03b423086ba8cff) (ReplayFast.packedGroup 6 0x38c40089730e02168409a891300b207f210ac4750efe178c68f80a507b61524449888d1162085495441118c8e17d41ea84d501d614541ad80010d7a226416082ed0d1e1ff47978ce3022212cc257889f1ece2292124c05b0cb627b445c898509ae0bac16080e3049213e488742498cb6261407182eb0c8e0b044f684d702621bec39a82ab0dfa1e1c2fa809f087103ae07589ed117226144e789a509ae0bac071834908a204c421d87870df903ae26c83d501d625b4124889a87ab22a44bb824981c61af2075c00108a203ac44c88a305da0d241ea868e81d7114435e84a901c61ffc4b98787195d016e28a8f570a3e187c2fa80cd0a36191c330865f05f602f423a80eb25d60d6c12480fb0aee1364279805b134227a445a89cb08a20d241ea84a889e7215443c84d90e4221a4254845107a903ee07d8ebe89b313cc26c405b84921454066851b0a3e197c7ab861f0cc20bec05e847501d64bac1ad85f50c8e042425a857700b6136627b84d509b21a544c9405b8a2a3d5c28d851f0cc2197c30f82fb0efe02f423a80eb019a4bac1ad81090aee12d4167814f04921a8c2fa86470ce21af417c84a90ffa20043f687010e8619cc09a85d50c8a037c159925d064201642b7815f02ba14548e585b324e215542d0805b0376005440d46719152228c2a1889a8aef0334975877f0a3e1f4c249848f0566497419082d10aee1914375833d0be115de066815f0002146c2a4858d03f647ec1e1807b067a425482f42498a2a033428d851f0cbe3d5c30f877f0cc20bec05e847501d64bac1ad85f513da22e450489cf09ae053435285770566497419082bb05a20b544868951111612d42a189a50dde239c14081630ce209244f0833d08623e9c37546718ade15cc50185490b6d150e228834907e6150a2bbc0cd0ce1150e90c874481d7145428f861f1eae1dfc28d866105f6197c2fa864701d615dc19082b301be03ec36b85430d7a2434445879d14111b5e44f89bb0d7b189c17c86bc8aef146c28a8f570efe147c330865f0c3e0bec0758591017a11d4066815f03f616cc97586ba8aeb15d42bb89fe8d171a2c48c46bb90721aae87d85a10b3e280a34ac9bf1146273c2288a9c8d1722f448788e9101e24ec496468182ba40f22a1c88f116a1e7442a4435872e1262075d25d05a603ec7d98b8901d5075635486a713f905b60ae815f025605b40cb818d1c3505b60af815d094e335a0b5c0010a360fbc8f683ea817f174433b912d0ad217ac14c81d505b205ac05f822505721a0418090f902da13842a14313a52e0caa0b6c1d5017e08942e886770bd60c4c05f912d03aa08942e886770bd60a640b582d905721a043e682ff0d1610d418085690b5a161c2b785d50a46193c01980470cde053c3eb89dd1342272c4db816d14111a2e0ea85d10cee17ac05f82250a9216d2340c5690cee174428285438b6a18dc2a186ba8b5b0c2c17e8660886b19dc89681d505b202fc2c3843500023ecc02880a10175129e43e8866886b075405f85d10cee17ac112816b0ad2148c189c5430b69099627282ff01fa052205fc5d1017e19dc921856904ca0c4c87c84e924150c4e13285d10cee17ac2b4858b017e18dc38f42658cee15a42c585d10bd602fc31b816b24861a04132832b062619dc2b485d10bd602fc0b59243225a0a6413285230a5210d406143138d56139487c42658cee15a42c585d10bd602fc31b816b24861a04363912d03aa1a54132853105b20a642b785d506260cac2668505030616b42538df48b5b05740258f268a0b199c2718660894f191c25387f30f86141440d8f711389141632384a70fe61f0c3f886e50b5a1a2c10a85048d1722044f2882313b2053c1fb868a8b5b2d9c0508f6b0406141442689e5050e1eda282c3f50b59129e253850514d2275419488748d2b18dc29886770ad2162c14c856f0ba217542a386010a463d0c019804b0782013434a866103061b643eb885f100e21c436b88808db3272c4ff8827125a1b5e02f8fd68d8f4bac3c490f884cb174433b85eb017e18dc92185690b16099434085450e3e43e22a2c4e906550c4e33b85690b16145406685551fce453c1954265817e14c40b585d10cee17ac2b4856f0baa191c13285450a46233c46b88e311a623741fa84d30d16141418987f30f8616b2132c5d10cee17ac05f8637248615a42c5816b225a0a642aa91b10a2a10d434082650656123c87c86ab0185099605f85550a2a1b1c87886d70cee15a42c592430d02174489685eb053246c421a863703aa15bc2ea86470656133427184930cc22d9c0c182650dbe0f1401986d916aa2c942cf8b608db31b643eb8aab0bfa2a9236ccb690bfa2cea36bc0bf0cee15a42c592430d02174489685eb0532075487c91fd06022e2487883c48d0315a42e886808d8f02fc33b85690b1605ac35586dc886b424c13dc2fb04e9060e17e8c64817f19dc89685d10bd60a6413d864303a2481427f8183246a1a8418380be879f406c66f43b589a61b5a0c1c5d1225a19dc2f5829903aa15a42c5827b240a190c33092a3076a074416c81830db10ed687c86770ad21744330912d03aa17ac14c84951ed643c40ed8456865303ec5b3427b8cee15a42c5912d03aa0b642e885eb053218bc1da832905721a4c33090f9056212e424c912d0ba219dc2f5829903aa)) (q (ReplayFast.packedGroup 6 0x16c28f851b253209844af80bd052205ac3308977026a08cc4a2413582be0a440b5897702ba3d8405085e910f227442578702820709ec14080eb0c4e016c28f815f0a36057432380c3058e02f4148816b04ea198433482e5062e0c6c0c881d3198a0d442ea867703ce040c1248135121e1e446718f5a826b04d449a88eb057e026c5764135a53204d411988ee826b08ec351814d058a081409a873c849305746e784371ba5040e94c814d02be05744868951058a338c0dd88e702c6313c08141d3817a064494c8627019a147c0af815d07aa0eb405082c1057a2bb406f920d19c6028c01981bb0bde1a1c2b783db04920ea410281d30e3a04d637c813484930f6c0e48345009a44dc1c084210492239a210c5f70b3a27f21edc9310bee24aa09ac1f302690eb61ea800101fe0eb4071888b0bee22121eac9850bee25fa1d6cd93086e365a18ec7330e790b064a885f712990a0613d8281063a0b021d4c90d0bee241a18ec4371c650bb62fb85fb12d50bae50385fd12cd0b0602d851f0a360b02140c05b0a3e146c14082c1818602f4148816b0cd20644717428180b6147c28d8281018602f4148816b0cd21254155ce33055302746c742818502034c05e428180b60b1c075828112420d1c6aa806107d626fa140c05b019a147c000851b058e030c05e807b052205ac175832a84f7016c71d805b025e09ea0c8c515032109ee075805b0c8e000404d809f1b761af407f8985017a08cc050895083230d642398190842b028c0804191819a1454975835a81d703ac45288b91152135402d851f0a36191c16380c3017a2244148846f05ee05ac3308cff116617dc2298abd0ffe1e1c164843881d7016c28f851b032203ac09786688323016c28f851b025e19820b5c15f04f504be0af80bd0d96030a075c8a9089e22e435184d50002191c32d889905da03ac45985f7157a1ff43ff88011e5e1df43ec85db112602f416e80cd02ba0a5c050825910aa175433b814f058212bc3cd8fc7084200cc1d483330796227a081c191192503ae45c805b058e02f44488475025e1684451405b8a3e14542fa861f1eae016c0758103115205ac4528215050204ba10ac44f1172135428f851b0c8e19a445682d705f60acc251840501be1214582878e82d703ac02d85151eae147c30f80010a3605ac33482d705f60acc08080a3017905ae236812e820703ac28a8f57019a02f423a92eb0bea145428f861f1eae1dfc02d80eb02060c0c05e847505520854000851b0c8e19a416b82b301be040435e816a85530c0c066851f0a36191c19584e10cd20b5c1598f8f239e037c35e8a03080620aa10ac5150a3e187c7ab877f02060c0c0a6805b0bea146c32382150cd20b5c15991cf01be1af44f689fb1406113c25186a919f1085628a8f57017a11d4075812f819a4baa081c0eb0a2a3d5c02d851f019a146c08182d7025d040e31380eb00b614547ab877f0a3e187c2fa80010c8e040c154865b05f60acc15c80df020202f410a86bd13f624c447382f5044e04c403986fb07d61e341c38487094605aa154c5151eae03ac066851f0a3604be1558668820714547ab805b01d605741a8877f0a3e187c2fa80cd0002146c32382150206016403982a91f4e18bc004832b025e0bae2708668855303ac00082150a2a3d5c02d810300e601640ae83510efe147c30f85f5019a191c34382a9025e47fc155c4e106560a0623a80bc825f189c0a682fb05660ae406f82230d7a04bc4a8893114062434380828105ea1aa47f642a9801208ac31882b906560bec27091fe842b189c07585151eae147c30f85f5019a000428d8647068e0d644a384e10cd20bec15980df020202f435e89ed12620bd409886fd0f0e10ec227816b81462782081c5151eae016c075810307d608540b54249868226ec4d289e1066a05b210ac627029a03ac0ae85151eae016c1a8851f0c3e17d4000851b0c8e0e4c33482fb0566037c08086bd12a224c4501828105ea1aa409887011fda2434088c589009a07a2081c0cd0a2a002431685490d0e0d642c1816a81d7057428a8f5700b60d443bf851f0c3e17d4000851b0c8e03ac33482d705f60acc06f811100f6040c1d6814d0c4e1af44e7893105ea01840988701042a239c14086bb0392243418e8c3d1fd9085617d82488223057c0008f8f00ea07f2081c8a31172168444840eb8a2a147c30f827100b6196c0ae85151eae0d443bf851f0c3e17d40af864701d604440a686270206085435182f9095220047a78701026a01640fe866f075a0b8c15c8203055216844b992a9119d0aa648992a911790856000815d130a273c4a8888b11ce0bac15e82e3050208540e491cf126201ec18e80611a7908564e7814d02be280c37686f9026a016403081fd1261040e088805b0a2a3d5c3bf851f0c3e191c081888b05c6085415c41038c4e145428f861f0bea0be425488010e0204d402c81030cde0b8c124ca6d0d7504460ae85151eae016c1a8877f0a3e187c2fa80010c8e226445488b910aa228c44982ed09aa0b8c34782b91e9e0444446821594da086c35d411184061a8c17692a902a6166c404822b116104260af815d055103ae28a8f57017a016c32d815d06a217d400086470212053c07582490d460f5426a811105562264176868f1e9e085405842ab8bea057c32382f90952) (q (ReplayFast.packedGroup 6 0x1134000851b02ba370c12c8f3d0b6a16cc15d867d05b6377c21285310ade1644235845720be001c2548847109e210c416883f024a2142254c0c701da1b8c50288850fda12d43394455925603b441a43b583e64a62152c14b02be19c407e805b061a030413a860b22e214541ad80cd06ce0cac28d815d0c8e0ed46e182591e7a0b6c16e8ddf084a163423583c30aa24724152823301310ed602d86710182057c07e830d04ea182c0ea85f522e214541ad80df019a0d9c195851f0c8e17541da84770bd63f8432c8f4709023ed425484850aa60e04003872908aa213c418853510990ed606684270655052e0af867101fa016c18680c104ea182c06683670656147c94680cd06ce0cac22e805b0ce203040af80fd061a09d430585f522e214541ad80df019a0d9c195844d0c8e11dc86980a9084a0f1407c834502320ae434383b5254e072453685af003a052c47088cf0d4e11421dac51b0a2a15442c78233044608841da84b3095d19c628a80cd06ce0cac02d85710ce23d5c23a868f88da02aa338c05b019a0d9c19580fd0cdf129c2edc0d30181129e0af928e86cf016c28f851b09ca13c4338865f05fe0b5c09d82b281fb0d9c07e805b019a03641fac13b06550d9e07e831f00b60334858867101b20caa07ec77f063e016c06683f5216219c419584a708ee109407e411b903e202c4b4883081fb033402d831f07ea42c4338831907aa147c28d80fd0932468a07ec3f500b60c7c060828d0efe03f41b384a71b5a0a3c28a855700460d6419290e10d2a16d41da881f02361eb404f8cde894f0fd402d831f216219c4060828d019a129a1fac5db07ea016c066813b094f0cac22ec46b015d114e251840325f50ade41b8845105a0adc42843f58efe016c09d83250cde04dc1ea85150aae0d642da83f482970d9c06f805b02ba052c40f845308ba0d14054445d8a2a0d6428f815f0a36057432385830cae0d042538993133e261c4cb898b09a61a9c89c44538a2a0d640ae8cdb193e49fa1fac3250632057c0fc83ef0d421aea1dac5150aae008c0ae88311182231c08a880b0016327a1b3c51f0cee17b2092c6a7076903f634780fd0cde049207ec31f00b6033407e85710d0e42c47bd8671065504963bf8325024a16dc28a855700b60334278832b08d60dc2092c68f063e0c6402d80cd0a3e146c092868701fa0d14858866707aa3fba092c66f0bb61dfc89b85d502ba0c7c19281e70a3e14542f7812506b61a9401186a309ae270c3bf82770d52114c1fa862b13ca266c4e2884d0fba003c1f9876106cd114e229845d13251aa628a835b13ce267c42780e9001e336a1fac3f5131624fc47c89ab02c61c6a1fac2770c561f743b083250632057c1fa859f03f624544908835001e0d9a351c8cf0d462372352c46b22291a8e192831902be167c0fd88bc824b016c06684ef1ef60caa08dd13702be049443e811a8ae72134419857310a11a5603692088d1f030414680a88ce3147c28d84e509e219a21c2c001009e23ac43188c11296253c40880350ae60e12337c28f0181189e14a80a88bfb31ec8408c7881fb0c7c18c851f0a36198432f80fd056517ee0ae92668bb70a3406043db82ba0c5c8f7403b87b600ec47a45778a3648fa2bac351015115c628f851b01f203dc334453782be13e60fe86ba89ef0b8c054407182be01c40fe44f3934a266c2ce891485db40840b242eb85da0bac4f342ed85da27b42fc895e89b30c1437844d789aa27f429b899e89ab14d429c899a81db0a2c07644b382be057440f84b307a2329c66d818f193112ce0af815d19ba240465443ad801e0eb2257c9c91086271446782890a6a03b2228c8e1101620c446588d908c21142254c15f02ba121429881bf000e1ca422a8847109e210c42484a9108111563e789e7139211544da44858e5212144da87bd108112162428847109e210c42484a988a64c32242c7bd13ce272422ac9f508aa4c3201dc3db0076216a241cd791aea0e9467842a58a3600041cb82a487b7120c01a83da8907201c01c886c88a3054c986411182ba044215ec81b02a60af2227c3eb138a258c4be894b045e4662210c361031a387a1a2c51f0a3603e41a243db807620621c2c15f02ba3424683818d190d00ee1c2803b10190a9622883db0a36162c0ae81e9054a216c4388c9100721082152c51b0b1605740f48385054a242422789ca854b146c2c5815d03d2057c152805903fa467406f879d11f2017c47444518a36162c0ae800100a207a440c89a710da1f041c2844f992210861e88d10854b05740f48385059e0a9448285711a2d0a96107857505490f6e0ae81e91046209c403880d0ae2120a1eac51f0a2a3b2a1d6c53919750ea60af821f03f50dc606880c1051a02ba1a2c0f70ccd0af64ad89c512e624fc35482e70ff5097e12f9216850304dc02d405d80ba224402f880880bb018402e880e84c7098c418427b8efe057c0ae854b048d09261a48f9680b7016c061423b86c2231a10ec15f000207ec0fe821d00e908ce0af815d2465074e066851506e22bca02dd05500b60c1c066815f04ea02f4348840883234a640af815d037e235c5ae8c93032a375209ac15f02ba04d40ca81971a7504d60af815d1a8206346a74103a53207cc6aa40eb8a3e057416d8fad04b1016e075810313da0be413d82810c4e) (ReplayFast.packedGroup 6 0xb6c02d84eb019a147c28d82850ae242bc09381490cc200cc02c832b089a020414082830b61020608d8831118e202c06384011f520202142c05b09d60334142832a854b14549409292850b0a1402d428782be33ac677826119e50a1627584410d410a0e00081c90b06014a12fc01f050e207c26b88871025044e275921c81cf039c05740fd81fa1982075c2ff0509039e02d84eb019a044a01bc0a9000200dc0278051019a039c2c480eb205d039e019805b09d60574323825f01be03a489a80ab08c60f048468dc30baa48d407384850bea4b6212fc05b0a3e146c8578667237602aa124c15f02ba14543bf8467259e191201bc03700b613ac06681131831054e02d80cd017e044e231832a806f00dc07480a8806f037c076801f00e2191c1248113006e189c1144037803e054c0ae88e11186231c418880b10b21a9c145800b0802097c45d803703d1097e0af82cb041e00d40438c7b04be31fa01bc56f0392161c47188cb09620b3c30280371599044e12480ed003e147c28d815d0a2a061c40f855702260a0c152853910d2205c01b8035130e0edc47842a582ba20944428037006a26d41db8906850703b400f8515030e155c40f8cba849303b400f80710a2a1544141856f04920a1e0af801f02ba14542a881bf1186231c418880b022a23747b887c71f7e35f2141c15f003e057428a8551037e07a414188c7106222ec405811510b2002c01a8c84850714542a88281803e092640f814f89ae32ea089c15f02ba17f207ec30d244903b602d84eb019a1922074c15d06a21dfc02d913501d2326a075c5e9015503a60ae85e706a20d1405540e790a2044c41640718172016a02fc8cf167a114202dc05b01fa0d9c066832b0cde017c28f815d0a2a01c41ac835b237e0dbc239847101ce18544c4806d0932054c07486a71bbe053c2ea8457108e2114402884908a62132074c5150a3e016c07e8367019a0cac337807106b211c430a8473237e053c427407180b603f41b380cd065619bc2fa805f089a147c28a8281061a4674152861b016603ac0a7846b084e01c432b80e90492267a074c15f02ba03b42988233037e03a426a811481d3000428d83a90b6216d411585831b0601da038c05f00b60a0418685150a3e191c07e8367019a0cac33782a50c3602cc14280eb029e109c235919d0bea11340af851b02ba199c24c838700e20a2c07680c90a623efc11981bf0fbe03a44d088c7228e135449b8dc30b6903a6298815d0a6614e446e88e30b6a451c6e188c080e301644f3899f12fe2814161828301921b8437387770d7203a4038806d12562094200800b19f503a64cf89c901d20fcc26983dc8507057c0ae851505060a1c4a688e1014e370c11481bd000e14c42a88a6109510a1615982d505a202a2124c15d049249f40544249819a0b8c05382b9024e2534101808b00661c2c412414f80b6145428f80fd06ce0334195866f054a186c05985f5089a05746ef85d50bd6195c96b89f513b6128c4f384cf080a053a075c05b00be145428f80fd06ce0334195866f054a186c05985f5089a057442380eb08d6377c42285d50bd6195c42484cf080a128c0a7c439083e1df43c240eb861a02cc42786a7108e4674066832b089a145423b883f084a109c0a78229003e08cc39481b704923f642a882b9050a210c33e883709a603ac4288543096a20b20a7c83f109e057c0ae85150046155c41885390f8a05b409582ad106e096434080a71e7a370c15d82dd03f616d40a742ad82ba327c11f83611d9d092641f8007003e08cc036853110860fcc124422982be057428a8f5b037e08a42a8414f909e20d441f882d1062213441d8573029e0ffc17487e4854b11d430580c08503016c07e8367019a0cac337851f02ba145430f8f5701660646236814b8c5e377a088c95b122216844b5405f80b604dc02d8191068a052c08891e300be0d9c1f64191819a0d9c19584b308d6064405541d3826e0fba0c8c0cd06ce10220a5c36700b604dc02f83ef029603341b3832b0a2a0d648df84730155052e06683670812016c2b8830d01fa052c15c820301ee03e402f80df019a0d9c195844d02be057432384b308e211ac14082a501820d1c57c81d30e4609d40df85f500e20fb41c3831d090e10ec15f82e9095e0ab40c889f50e72133c39d443b92ee25d421d8978895f0afc17484ae890f2484492891f0877133c251843b090e1e343c244af85161a9c0a88203089a477a18ec84f106a20ec41886a705d20afc14487290639054e0a984ae8967016c02f851506b204dc15244af82a22012152c36707dd017e02d813700bd052e1718344824b0004111821900ed017e06683670656034c02d8671061a45c41b380fd02be191c06082750bea182c0a582a5024a115c298805e890b2814089888488af03341b3832b0b62115621380be80bf191c07e836722e219c402d815f061a030413a85f50c16052c1528125019a0cac02f842708ed017e02d86710182057c07e830d04ea182c323836722e217d40a582a5024a115c4e489e703fa11542ea80df019a0cac28f851508d602fc2f589db0b6216cc7f08375045627d41fe8825080a121402f8c4488af17542fa80cd06ce0cac226851f0a2a189407687d5108e210c3c184d3087210ec1a4883f08d617ac4228fe1080a2122092c0cd0656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c2c686670cc248942a882f304be1c7c234920884bf00040ae8055076a23a448d83d91921092618f83210a2a033402d803b042600dc064864901e6002c02e825f08ce09243228555002b005405d425f863e0c840ae85150aa20bcc08a80ec8427016c28f851b09be4a0a076c3b502ba244c3c8822f1bc900ee000803700f6002c02d821304be03b435d830105660c8416a8055012a000402a807b007503b6000807b01da0154953803b819200ec677809b19d103b606682d505660c6434080ed0655097e10980370016016c27f84e9029e0b5c159831904be111c320425f8d760004088807b019a147c28a861704be049c0298fa5019e1bd212fc00100f6015495380c900760a1a109c05b019a084c274814f0d760b5c2c18686842700dc02d810f819a0376195806188d202ea02ec90f127e0184449400b806e016c066851f0002146c02e800b0446011c06e87b108ca0cac26f84e9029e19a408082e105663cd417e807b012e005c05d40f3912a256c030891081bb00dc10980f30046037408782328427017400580f30112016c06684690656139c274814f0cea072435d40dd80ba002c079804700b603340ae851501ba15542a8801508ce0cac2ba814e826b4664081891a81bb017400580f300b603340e4814f0656011c23180dc81e701740058135008e016c28f851b02ba03cc18c83db05fa0c2c2d686770cd23cf48dd80b0826b002c111809700ba002c023803700b60334000807b09ce0cac07dc4631829021628a8357191a02146ac83611aad02164cd859f1315002e01b805b0a2a03ec233846908ca007c00580850aae042c087c28f0175021600081f100e6057c0ae81bf25ca04541da8d5e8017016c07d846508d2007c2338463089a0174019815f02ba14540878221037e042c79f8551063207242d983a9125a15bc4078915123e20d4487800b0109043e28f815f0a2a155c087821901e607f42da83db06060c2c02c856f0c2e097a08ac4d70229043e08d880f122a24ac41a88bd0426100414486b681f7016c0668fc901f6072401b815f000201d40fe86bb00b603342a240fd80b603347e440fb819a053c195407182be000403a81fd02ba032409a80711912063c64540eb8a3e146c32f80fb0cc103a6076805a80bb03a40ae81e90b1203f402d805d01d642fc581810e81d70174074815d03d2162407e814f006e016c066851f0002146c14180eb0726197c33383010d4203cc039828080bb05740f480e90b12147c28d847b1e860174333428382be000401b807503fa03a40ae81e90b1203f42c3805b0a3e146c28a8555044a1dfc23386450c8602fc30485e700ba197a07ec05b08ca03f2140c3ef087a0caa112c021226e000403980c904ca22f446e859f119d03ae8c283c480bb016c0ae81e901d216240a780eb044a434418d86a10c26489401b82df1e4e000410c807316ce037c11082030b0e191c19484951fce4ab40109137000201cc28a8357057a113c02e859f117a099626b8070844b05740f480e90b12147c28d865f065219820a7c05b0a3e146c26f881481d703ac344410f82ba07a40748589019a147c28d82230c22141419540fd80b6033428f851b1fce205419540eb80b6118c05840e9806e016c066851f0a3603a40e482250c2214143338661065611a435780ba81d305740f4805b0a36354c07484e709d21aea074c51f0a4214540ae81e90a36162c170864f064a15dc02d80cd01cf0cac90e84691bbd032602e83b5123502b6000807302ba145401085550c8a43f426b8071076a243c48a880f001a327a038c135191d00de02d84eb019a0cac038805b08c611a401b80f9015501ae14982b7018e1b8c797876f021e21a443683af10e900de02d846508d2119c056806b00e2099401b84eb019a147c000851b0a2a05248ce83190636198424c8097072e08cc6818550815b00dc7ec80cd00b613ac035832b00e2125421f8f5081030cac234808080e301c402d84eb019a48d4220832a80e3016c27580cd00e20caa040c0950126089c7f8407180e215c402d80b508c602aa038c06b00b613ac28f851b0292467417f866880d7016c038803700da01ac07380e901fa11a42329133011603ac32c865700660c34232846908ce118c22680cd02be057405580af0242012402382a5057206fc13b824f0882423c2b7814f0502032405686e3133e276c04089b485031bdc94c40ad8d4e054406486e31f7e1dbc056800f0a720a044438958815b25544b688f1015a0b9c15f831485030ebc0078539110e25720a7c8e1118e233c41888cb11b212941fc84d10db503ae07e805b09d6039c2348463006e01b4066851f0002146c055834501d6012421a866681fb016c07380cd08d2118c09b8c1881db11a423180ae81d3145402d80e708ca13ac234846708c603340748ff101da154411982951fed03b601b80e9011a016c27580e708d203347f8846302ba16d42d981b9017e377a074c03700da01ac02d80e708ca11a423384630d7608ac2da82a5015d039e02d84eb0d1100de02d80b5006d02063b783ae806f016c275851f0a36057401b80e7014e02040748351215e03f2040c0ed02be007c0ae80e7054a06fc08d803705b601c428f851501020c6418d830d04b2185c05f85b7029e230c08a8886810303b40af801f02ba039c15281bf006e) (ReplayFast.packedGroup 6 0x357a075c46508d2119c0af800102ba01d400f82a5037e046c07580fd81923232075c15f02ba119423382a5037e039e8c981151975017e00a800b01ce3d2407580fd00be016401b80cd0656084c0a6848b019105360af814c81cf03ac07e805f00b2039c00a803700b603340af80010a36145438f832b185a13a40a7821321f20ff42d8810f1f4a0534064410fa12a0de42f1855681d703f402f805900b603340af832b09d213e202fc05b019a3f2401b805b0002017c34484e9042614dc03d808385fa087202fc0cd0656043c00a803700b60334000851b099a137c274814f0426017c61690f9219e16cc448807b123624c418d820304560be4159880f01be0fdc09986ff0d72020c019848101d5053617e8abe821f000401b81f101fa01ec1da805b019a146c19584df09d2053c109805f185a043c35d805b09d2005426f90f9001600042d990971f5600e2087c01521f207c400584810d7616cc18d822b0afa0aca075c15d1a7a356c6b0848919d900e6076803901d223d424183a7075635ca074c1cf1ac1039e073801500b61a2427384df09d243e492286ba81cf03340af821b03f60bf4109832a81c705340a8882e812302440c585d71299037632c88c4812317740c5405f829e0b5c109401580b6005404891b901c60c6414880dd01c60c940af831903f60054148828f063e016c1a9800b006e0334000851b0a2a1a1c02f80e70b1e16d42ab87b10c9201ec1098095223e0aca073c15f03f600dc02d80cd0002039c03d8097012a48247f880491fce4b2c10940e7819a1ec42738023241202641dc83e507cd017e071831f019a1a1c192815f063207ec00a805b2372024402f85830d76139c074832a80bf00dc071832502be0c640fd800100e600541478291003a0c7c02d91b906a6002c066851b0a2a191c2c785b50aae1ec423280c90656137c10982b301be017c64680ed031a4a62071c05b002a46e4066815f01c60c6c842827481c7005402d80cd0a3e146c0ae80e305720bec10980e70cc1038e00a809100b602dc27b8015062e016c05b809101bb03ac054409180b6147c0af851b02ba370c1468f610f9a096430982dd0cc1017600783ce8077057c03781fc80730ed4676403591d2203c01c8918802b00dc02d801509ce043a00ac03700b6033400a821d05fa084c06e4015801600dc000815d00f6005406f803b00ba0244474889112362444407814d05e2136c1fb820f02661bfc37c86b9010600d442f80bb01c6243c16282790e7a311c620823f1879024602e803b002a037c000803700f6002c323810301da03cc04882af017617ec49f8893126623ac408814d05e2136c10283f718ee1bfc37c86b90106073494c8c3f04ba1cf2048c00100f603b407980df01fe024407180ba812324d449f8893012223aa071c2db0bf5017601d801522e2037c000803700f6002c02d80cd0a2a191c02e810701fe084c23c864906ae04d40bb80e301d905de066864902ba2444489822f121e370c16d8259052a4a04050877f1fe222f42da826481c71454066864906ae2bf40af8d6301e61704071817725663c146a5417795fa05dc89240e3912a23b44ad89530123136c15f906680bb00dc00a803b01be0abc02e82770efe038c12f809081c7000401b807b0076057469e805d0efe00ec00a8001006e01ec00580f311d2224448d891101c624ac3c882c509b61a9c14d8ab5106903ce56a8102812300dc005890f127e224c49988eb129a053417884db040a1a9c63b86f90e7a0b344a786590b42254202ec03b002a037c000803700f6002c3408f6b044e08ac02e80911ac603b411f894b0b3e24fa076c15d1a79024647488911236244448788bd1252053417884db04f20b1437686f9026501760ae8d3f02061e44487403b802a45c4000803700f6016c0668515019203cc01d8103026a246c1ab864909d2053c10989b305ae1a1c2b7805d1ed608ac355405d800200dc03d810300b60334064864909d224c448d83250efe0254495803307ae17e4692403b806e03cc0648015000201ec0ae803b054608bc07f805d1b860b6c2fd8259022e0a548d28090807700541da803a81c7002c4748203041a08447b588bd12523e940dc85b48077246c489917100b6033428a83d907ae00ec0a7864906ae393201dc0370192000403d865b0cb21aec94392a6802b000401b807b00b603340ae85150076084c00a80e301923e941158649065616d4231846708d2376c2ab40e3800200dc03d8d55000200dc03d8c38802b00ec01b800b002a03b414080e3049209fc48d895b045e4a6449f8177052a233a140c001006e01ec6aa40e3807600540768001006e01ec005815d049209fc451895b045e34dc49f80e304b20b6c438427f83aa0a0445889fd120a258c494814d09b60bc413f82bf040a41aa140c59f11d222444958911057e08440a684db05e209fc1178315156a243c380883502660284071885e849325f4489859f12e503b602d877f19361aea00ac03b042600dc02d80cd0a2a03243248249002a1dfc2338c9b0c8a0c3c2aa82270571005601b805b001600ec06682130192192412480ed0a2a15440af815d002a06fa076c5150aa203cc08a80ed00ba097e2fd80ba84931454066805b0076084c01b80c90c920d5c000807b0016147c28d815d062e0c8418f824905ba)) (q (ReplayFast.packedGroup 6 0x238441888c111ce08fc2fb92d680df034c160406d8582034c036812f08a101b6160800b00da01bc2348441087101be03682c109fe002c037919509ea030a037c5150016147c3e8406d8582147c28a84af025e074c08a85150aa20b041f9800b096a01b403783e501a6008c97480bb08664abc12d90fd09e604ac67380ef19c912d616084ff025e145425a846906b20fba25ac12f0582074c06c84ff02be482418d827507de10fc06040d9864a036490441d38a2a04bc2a882c109fe0fcc0af815d037e035c6808233051e074c05d42c187e603341fa82c0847714542a8815f02ba04540108dfb1c563b1c7688ce5031a08ea228c5150aa2007c228811509690b0606682c1096212f2160c0cd058212f6259832a896b046c65d42c1819a3f2416044ad86360c8415a42c18016147c28a80c30fa205aa097c3f3019a147c28a87b105821e241958615027604bc25942c187e603343d88473017a04e489e800b0a3e057c28a82c1051a1f4413a445d80160ba616882b4858311cc22e418b8122062c2ec89da84ef251449a8941121e0b044a8894f01220ba4256827689670fcc00084e109de041a258c00b218112be2208614829703040a584a6847b1a9c11f823d1edd12ae0af9056843b000410e807a89533c840bd44a5888209d222dc15f08b5128e28a85510b060542250c919123e0cd448a448b923624841a4891489133f0c706421d860608720a7d0f909da053a243c6152386187a242c1c702dd120e2b58590890332ac66f818f193911ee22480c288ef15ac950445b9ab607cc70144579c0a07cc6ae40118d8a004216ec3270d0a0b740b9445384423ef2228c15d02be06fa227c00b0a4e3da221ec3b1065510ee26f84e7072910e68a284f5017510d61ce8212884341b485c441f99a6157c66642bb8b9a0aea20dc1cf1a251016737866d1cd50ffe04d8e3287fb065429f43f99c1e38ca1fbcced01d234f21f9ce2905550fb65fe8e2c87bb38d4658912b1bfd0f6e04f8e2c8783057c7f1419d833a067c15c4253833a067c8b4825305710ede0448ce0875f01fc38942659eda438c13243ad959215ec92143ab8516032a1d4c641198a25c21d0c46325750e4e2e8867b0bd90dbe1108d2c86cf10dc60443538b763b6a103c3a31e06081a1a2c197236d0ca62a08621210e186a18ec41d15cd03d62cf853e80cf033c84f8023044e019c0de8319052a03d405443158ac23bcc1d18fea861f0d8480b42f9917e22f400242f5852a2882099c4db0265012e0258fde85e700b403d403d8756073c01e91e885e300a493442e786ca461a167c6230b7643ca166c52f04190b2e2978fdc858b10bc05742c389ea03fc08384bd1a710afe1f1832a857b0a6c8eb42bb8b7e172475b426784ce0ae215bc1f315510ace0ca9100855f49cc6ab42ad847e0a02149c1f30f7d0a262a48008850b07d41349046850709cc0614281832e059a13fc31b205509f62968da684f3142c2ca427785861fe2132c5bb1fa103ce07980ec826b0fac09a425f8aca3c02124c35f083508be14e8ab88427159c4fc420f8f92225a0a7c569029d00ee01d81728123105c048420d86da4162103c56115d505fe1d0817e840b16fc77142038b9e3e9a0eac5cd1e4505fe25c92ea82ef11ac67a41538a5245ca0a7c5d1241503be2e1817e81d718b42e785eb05ba2b22073c61b09d2185a071d0a9077e078408691d30a9a3d1401d405f83d208848444019803248e202dd1610afd00ee0b78fb506821ab42a68592806f3eec1988005003e00ac86a40158a4e116a007c1cf20e1002e00580eb002a147c02d805f08ce118c2f784ff02a611942348f7b006e2ec4114811b001d00de01d801e801f0a9411480e6801703ac00a805b00be119c00584ff02a611948c28469089a0334000851b006e23a44958835122a0a2c007891907860f2c1c98033237a203c200820f2239003e02d805f08c600dc48f84ab08ca245419a8469106a119c495828b002a17547bd80ef000e003c11488bc806f005428f805b00be119c23184690bde13fc0a984650a2a00dc14a8229003e08cc113907681bb038c417883f108a2a6c42984a11081017613e828b12cd00de02d805f087e016c02f846708ca14542ab803708d2038c00a851f08c617ac00584ff02a611342ea85b103aa045402e888d1176238441882f5040a0a2c31587e1205a43f415f80dc80bb017c27f805b08ce119428a8557002a002c0a985b1022a11a40668ff1029e23c402e8832829f081c02d805f08ce119408a846909fe03347f885150aae46140ae814f02da04ac89f414f80b6017c23381d5006e11a407180150a3e118c2f58465089a175444d899b133e20fc17a859d051618ac4d287e10cb240b415f896c8257057c0ae816d084204aa075c05b00be119c27f846508d203340a7817701d63fc41da85150aae24ac41a8915075a22f2075c05b006e017c00a84ff02a6119c28f84630bde03ac232815f02ba145414a8227037a49142a8417780b6017c01b801509fe054c233851f08c617bc2f5867b01d6053c02c8ee71f1e01820a7c05b006e017c00a84ff02a6119c28f84630bde03ac232851508d2053c0a8d2470aa1053e11c80cd029e3fc414a8232829f057c000815d037e053c03d81f1232604540ae8dd52532360465d414f82be05740df8fa5022a) (ReplayFast.packedGroup 6 0xde4063813f011b0bcc04682fd03f5031e01a8549019a11c4195810b00de002c06380cb0569031e00480cd0002146c19082d505a602542c68f2c80df0fcc000806f020e03341fa806f006a119c23683f30002041c3bf815d029501be01a83f3019a031c07c84e500dd031e0668035017302f4043c4df0c51018609d83f2806b00241f9851f02ba00d403080f9010e17ac0578dbf1bbd021e1f9803500c203e48dd80bc810301ac1f98093217a0bca030c00b01020fcc0308001020e13c4265408187e601840008107010200d408b80cd02763de4195844d010e037409580b9064a0dc414691a5012a11ac06f408780d619d4066832b0012147c0ae80c1227a118c2f580af1bbe4a046e185b50d7501861f980350232002c07b82b505f602ea01ac3f30016033405480350656017422e839f0282031a02ec3f3000249ea01ac0ab0152057c0ae80fb084e00d47b085da806b145427f800b0a3e18547db83070d3d002601a800900ba002c34f405d89e2138c02e40098a3e002428a80d90c2e01841f981370cea193404381030132098494c40d980c200d400483f3019a03741478291051a036c089813b026e0cac226846b0046036406fc11b0229037628f815f0a2a09d405c861481b7002c066851f063e0a342f7868280c300d406d800907e6002c066851f02be000407f82e30d06037c19580dd243a17bc030828d0949018603080dd8a3e145406e40df806a0174004851f0a2a137c06ec6150956030a06dc00b01b501761f9800b0002040408382e3056900d61f980cd000200d4040805d065602f426f810701970bec37a409980d60442043c931125617e4488405d810200d402e8463017901762268081006a033400583170d060c6c00483f30a3e17bc864808700ba025400f82a502ba057c18c831b003e06ec03580bb060616d4112405d806a0fcc18b8319001203340058683219202042ea831b05ca01ac06f800100b201d4179809906060c2c00382330a62128c06e805d01961b847df86f90fbe18ac4e481331165021e23280bc810304e41f9403587e604e4066800b062e1a0c00480cd08120c6c1f9851f0002005c2f780a301fe040426f82fb0185005e1f98001014203fc08087cd0dd1002603583f3019a057c0ae877f06a202042f18087001211c4144832b0216005c01a8acf208a01b40ad84f880db0fcc09d800b02be0004036403580121dfc00b8f4b02ba0d4404085e3010e03340058685006a0a2428a810f019a11c4195810b00d6002c066851b02ba062c1e281311aa60c6c34d86ba80db0ad413a86e9020d005e0ae83510102178c04380cd00161a14004803508e20cac144877f00d6057c4d9862d07064ad42c480af002e03840fe822d05721a5c35d40359f020422004c0cd0016021c34280810bc605741a8877f07e6057c28d8f5d025e11d4195810b006a18b4004806d037a08842c78acf078901b60668475065601ac0858f5d0a2a0d5c28d815d03160f140988d530b1e0494793802100da0ed40424035825e033c01a418b959e0fca0adc3f30016000418082c28263033428d815d03ca45aa085c06b07e6000428d9264806b02042f180cd025e11d4195800b0f7607447ae80870d0a05741a8877f00d60fcc0af80010a3604ec5679045012600d46c2827b02160c6c2c782b5078a1244083403580d60fcc822813b0a2a0d5c066800b0d0a057c000851b0aaa07242c181fd072e032409884e9016e356403583f3208a0004035851b072e057c0fe8111050e00d4005815b02be0abc22d816d87a2448a098c15f03fa145403583571ab249fc432848b01da116c0b183d111f104be04085e302ba0d4405740e180d60fcc000813f00e9031e26f80bc810f02041f980cd02be000417182d701fe04142728312810305741a883f300160334000868305c60b5c07f810509ca40fc195406f8d1e0caa035c06b019a01bc273862880df01bc035877f07e603340ae80bd018204ec2538191065501be0358475019a3f240358475019a021c03780a106560fcc0008080810f01ac23a83f3019a0004051832b010304ec270810080df01ac23a83f3019a02c408c832b07e6002c09d84b301860bec15a406d9eba000448a82f9094205b2035c06f00da021c11582c1089a13fc09783f301be002c066851f0a2a038400380231a02031c18f828f052a06e405d80c10b6e04dc23180810ade3d442f7803307722adc34180f900d5031e16080e1025e008c036808704560fcc00580c7027204dc8be82b92352047409580fb01810246048818b128104ae28f85150172185426c40c782be01b4043822b025e0384011815d037a14c41608007089a0fcc0058001017a02ec2318441228a1bc40b582e5020e05fc05783f301be057c0ae8f610baa037406387bd0dc2281c45986f909ba04c2070c08700da0b041f98fa522824ba423190c8810f0b04097815f02ba04ac2348463003e021c0df8229250202ba043c2c102561104005806d09fe1a640978469003e10fc23192af089a057c0ae85150aae046c8b080af20f2021c240809f0f59021e08d85150aae007c0ae88c711c220c440588bd11ce2cf443383ab0802082417b86e701c21ae40438033039a20f445d412b858213fc09783f30a2a0d6403792e907dd045628a8557079e05746588c93022a063c94c411591ae))) (q (q (ReplayFast.packedGroup 6 0x4901415d80023ce20adc0011ed105360008fe8829700047bb414180023cea09ac0011fa504ce0008f6482630004291412fa10a3eba072c561083a0392095c3a30ac20eb420b83151f1219ac11c91e0824f1ee486241258d822ba208ec35d21e1046e21a8f54822b065478b411387a23baa088c001065a3ce2087c47d1e1d042e2b387a70ef211f421b89e3082a0cd4109410987464282081c2391b5d03f60c3904c81f710dc2e2906e81f3159480840f7847e4b7a079c18d01df098478b40ed84ae3cac21791ae81bf03040c38ae881bb18b42e7906501be06ac22181a701ba108c07540e1800248b206fc66320ca139c1b5852f0afe47ac2ab821f219e197421183bb067d0376296826905723d7c8ba40db8f5643d4386841702ce08e456440d98a5a2f52066c57f1e9a07c412d85a701de0f3488c40cb886e40e2064c25721e2006c16240c7833619b41ce90610bbd002e2e78257085e2b24874400580020cb40678005085e3ed479280af05b6002a05cc0010a4a0cb42e7862d1fa6449c2ab8319051e0a54073861723c218fc34f40ad8002149419690f1085e3f4c1ba8fb5248603ac2628581065618fc2238202808700047e78665065a010c00240a381464272033c36d00cd029621b83632096028e8ad90a481331c140074069836a14047cc868d249601a49534067a13e41340338227051e06f2033c0010c3a3ebc82e844500cd02461b0831c811b00046c64087834249b2042d02125bd020e0c3926c8103008c662855680e3092c8c5406f80021872036c181219e07ba035c27324a901861af8daa80bb0f5c537404580023e1201cc1f323cd00d61bb832a802f11bc235801e8017131c022812680130014000c035019e01b4035851500e201bc01a800907e6033428f80010016005c041832b0216018402e82f1020e028408c808109c617c430a8675090e032401c8f5d0a921aea01cc06f0012033428d815d078a3ecc2c883f7007223a2041c0d30069005e01a80cd08120234005807100da0f5401a80610186005c28480b0801701c4036806b0a2a0d6c037803500120fcc00580cd0a3e057c000851b02ba11bc052832b0146042c030805d0202030c04684e305f6472c6c28097026a185415a80c905a603b4041837f07063d9c2a4842f0d16164407983848107057c01a815d1b0a01b4035806f01061e44079862d21e216d4042408380d61454038835b00de49fc04f8d7680db01c401a83f3019a01b4237832b0276030c148816b01460172036c0710a3e01bc01a800900d60fcc00580cd02be00040ae806d08e60cac085813b058e030c148816b09560bc402e82c3062e0c6c04081e5010602846c280c90bd6024413b8d4301e61e42036c035019a021c18d8321064a01b420440879eba01bc01a800907e6033428f815f02ba361404b808708ea331419585f10276005a043c5150aae01ac038835b00de00d4005815f03fa16d4112823b09ea02cc1754083806a002428f8cc5014217c2038c03500120fcc00580cd0a3e057c000815d0a2a11a419584eb09be13a408381010962023434e8509014201c404180990be2021c6c280ad088e0ea42ab85b48133033401a84690656137c27583f300020852043c0cd006a11a419584df09d60fcc0008107011a12c4080850920b9020e066803508d20cac03784df09d60fcc0008107011a4a1c04a4071819a00d4234832b09be13ac00583f30002041c34e808d00de01ac03887ef019101c6066803508d20cac085806f09be13ac00583f30002041c34e84e9088a04d403884b10202028404685090012147c0af80a3013217c466280911aa209846bd4071819a00d4234907c80df00d403583f300160334000806f08d20cac27584df05e61a74083406f806a01ac1f980cd000201c40378475065604fc08382f309c60b1c035851f0a2a087430f406f80e200d403583f3019a147c000851500de186c30a82911ef204dc75c8c0709c603fc7c7832b023a035c040406f80d60fcc000808300de04f403d406f81060c0c0374083806a01bc14884a7095501c6038806b0a2a00d41f9800b019a147c09b8eb9058e1a7430a84e3081101c601a80cd08ea020c195406fa0160fca01ac3f3019a00d4037807101060cac23392e880e300d43bf806f011a0fcc066800100e2119c043832b09d6040428486f480e301c401a815f0efe0574037808d037a153c05c806f05fe02f205cc06f011a05740af80350efe01c40dd801f012a002c15a845d2275023600584ac80e301bc01a80cd00e20cac233846d017a0fcc07b80aa80e301bc01a806b07e6002c066806100e20bcc05c869c80e30184046802300de01ac038814d1f4a046c07e407180c20234037800b0a2a155403882b508ba0b540544071811a008c037806b06360bec04b807104c50236037803500d6002c066815f08e20cac04680c70a92020c065862d03fa036416a82b506021aea06cc0350efe01bc34080a8810701ac1f9813f01060bca065c0cd006a11c4195806f0efe05ac37a40c7819a11c4195877f00d6190c4d98382811b033401a8471065601bc3bf800900d6007406386430c8a26cc375808d0196002c28f8001056a117419082d505a617c404a833d00a9023601a80cd08e20cac030806f00d60fcc0af808c818f033401a8471065601bc03583f302be) (ReplayFast.packedGroup 6 0x81e73580bf1cd1076e0b58d0a839b38cc032c09f00c901be0b58d1480cb019403740378e9a00dc3d1406f80de0eac0ed81cd1c59076e03e8e3482bb00b40e4406580ca04ae0e4802d015901be032809d253a00b40378e2e82530f44119412587a20b0a07cc1b90f6501f603283f3005a072403e40e5831a02e611a8dfc811b027c727407d817203948a48bfd07e6019418e8bb9013e0634016808d1c9e0d8407c8d1300fa0e746da833704721d3409290d281f30d840c683a51b6a0cdc11890ea811b06ec293832f011a39ac2e0823f043a376473482071cd90236293832f0ba20234070855b1cd209ec20d812a81cb38b405c8e3307e632c41d580f901c901f60c68117224201440e3807d1dca41c207cc06501f2342c1d290df079a047660390bd1d7103e60c6812903e2045c09f802d026e3ae408083cd091a0c0c19540e580ca38bc0dd8d0b074a039471b856104c5039668583a50a4e0cbc0ae80e10b7238e420e80f881730fb41b5806507e600b4004806f000e047472780b91a2602240ed80e481730fcc032802d00de02e4727411d813e04721bac0cf25d1047603283f3005a0dd408e8d0a86eb01941f9802d00de38bc05c836a827f00b4249813f0201047608b80890afa01440e3839d019e04721b5c31d03a90b0e3d18f050eae103c1a74263a0a210342098efa83b70f3469741d5977238c205cc3a52172439c210876506ba10cc77480b882f331ac3ae914c82530d840c68d8102f208e46d78714823b0224845913281b7075475640ad813a4a72042c5c51c750206219835d017101960ed8263010a020418e806501b6396c056825b046e08c4733818f1db2059c38385970eae30242198faf197102b618e8e5b1cce409c3878715047e1d747c6811d1cd501961318085065a020418e809f00ca0d241e98e6d0322156c1b580ad1b6e1e8a032ce5b03e60f4c2e3826102fa401c78e80650d6a10cc1ae812906ea39a46718341077e0b0a1a4c31d1cb5049e0f983d9024e1e8a131c08106920f1406d8263046a063c733426384c6399a1e2c08501020eee04f80151c9d0e6e18e8bb8848b19dc8f04085810a076e6ae80db813e0202042c08117fa0c74152929d01b602040428bb9013e399c122839a810b036c04082a5253a0d2404f839b07a6021411c8acf082e3e441b080e4810b0214072c0e519710216042914c81cb045c01480cf1e4a434c20b80e51f220e741d1835d00aa39a482681db037218041dccf6b02720bc21cdc1411c9d0d2618e8bb90101081e2e9815c84030dcc84f91a92099036e04080db013e344a06dc081063a027c5dc80db1c860d2473340db9c86020406d83d3074a437c0408cb9019e039420b80af0402377c6e181b92349080605f8e69039e29bc09580fb8b8e39b2072c33b0ea63e443a686b506ba1d5c80280b881b7393c1d280e501b639aa072c527065e0c740ba80e103fa07a41e38e6903e6073c5b640db8b820cf205cd04d1cc23eba040cd551c660eac040818f0aca07cc388910b01b61c52040ce3507560c7404083472332355471980fb0a4a07cc2b281270eca1e8c2099002810335541d580811c66080471780b90b5238dc149839d074641fc71640db88261dac80140b99c6e02e471c85bf01ca0d6c7168fcd196102e671b83d70aca05d43a481ef01720d740c38e2d040e104c06d42019c5e0e6c2d481f30aca38ec1eb85a50b8a08021cdce371c7617141cd805d030e47ac716408187560c746aa8081068e0fac71980fb0ad206441e9817503e607f448e40fb8aca03ec71d40819c6615a404085d3011a38ba040c5691c5e38ec1978527089e17141ad8cb107360dcc0c38080876b0d9c2e28f9e875b0f4463442ed87ae408a122c18f07a60d7c12282ed1f190eae18e8e30875306f48d2439f8642370c6d6439b83e61594388436b9cda14941b5438d8cc212ec34343858b8a16fc75a43778ebe1ad488043758ac21eaa084c56102110dc61ec836b83e6049a1adc1f30aca414a1acc5d30a5604421abc52b04190d260c7834886a302a469080ae86930e3419fcf3322010cf61c685650d650ce692c917b23110c760df82a50582365a18ac43720190c4e198814a86170cc409943078b5207ba181c0d325d202ec219825b09510be604f8e2e80030de40678000801f003c65f42f780620722160c09f05810bce57c915885830a9416080311b1d0afe295818a831300ac2b68189072e0e6c2478aca831300ac1f182bf15960622175c5bf1d150b96198816a85c7061c16dc35d00450ade1ec82b6858732e40c682c2858f13a484842c3875e344a160c33100110a9604e83fe8513117c331428786ba4292140c02f0ca509ee7368cb90b8e03ca13bc42f017d09a61e8910484c7159476c423d86c62c1a11dc2bd038908ce21790f11f6a0d7488b422b82aa09cc876847b09de432a114c623055a065c6eb422583ea41ca10ec561206108560ca863d15bd082e1df8fb48413063c1b1828100260ff42a08461041608f2101c705055907961e8915d20e9074e19681351f5610bc0758581248502e67e6836b017107462df850d0ea21dec80b8f05069243fa0e6c18f06be0f441a5824505d900de20683388003000401b41c980023f8a0dfc0011f2506ee0009262834f00047dd419180023d020c5c00123a905ae0008ef482bf)) (q (ReplayFast.packedGroup 6 0x38ea0c2c2790a19004603f81970c460b2c1ae80110a81016e16a82e11c623554719809d253a053400a8d0b0aca0b346588dcb1c6a016c0cb87091c6e49842b483591c7238ec131818507fe0e746a942e19c660f1415440fb8b9a03ea16bc5cd1b6d0b5604682bd813e38a40df807c84ab095489d423b84de08ea136c35d0bfd08d63fa834a80db0e946dc4009801201b42978989046a01f2133c74b231108d6036832f0353052c05640eb8aca1574769406d84da38cc1368e4f046a14b492480090ba609b4982922f1cb60f441338e430352170473580eb1a2601b405f84171f220d741b0835f19721054733406d87a214b473483a321be36e465c806d1ccd03ae1e883a51df236e420b80eb1ccd06a61e8856502da3bb42868d130ece1d74013816b229a146465c8089256e06a41db8121073a013c1c582d305c240ca133c5650a5a00242e98ffb0222106c6898e69074e3cc478587630b823c443da8e6b23d219e42bc8187060e399a101cec10406335211ac26d1c6609b4727826d245e396c736856507a2171c1338e4302da1434689875d229a32e40b58513046a0f8c785426784ce38a2142c3d11e6109b604f8e2f04da159412f812484db027c9178e3084bf1044209825e84cf00b41e04235a56e07dc13341ab846a4b9486e4009835600241fc41f59b7a026c75741ab801202b208ec09d1b41046613680c280130464004831300fb38cc03e8e5a8013002401681c905aa04dc08c8313244207d43b6811d022e06ac17887bb056a0b441698acf00aa105c1ce90111c85046601692c9001204620e2c3491c6100260e2800883570af416a4119813e38bc04f843d086a14b401681c9026e0554602828303560a14219811901fe0b4416b91e105761e8c3ab834d19620d847164435813e38bc3dd843d005a072421a8e2c887b158c71e44358f461d5c65880cb1c75071609b827320b900260168009066204dc0e242bd8266147408b852d026e30140aa827305e206ac14290d905a218b4112c0b1096e2bd20fad14b087906a60d482bc838b0b5421a8ce2835714b40aa80d9180a07d40e240eba49208940d580eb0571117604f8e3c8227044c71d42d5826e00b47bc810105aa0ad403c800888b7022400e415f8662057a228c5cd0b9238f2227d1110f45106e20d8e68846308c476d85bd1dbd08962948224887f17348ed43dfa2ee3abc2de8eaa80db06b403642bd803a0af415c405b8bc2016a1e2d17123c60f7c1e2443d89c2125a1e2c3c5087e10f2226d159225d0f2e08081170795110e20e8dec887310dc33f443589be125c281844a884700c49374415835a413a0ffc0cf24aa06b40a9826d1d8a00720d2c0cf04e6055406c81a51c92417409b81fe82bf15ac0af437f86fe05421feccfd066d037e13980df01b10fde7cf914c87c70e741db402b8056194a1d4c3d9217502960ca80a4805f00bc00442a586c63bba132c195007108ee2958adf089209cc73b422982664a72072c3a5067101f603e8dd281bb09cc06c92b90476460203ec0dd1c0a0e1c032922100fa039465c40dd9c5201f465c82290b82171c1fe8e6b1cda39a41328e4301ba399c0cb8709029a344a132ce6900fa32e41d1826504de399a132c32f1f3604cc20d4229870e01f465c817504ca0a9491083f724c20d647358e6d002a0b2c733835d04510a960ba8265002a05d4132807d197238a41978e67032e05343d08d1305961afc0a5835d230e3572149c6cf00c509967148e4304ca3812034c33d1a25019e1d48e3100d2010c1f1806700d30ea41f182a51c660cbc00480691c5a1054099802d1a1638d46aa83a5042638f414984218aca103a149c32f0b8a38ec29592d1052638da20ac3a90555103e1d29050854b0ea41f182a5253a103c7198e2d074a084c6e580651c79103e197840d8266342a1f1c3a9054a0f8c1b682cb1b0e0db41658e0d06ae384c2e2820d06820e7490983ff1a8d0f8e152929d07c60a9494e840d075238b46ff8d5500360cbc09983a91a160e9471d85c507fd103671983a9813e396c03ec07d00860ea2033cfcd02ea019a1d4c3a902ea01f47e680668753027c03e82cd1c090dae12b836a873f0cbc29592d080fb027c1978bfd1c5204cc03e8009005a35746899109067901f61cf83a9013e01f40348e6687532ff41cf840d1c52027c1978009005a04cc6ae8d13067a0cbc2e38e6d0a564b441d4440d873e027c03e439f873e49e2204c3a50425100604f8d8a873f027c00d839f1c860a9494e82658aca0cbc09982651a25006e56f80d904e6006c8c043ff87ae3a521fed10924c239aa1fbc5611cd10ea673483a3052716ac149439f9cda171c71942dd873e0ea416e91a484c7098c06d43e587460bb21f1c32f02950f562b58516879f159490f43c78b82080a1e2c49f0a0e0f7c7ba43ab8ac2391a1c2c171258205ca1b5c0b106a705c4630817284cb0e943d08ef71e16443419b41858a5e06140c0825b030e09921a4c5671c790106020816e80d30cbc034800886071064685410b8b8a042a17ac3b308ed09fe18c827e84fb09bc13e42dd85364022005c0c9001509ee26282dc84c717341c240c9819249b211ac3b3090508c62fa8352843b086c17a406582c201920e6c29d18d901f66e98065839a019403e8e66839b07340328348839b07340c785650171) (ReplayFast.packedGroup 6 0x16f47b9406b879e0444935400d801a4c12008ce630752396a006c00d1aaa1304006c06b002202dc00680db02a6055c719850b068e4664209841104923bf40e0415380d600441a380db233202dc00681a503d23a6c2b2850d220a1d74753834b0a5206b40a9835d03e215542d4844e83d30d1c8cc80e5220a04940e0c1ff1d3906960088347233207a474241579d06097c74240db837e0aac035c0110476026c94e809f00d602dc0068bb9041e171c72181c1013e036c1e98e6706be3e4420b80bf2211036e04f815701b6144c0d2420f8022003411d8bb907a6027c1078565220a07fc733420f816e2ff20cbc5cd0b823b0a0c9c4171e49053e1e9912280d7065c7198197002201ac0a7850b0826104477e8e30829f38cc04e823680d7065c05b800d002208a40358e851d5236c474d406b8452053c0c9820f1d3e0f4c1da91051d6601ac758420f829e0d1c8cc9105024a083a0c9c14f03263a0a114ce33066208a404e8235084636a211bc33105a908d60229153201a101c6f68d0a84530cc404e84231b45083e74e80cf054e3a020f4c2291d05065e00880b7001a065c2e685c70476390c72d8e6900c207a20cbc011016e003411d809f01d6396c0cb8e4283d3399c0e0c06b1cd9065e1e991050f4629bc3ab8ed704da3e32066c3ab1c8102de05b80cd1aa9055e15d91ad04c503360668157016e00440df816d9c66097c7184157816e03340ab803d002203940af4157816e00440ab814f02bf3dcc7184157837e03320a7c565067103962b28e30819b0aac05bc4c1002202dc04f8387065a0d1c1f58e29019a15947b99109235a03ea066c3d3070e03ac0a68f73046e106c0f48b7f04e603ea05bc09f1cb60bdc714403d80620702006c00d016e35b401e800d0aca00441c383472332033201ec00d016e00f46b540dd9c66107471c40b7802200340a780b719620f4c06e856506c245343ab80371c6503761e98196819b097c16140b7816e053c00683f3002232c406e80cd06c203940ab820f0a5a057c15e816c841f1eec13740e581ca0aec13740cd81ba00447418e85066215ac10780cd16123a3c11a84391d19083e1ec8e8b0b7e0a942868e870eba14a41a790bb08663a34141827302aa04e486640dd8022156c71683611c62083c1ce80dd066d083e0188347072e0e6424883ee82af0d1c05f8279247503961b0834704f245343aa8ef707fa039205bc14f0022003405b856507a60c0c0ab82f31d51055e1e98157032f0bcc74240b7860e053c0068011032e02dc107823507b20a4a15ece9b0b923a92149c361229a1d5c719850b006d08d674785c91d09083e1ec830f016f0d1c6638ccd05260af45fd8e8107b214b43ae820f016e332a0cbc307029e00341f98cb1002238c41a3827924ae478c3fa82351c6a0e743aa819720321e6483a8e888673157474f4307829e00341f98011060e0ce415dc2bb07bd0ce61ec830f1986333c6648cc7199a107c15e841d1bda011463f4307868e09e41838e33061e0c4e2df8e38861f454c286875d229a38b2183ccc3199e33246638ccd083a16fc8f1855d22610c0e66482f384be08a2170ce3d0abe38da15eccc90b92334a149c7bb1992334c21c8cd084f30f348b8919e829f00340a78e3284670e1c0e28e3d1a1611f403f8293072108a62b282c2829f00440a7825f040715940c9c3d30585053e1f9800d05ee38c2006c00d09810336198849522e246b40a7400d802200341f9809f1972064c72d80cd244244241e982030466390a066c3d30baa15941198e4306c2055c0668f90832700c402281c91a26390c0c991090407488c1374193a4ae478c733839d0671060601f876282db0d84286875d0d86037e1a6843301bd02de316815f06960d740a8400d89820fcc0088229013e09e41de85c1047e00341e9856502da3c2c3d0850d073a3c443ae8169016e071c8908c82801b170411f83d319aa15943d087ab0a1a080c78886d30eba14a40b38f8d030e00340c9818084f3027c01e8e5a84df3e7c05b4229877a004401e85c1040f027c72d85651ee500f61f980310079055e1e983611ffd03967508e9b061e3a0a06ec74d0eae02da066c417040d02de1ec914c80b70f4c80740118022372c0ab8011802238bc008808c807b0cc4937402588e60e0a008c2bd1aaa0af4197805b002200947188e3308a2027494e801504f238b2012c2bd1c66011405b8011004a0af46858cb1051238b404e8d8f006209bc57c8e3b019a061c01e924f089a38da008c2bd05c201f415e80b705c20cbc11480670a5e342c71a8cb11c62004406e8e3a802303947168011042638e41ce8faa85c338cc197809d05ab108c6c740b7857a016c71e402595c206b492a8373016e00948d88045254d08ee04f81bf1c1d006e00d823a8453027411442a786ba2bfa143cacf08de434a101c5c1040506160c3828680b70b5471782d5065e016c6e58e2d1c6635540c28e3100ce32c417092611c6e15841d1809d253a04cc1538d0b08161b3420c42e19c6238b4719809d253a38cc71c85bf065e09e2153cef30e9e04cc364830284f31594207840c830b06141538e38830b38b471982e1030a02746c791711c6616fc28682f322a5061671985bf1c6a09e40c2801b1c750b86719841d0ea20cec04e839d23c6363a13cce2d1c66107465883450476)))) (q (q (q (ReplayFast.packedGroup 6 0x36a007c2d7062638ca005c31704a207fa002c47f253900060008005008600ea002c00102ea002c00783b30caa00ac96e8fab02ae0012007c00b260a003c04981e900dd024e7d5839d013e38c41098e3c801f002c0f4930501260f3c3d08f11001e019c0a381f5013e019c09581268127002c0f4930500df48847338ed91c65003e0f4815d0451002e982800100160ecc140802b007a0a247aa929b015a003a005c00b085e074c969806f079e396c0948e4e80df027c7178e31022638f2005c32d079e002c03e8e3300b602da005c1e9079e002c04f83cf024a38c2002c0050705016e04d80e88073027c0e2400f9a26357465c818d075d002e00580151c99002e0058fcd0235002e15d8eed0ece4c1419681a9001611f41099003073a41fc6ac400b99820d6c6b240018002058400592f88003000497c4005800a03ca000c00103d24c1402d8039001e01bc7fa8729012603dc002c2f7000903de0ba80f3834e0bdc06782dc81271eac35a87a10f323c4435f8b5d01261c4478b91e905de342c63e90b304ba0822037c04500b5003e72c8e4f1ca2157c881818f1e2247a40228d0e800307a4982805b00de01140008d9d1c66344c20d87a101323c4465c816906f208fc8788e6a8003000407990f103a60d74007855f05c233040b38e7e801f1e844f18f11001e346a079c1cd0f423c4407981cf013205a4658823f197903ce6858d1901ee31f2037c1e9260a00e472c806f0abe10bc0e9909501e501be15d930500b600e472c8e4f1caa157c881866d1e2201bc0b28c911f423d52037c30b1b49016e97c81ab1daa07a4286876b0f423c4401c9305065a01bc7378e4f1cce396c0c791e91a2605ac6ae813300b6365a037c1ab03d200e49828ed50f423c44196806f031e47a408e81db1c62344404d81ac83b71e84788818f23d20cb423e82311e363b840ed8d5484633b84717411d9a3a04cc08e41f59c7a39f41568cc0835b04cc6ca406f9ca2397473a847d1e263c6c0378d5e83574c140d5837921e2425420b81e91daa00e43d0879f035a39a471984051cd608fc2ef41ad83d2046c0aec09d253a05740fa41aba5f207a476a8039260a0cb40d58e4f1cb632e47b980991aba05ac68941ab9daa1e8c3ab81ab21e2074c1ae80f3213a0b22079ccb51c5e03cc72b41ab9daa1e8478881ad03ea027c1968e311c7a11f40b581aa83eb027c0afc15f1aa906b672a8cb501ee38ba0b3c18d0e2d059664890711969046e72c811b1c9902de7378e4f1cb639ac05b8d5c81d3052c94e4039a60a00540b381e9034e01140748b5d007103a61b686651f2a109201ccff50f421c4478881ad23d2059407480391cf106b60f98cec82cf00549828ed500ce07a40d68b5d0f42024c788879902ce10bc8788fab06ba0f242a084c50c4245542f9416783ea47a4325816683eb31f468583c71a3106b603e814d0159051e04f8e34812732ec73880991a2900ee049803b079e024c01d80ed03aa08a415d832d028e38cc7b98d5d034b052c707414784520aec19681a9013e3dcc6aa403b81da0ecc7da803b08ee07642da414389ca0692071c14320b9024e11481470ab2038c196823102ea0fac04981fd035a357472d8cb91a260f4c03f8457148d06b604f8d551c62466465881f30465051e00680ed0ad60ecc96e81531f6a00ec23b843b202a15340a3911b02e103b62178f2b21e249b47d5825701da0c9c0d641cd813e0b820a9c1530bc9010e1968015008607340fa823182960fca0fac17505060aec0fa8d5d1972099473341f5813e049e6588d5504ca38d2005c175065a15bc005930503ea049c01784c883eb0324118828283573c4c6854127865a06ac15d812683570cb40d48ae4824f35740a5816b03ea365c6898e5b074e30d2005c00b03560164982856f024e092411a855f1dfd08d606487bb0f463ba41378235054a42cc0c382a782de01140f642a59cda39ec3d282f71b3d09be1378e3284931eec2b78ed504920752052ce331c7632c471c80a51c5d0a4e1a9859883574c1402181278ade049c7fa800b0f761e8c77480c7035609ea141cf2b24da06cc1108f068357027c7368f371971031e1368e348017049c98281ab039a05d400582bb05060adc0638e548507031c739427b82ea07cc1ee42799cba0adc726403584f20d047da842b006909e61d8803507e109be04e82f71b1d09b604f8e6684c70d0c32242499ee608a617c8e4e83574c14093835702ea002c15d856f0356157c3d18ee9018e39cc1598cbc83570d1c0d58e75032a3fd488941cd88ba39ba093d305024e15bc11881cd0452092473742298ade08c4114825f813e38e2114c56f04620734063845c824f4c142b78231057608a400a8127013e092673580c78fce00e43d7818702e205bc11c81c7018d049e2af8525024e38ba114c55d0ade08c415d82290a4a049a11ac09f1cdd012e7aa897b009613ea118c42f21e249b47d582570a9e09ec2f94229845200547664229813e005474c420f8b7e110a102c569247d07fe006916483d3114488441cd840a08c20d9c257058900360d990988013002400641c18972126c0df8496818f16f406341ad88e207320d5ce5906ae33020d2c4df19c5055e97383b305ea41fc2da81ab06424a7a097cfe5025d054e1d884251a460caa088c3631b99036e2b28e5a816f) (ReplayFast.packedGroup 6 0x441c852402f9c86344c1cd8e67074a38a480c8c1b07a610cc9748d5c805700442b485d3007a00d40158011001a00bc125809f1cce00040378187032a05bc65c9015209a37e4138913c80df15940358e5b034e3572035c3771e2900be0158011013e159472d91d31a2605c40c38001005e069c65c83af1ab900f6795926d04ae19dc0ef85ed06de1a4c03b8660805f05cc0ef91d300e2033c80a80a9015e36b409c827109860e84218402b82ea0034008802f00ba000401e802a80bb174493682570cee02fc2f68427245208ba01ec7a30f52031c882835f013e39b473582610c460b3c2cd853a805700ac3d1402f8ba600442b4800d006a00bc11c825704961e843cf803d030e05bc0ec9015012a1a4c330866b00ba418c0ca8433013e32e41388fae80bb39cc3f18e66807b1e8c3d48711007a09b2017c03502e2061c388802f00ba399a008c08d00220034035809f228501ae9368187006a1e8c3d4802f1cd21614733402f8e2207c478b825b00ba07cc0178d5e80bb1e8c3d4803da20a0d7c07a402f8f461d5c04e8edd1b310046046806f002100ae7258e430c063912008c05d00020044046802b005e069c935402f80560034017804500022ff404f8e5b04d2399a017c1a700023bb43b3802f1c8234341428e46805f1e8477b8eed0ece00f401783a5217100be72d802f1cbd00f668882691a2900be8cb820f1ce500ae02e802b000200ba015c001007a00ac2e9800d00d6061c0b8816f0496431c0eb8693012a429c287827122fd01ae006926b00563c5c12d806b00fe075c6f9407f80e2174c03f817304a20ae4349917f0a1e429c04acf6b1c5101fe2e990c703ba1a4c8bf850f00fe0bfc82e407f871a19a2035c001014900ae006802b000201fc0358071014901fe93587a31dd2061c021926b098201fc13683d3220901ae006800124d6174c0ba8f1704b6029402181af00d60ae40f5869302e645fc28790a700ef0ac4714406b84a20a4c1c2402b800203343d18ee90056061c0b8816f00d602541258077218d02560ba82ae80ef1a4c3d18ee90ba605f412d917f0a1e429c1588d9080d7061c0008043014239141598cb2805705d41578710801b003403585d11e5649b412b81b5005602542b48677017e40542f68427085a16b42a3854b01c2081400190bf0d8e01da04ac02b00d649b40c382571e56036c05b809501de000405186b081b71744198856d02b6151c2f785ed084e062492f40b7800249b40da80a4805f00bc72640a3a4da06d412b80a2814b027c00ac0151cb5028e2928ac90c5a109c1bf4093801a0bf40ff821d030605ba035c08d005600040358bfd013e069c7368e6b177215941e88ad902f210cc04d8cb919c604dc6cb406f80022ff404f8e69034e30dc5dc406b8a4a062c01a809f1cb615941e887a307ee1d5c65c80cf069606d416d403580022ff2015c02b011a15b419881910982000401a809f1cda0f640f982611e3a0d8465c8063836a0a9a02ec001007b38a424a91e3006245c41f784ef09fa0f2a01ac3d9006900ae0468001177200ac26083d3006a15941e987a31e160e941b88513013e026c68981331b2d00d60ba8e431c960abc096402b8a4a15943d18371098100469358011005600ba008d26b0f4602343ab80111ab500be6ac8e5300ba38fa015ceed0ece027c7218d5d021239a200ace431cd2312465c400180020194982801500c6000200ac00100ca4c14049802b02ea00040358015007a069c22f8035005e454c0374093812600ac196814b0555024e015803d002a0394033806f8f463ba413d8d54802b005401ec02b007a38ba015c06f000200ac22f91711c5100d622f802f041a19941b680350a2210ac1aa848f058d00be2b692e7076610942478394805700bc049806f00ce00ac1c48261013e32e408a8e66812b394c2b08e4c80df00f4046402f812a0cb40178095000205d403582bf00de38a204ac001007a027c04a839f1c9d025604f803d1c9e019c0498e691cce085465c4093807a0eea03fcd5b1cba0acc65b406382ea01ac007403d80c638cc031803d065a052c1544063865a016c01ec00102ea0194982806b001e0fcc0a6803c8097075c1dc90c6807b05d40008065260a01ac01e8d5507e60bdc1f9817500020194982806b007a02941a3804b1c6a38cc71d8e390126033c0218187035e028c04a835d003d012e0008065260a05d4035803d07e602940258e3107a638cc6858cb11c7601fc1b387590da207cc03140a582ea0004032930500d60d1c052806f8062194c03740a581ca057a035c5d1016e03a201ec03d0981010e0f6816e807b0fcc021803d014a01ac0008065260a05d41368bb907a6036c038809f1cda39ac13086230eb610cc06780bd1f5e04e413a40db813e39b473581111971010e02182f707e5029626083f3014a00f410340a5800201ac1f9834700de036c050cced1ab635841d3878080df02941f7917080d70004032930507e605d4035806f040e1302037c00d092a478c0188153076645c427384ef020e0404158835301424b52021c04300dd01ae26080010a4a062c2e9852500d601ba074c42f019243a202bc0a70032015a06dd26b068e3dcc13c8e5e816f10bc878926d04ae42d2052c5d309fa123c34890908127029471a406f9ee62ee2021c09f01d500ee072802b813e)) (q (ReplayFast.packedGroup 6 0x84048832d065e01bc059826b019e06f436a84ff1bcd02ce28e85130186466c30f406f804202d2027c021009e01bc05980b5888e11040a480cf01220cb41978de7017609ac0de40b38a3a144c06786d5017a13fc278848680df013c0e3802101020244196851d065e000c198851300de0ae40de82df05a603fc1218105092e140c3228de7016602d430d406f865a020415d851d065e144c13580d501d2186c2208de7030e00c480f9304809f0084196851d065e144c02782b904d60354074861b01ce02ec220814901d6379a027c02101020244196851d065e0c7c16c81e3037a0c4401ad2971bf10086047802104423f6a010c08f064200d4040800300a6013c26380d701de06dc037802081af0cc427f80d70882125c02e86d481df023c196832f06fa427a037c32d065e000c198822d00a6013c263837d0b5e0f0a01ac081065a0cbc0018519066201bc190808f0432086c10f801d0042014c02780d706fa131c0f78035078501be04881f8801b003403740eb852a434a074c32d065e0a7414f86350c66379a072c94911b6058c48140e185220a3c22d40dd80620cc472d8a911cc9036e7008f87010902462898090819b00c428640c780623df205fc2cb030a0fa205bc0310f45015e8e9810d21520efc0f080570415024e0b8817303be067201dc51303ed00c601883f28073088c8244031863a00c401c80810012159470140318076024c018803a814b0a5c14d817081470a3495540a184be39aa015d04304a600aa04ac5cf0c5a2b248f080e7243a186a049c3311f8100e691182c1007102468728008810b00246e0408180ca002c98240778b8a173470940718912026c2004005a4d614343b580051a92352c1d68d34800b01c40028e0280c3388470e8e271c3238940308d4c80e349ac286876b2006380a02fc05f00a5009e1728089004e033c22d807100e701cc784814507cd01c610d8089004e07ec18b830903ce01d4814914b078501be21f8e9280db06341b0810325bd01a687c830123f900362e6800c80cf06c4126403d9a260e9472d401586be0052006ce930b963b32005c00d03d200f4719823b001500f6160800a802b0d8465d400b80ce396c0008e4300163cac01e81e11cd20e8c0068e6f04ae30d46cb90d30282033c00a8e4e80cf00340058f2b007a0784000809f1c5a38c471e810f1c6d00f60068067244207540058f2b038e095c0008d13007a390a033c1d500163cac0e382570002019c23e8567013e38b4685838f074a060201ac6830b19002e005803f001a01b49108e5b1c6600d40f0918d021a061c8e981e11dda14343d587670eba1ad404d8d97022e00a4890857d1f720e741138e4f057205ec850827f04b63b746ae4035806a01b47358e5b00d2002c0068e69080a0e8c7348e5b001a488400087a1033630d43cf81c71b2e05cc08b8fb90472393c2ef8193002901b6034803500164a9423e8567013e38e40e880ad1f7238ba034c00d1cde019e006845c80bb045c01492891e8d00fe12881dd02e500f61d2803e801700340058035038a38f471880dd1c66342c23e92bc801700d4005809f1a26396c727833d00de3572005c035001a00f404f8e6f2442344c72d83a51e1a45e461a84791cce365c0058f78807b003404f92211a2635740a78e5a806b000401a8e2c801704dc016800b01260ad4039831b05f6072a006c00d00ba00f4042405d801a03ec01ec03d008a00f4198856d010204d4006926d04ae3cac2dc813102ea017433b80bf0bda109c03b405d844215b4198813103d6497c22983930c0e198201ec03d001a0214036808100e200f402e926d030e095c79581751c5e019c1cf8091037638dc6aa83a3067e0bb201ec00d0b9a00f4038808104ae49b4795806d0b9a061c0ba8e4f01f6019c1cf80910376357419f8068812308840f5925f063e47840e140719c6200342e68e5a80db01b40408f2b03c2024404a805d1c6249b40c38e3700e238d204ac091010201b479581e1001a173401e8e5b24da061c73480711ccd0246040806d1e5607841a3800d0002028c046c0fb010901c61af81e480db00340b68071001a173401e85cd1cce396c0368d1280e300040068347010201c40468085810a38ca046c001068e020403880fb00190206007800c80e3095c12280a280c7065c1758e84801b018c0068e32807f00fc3d0406380c601c40068081013a363c0df80e4810302746c78fb9037e342c2078e3080c700340318e2e80ff0ae47b5806b827a0bc2031c06300e200340358565013a0f4456c8d8f07ee10cc1ba8cb080d7080c6aa406380fe01c4006806300d501de307860d1f5e08ba035cd551c6238d4717835f00ee49b40c3806a80ef03747c8809d079a45c46c7406380ee01c400685691c6238bc19881911c76018c65880911c72174493682570cee03842a385ec80ef01dc03fc00d034e38c203bc00d00ee355471b8e35056e38ba03bc00d1aaa38c471b8e2f066215b40c883151c7501c6006805d800238b2006c00d013e01747dc8e0e80bb003404f805d00df0cbc0d240699cd20f946ae405d873600d404f80691ab900f60008e42805f026c72d81bf1b2d00ae863816e80231e8c774850d0eba41ec0408f8c801b0234008800d005605d402e8001013e39b47218e671cd60d7c0888cb9019e00bc08681872166) (ReplayFast.packedGroup 6 0xe2001cacf000610b41438117005203c416982b5027e0caa001c1370005001e08b802900963c7c025800709ca1384178801902e6463438c816a8033001c27282f109be124c02581170052077415a90352015001e23c80450096002c003912103c2014424684b721922b3c7da829704ae052c0378137218e0a8c38c8079079a380c70480190ed21fa493c8070803300647038e0080a3001c890804b00a2022c022849706560a1c1258f6b00d6431a003c04b00a2022c0228007097242fc24b803f231a01fa028c045022e00a47ac805103c212e403983c2809700a408b805f00a2012c7ac81dd00ba12e40f0814d008a0f0a02fc04500ea012c02f84b9029a0f0c0868005247101d60308005012d012e0028075009615f491c816e80eb034412590d280e7109419580d3219101c670886511c2901be0028117005203c48204069959e10a48694061822e00a402882232241017e01f805c80ab048479290690161000e0b58117044a000a018c03104cd00460188010806f00c401b405380623ff2027c03121e9013601880b8809300c404c404780623b2201ac0311db100ce0188f6c804f00c4831402380624042010c0310f55007e01887a0803b00c4776401980620e2a00bc0310b4500160028132801b00c478c400782d600160028091001649da002c0cf0009000e0019284800b0034048832f06620014003808f0112351400b8023030e00849828019065e0cc41f58e05131a00741ce8335137a007c86980ac803f000c01980a700aa3cf484685d50bd215bc00f401d9352012496680a8803307f4197833107d635141968e17055e0f5c48e4017865e0cc4003808907d600340488d45260a005c196803306ba007400c8049015202ac25f83c3086215bc2ea85e9003e008693c919e803f21cc3eb89cc803b071c02380a9015608e420b806e803300348908034800f005c196832f003e0df40028017003e00742a68019001a024419680030a320cc401980070a9e009c028805300be045c2618b890b1610c433b81590041009e00e801f0a9e06dc00280170a9a00641ae800d01220cb41988033073a05dc25f84310786095415c802721a615f411c81c701b5009e04880070286008619880691b1227cc4fb884b1042085c201828b25c5006600e801f001a0244196851d065e0cc40198007219202ac6ef837d0a9e17ac010804d238a05646c489f313ee212c4eb89031042084420180188043000c198803300be08140ac8d89136227cc4fb884b13ae20841fd821700330a2c22c86b6802f0014048832f066213fc1f38019002e007c00e90c908ca0dec0de91cd0da90066044802706f60064010402786620244044800d1a8a4c140478005004e13fc19685130046061c0de81510aa216a40278417084e118c36a90d304723cf4890839d1f46385c15787be809f07f427f8503065a0cc486480ab1bbe126402484551b12249c4d889d713320cd41574027812211c42368023003e377c0478637037900160028027052a0a3489e8022804f001427f8091135e013c18c90d3015e05242318ce2800b02444d7804f004e0012027c32f06623c24070913322961ec40604027865a0a640278350800b0034048832d0a3a0cbc28c83310a26009c011801f01f20a54147819921a602a40578e23098601242c7832b00c2039c03b8004804f0c641ae802703720a5414791c721a642aa013c00d01224c14192832d065e000c1988513003a379c2a985b300e2009c05480af1c46130c02484311e9205646c480e4804f144c28e824f051a01cc05581230656039c013407386320cb421884fd215901c686990c90472093c20b84311fca071c037c2411c01013e196832f053a0a7c31c863b1bcd00d60488070804f035418c832f018202ec3b886f308c643240a4400d801a0224048832d065e000c1988035004e01cc0278323019e116a027c0e3012226bc0018b89025d00d6006808901220cbc00180cf08b644cc01a84650ee2112c6988074801b4c14040800d019e013c04d929d2192105c26480310f76033c04a809f065a0cbc03780111d7501be01880cf00dd0256018809f065a0cc475e806fa1ea0b8c05c404f8062033c04087bb065e0cc4027806f012a3a4474d8ea513c627c4881835d21a63c448128022812b00c419780111c5d01be018832f06623a5c0088ea2809f0cb419783311ad635a46b68d671ae2042c6b740359f5e319c6714021819e0cb41978df9004613fc232846b21921b52006c091065a14741978513001a0c5c18c831b04e2008412c8faf20ba110418686170c5a06f46fc4021801a09c40108091001a0c6418d804f037a0cb428e832f00de00d42f7406f8122003418c831b037a09c4196851d065e144c7db8df8809f00341388513012a00341388021865a147428980cf015e02a47db8b3e801b0084027806f009e0084040800d05720b64059400d81021474001851304d6035407480a3052a0304073814908663fc408f800d00aa0ba425c8104801b0a54011835d038e08e4040930502d200c419787071e221d5c3d0834d001902ce067832d0a3a000c289831f04aa04846ef8055097e10c427f8631088237da037c0cf22760ae413580e90541013e040804f00de0244196832f0006146419880cf21a6432489086ad097e0f0c097858d04d6091c841802280df))) (q (q (ReplayFast.packedGroup 5 0x2c93a8001000a08a42988025001e00b410184c8805b027c04e82371c6100060088000800b0044000800b24ea027c002402184e608ac8768449018600b40df9166800b0fa40cf818705960d74298800504c638e40198e3b04e6055413e90ed089218642e98c00800b14bc0028028801300240a3401d8b9a38d2004c00900224c140059274800300040424009a1360022008c03f02c2002400e8161001249dc0328e3303d2004401a8e6680230584004927700ca07a40088d5d008a344c010822900fa149c1f083d50a0239a40248cb880430584004927700ca07a4010870d019a390c025806d1971012e0088d5d034e058400492771c6601940f48e43008a00f4063835d01fa0132008c161001249dc032804500b238cc0f4809b009a365c0c7818d1cce32e410081bf0452004472d4045807e000c1fc403f82c2002493b80650582000401f809f1c5a38f468584091c6100fe00180ac80733fec02b4025836643c40648024805310bc014836a800b00fc1f4819d06d200142228118803b00047024017803a404c00f879907b23a0480685ab002e0d742fb83410a7a0e740c38485153d008e2968022800b0c64002402984ee03b2011c0671f61001e003809280331d5c3d48328801b1b0405b4007a4921322002c317060a45ba001c029022e000c2be9121001a008c00c800505e204040bf84ad012e001c17e807a800f008c0019121000a15f401481170032040400682f1095a025c0bf8007001244a2011c039001a000c890857d022e00a401184b902fe0cac27282f105d20c6c13f800500f6025a01cc00d0006448427f82870382008e0068f4705a2017200cc00322422b3c14384bf07e900360408007001249da001c003062e00347a382b100b9003600381c70032124c9828023047207a40064023800e006401c839d00060c5c18d81e7077e124c567841703d2008c1f640398006006427282f105fa1384022401988f2000c08b8029003212dc25c848d159e09fc01c8045800a045c0148eb9208100e65678239000e01140e383cd026600e406e8dd0807307a480e4019808a001c00183170636079c02582b10ad20bc4186814d003217448d9401986320c5c003825900d1000e00181170052001401c813b003241a402a828721460caa00cc005000e000c98281c7022e00a402882390032034412790c9029a105c820839d1f12018c0064019800e014401c811704b20ae496380610276001c004832b0972006402e4051807204ec00280070012000c08b8029159e428c02292770102012e24b805c8073001c00482f105a60ad400cc08124ed000e014800305b204dc05182b918ca) (ReplayFast.packedGroup 4 0x10846854009865e00147c583f2800f001400580030b9a37fc000833300360232002c0112609000e0038cb9000200140078e330022374c0058e050136365c066909b037e000c3a88e67007a4622003c0111ba6002c70281a1012249bc02080111ba6002c702809100b638ca002c0111ba6002c70280870022374c0058e05000a068c73340059c6608ec0048cb900020d9472d80051a2646443a687a9008e0f3401e85310022374c0058e05066649b412b8031030e023429f801b000e16a41148381181e39a2004ccb900020d9472d80051a2646443a686c10022374c04182e6800b32e400083650022374c0058e05005600146ae83d700a60e8c91e8e68800300040088dd31c86005c0048029001d002600080111ba6002c70280092136399a004c001001232e40088dd3001638140128e6d003e02dc35f8757004208a41b180de804300040088dd30016381472180210391009600080170022374c7218025005239aa012c01f0f3200047198009197200446e9800b1c0a390c05f8229047a00ba00bc0011c6600040088dd31c860cb47c58e288013002400080111ba6002c7028e4321ca14b4736849d1cce0b3411480391ff639a46ae808d002d002600080111ba6002c70290e5034238cc71492130085001601d816a80030f6c004812b0002)) (q (ReplayFast.packedGroup 3 0x13a006c005001e020c002909b000e08a40088003000200342dc808d003a14b41398019006d00360088001009e105c00a8011000a003c12b80af018a00340094015802200140078009000e08a400180011962173484d8cbb019a02dc027875d0f52105c93682571e56061c058854105be18840ce90c303ee3c546464011800a002400382290002426c00a400f800a002c00480070452000c000800f0142004400a836121363282008c41d009d00260089305000600242e68017001e008c0464017801637fa004c00b24ee068424e80070452000c00080d90c9a10dc04f80271c69001e18e8009000e000c000809f1c62) (q (ReplayFast.packedGroup 1 0x3c0068ca106c249b412b81870022105c05780c5014a004c1c286bf15921d540658e0a80230014005800d0006005c2e6800704520024650800106c2) (ReplayFast.packedGroup 0 0x8003000e08a400480050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30032 : (runProg 6 (evenMask 217) (s30032,get4 s30032 0) p30032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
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
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h104 h105 h114 h119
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30032 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4716,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),Z5733,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3021 u51 51),(R (R Z7568 u21 21) u85 85),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z375,Z4174,Z375,Z375⟩,⟨(R u32 Z1424 32),Z4959,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,Z6721,Z2314,Z2314⟩,⟨Z3202,(R Z7688 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R Z666 u73 73),Z4350,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1602 96),Z5302,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2476 112),Z6949,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3465⟩,⟨⟨(R Z985 u67 67),Z4546,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R Z1867 u104 104),Z5447,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2768,(R Z7404 u105 105),Z2768,Z2768⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4032,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4779,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2162 u10 10),Z5827,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,(R Z7605 u105 105),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z497 74),Z4220,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1463,Z5068,Z1463,Z1463⟩,⟨Z2348,(R (R Z6806 u21 21) u85 85),Z2348,Z2348⟩,⟨(R Z3262 u119 119),(R Z7709 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u74 Z714 74),Z4398,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1649 96),Z5331,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2520 113),(R Z6984 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3531⟩,⟨⟨Z1018,Z4582,Z1018,Z1018⟩,⟨Z1929,Z5498,Z1929,Z1929⟩,⟨(R u55 Z2807 55),(R (R Z7433 u21 21) u85 85),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3765⟩⟩,⟨⟨⟨Z276,Z4086,Z276,Z276⟩,⟨Z1322,Z4814,Z1322,Z1322⟩,⟨(R u75 Z2225 75),(R Z6127 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3101,(R (R Z7644 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4262,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5163,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,(R Z7748 u105 105),Z3352,Z3352⟩⟩,⟨⟨Z766,Z4442,Z766,Z766⟩,⟨(R (R Z1761 u66 66) u114 114),Z5373,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7089,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3616⟩,⟨⟨Z1039,Z4628,Z1039,Z1039⟩,⟨Z1970,Z5570,Z1970,Z1970⟩,⟨(R u49 Z2902 49),(R (R Z7489 u21 21) u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3827⟩⟩,⟨⟨⟨Z320,Z4136,Z320,Z320⟩,⟨Z1375,Z4854,Z1375,Z1375⟩,⟨(R u48 Z2261 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3153,(R (R Z7664 u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R u9 Z619 9),Z4302,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1560 96),Z5230,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z6868 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7847,Z3432,Z3432⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨Z1822,Z5404,Z1822,Z1822⟩,⟨(R u49 Z2687 49),(R (R Z7113 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3656⟩,⟨⟨Z1140,Z4670,Z1140,Z1140⟩,⟨Z2016,Z5618,Z2016,Z2016⟩,⟨Z2973,(R Z7514 u89 89),Z2973,Z2973⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z158,Z3982,Z158,Z158⟩,⟨(R u32 Z1209 32),Z4730,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2089,Z5746,Z2089,Z2089⟩,⟨Z3031,(R (R Z7575 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z380,Z4184,Z380,Z380⟩,⟨(R u32 Z1431 32),Z4970,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,Z6734,Z2329,Z2329⟩,⟨(R u55 Z3222 55),(R Z7692 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5306,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6966,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,Z3491⟩,⟨⟨Z990,Z4556,Z990,Z990⟩,⟨Z1873,Z5459,Z1873,Z1873⟩,⟨Z2780,Z7415,Z2780,Z2780⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4044,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),Z4791,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2179,Z5862,Z2179,Z2179⟩,⟨Z3077,(R Z7617 u105 105),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4230,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1485,Z5083,Z1485,Z1485⟩,⟨(R u48 Z2352 48),Z6810,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7713 u89 89) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5339,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2605 113),(R Z7009 u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3569⟩,⟨⟨Z1023,Z4592,Z1023,Z1023⟩,⟨Z1937,Z5520,Z1937,Z1937⟩,⟨Z2840,(R Z7439 u89 89),Z2840,Z2840⟩,Z3773⟩⟩,⟨⟨⟨Z288,Z4102,Z288,Z288⟩,⟨(R Z1333 u10 10),Z4819,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u75 Z2235 75),(R (R Z6302 u21 21) u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3108,(R (R Z7649 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4276,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1532 32),Z5183,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R (R Z6832 u89 89) u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,Z7762,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4452,Z774,Z774⟩,⟨Z1770,Z5382,Z1770,Z1770⟩,⟨Z2671,Z7098,Z2671,Z2671⟩,Z3620⟩,⟨⟨Z1107,Z4638,Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z5586,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2910 49),Z7495,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3842⟩⟩,⟨⟨⟨Z330,Z4150,Z330,Z330⟩,⟨Z1395,Z4863,Z1395,Z1395⟩,⟨(R u112 Z2275 112),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3157,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3157,Z3157⟩⟩,⟨⟨(R u9 Z625 9),Z4314,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1574 32),Z5263,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),Z6886,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3437⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4506,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z5417,Z1846,Z1846⟩,⟨(R u113 Z2712 113),(R Z7119 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3666⟩,⟨⟨(R Z1144 u85 85),Z4686,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2025 u104 104),Z5658,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,Z7522,Z2991,Z2991⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3998,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z4737,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2099 9),Z5773,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3035,(R Z7583 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z400,Z4198,Z400,Z400⟩,⟨(R u96 Z1445 96),Z5007,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,⟨Z3249,(R Z7697 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z694 u10 10),Z4374,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),Z5314,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R (R Z6974 u21 21) u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨Z995,Z4564,Z995,Z995⟩,⟨(R (R Z1897 u5 5) u33 33),Z5472,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2785 u114 114),(R (R Z7424 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4058,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u9 Z1257 9),Z4799,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R Z2183 u105 105),Z5975,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3086,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4238,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,Z5113,Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7718 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z747 u11 11),Z4418,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5346,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z7030,Z2628,Z2628⟩,Z3579⟩,⟨⟨Z1029,Z4604,Z1029,Z1029⟩,⟨Z1955,Z5537,Z1955,Z1955⟩,⟨(R (R Z2887 u104 104) u119 119),Z7448,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩,Z3799⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4114,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1350 74),Z4829,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2247 48),(R Z6357 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3130,(R (R Z7654 u21 21) u85 85),Z3130,Z3130⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4284,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R Z6837 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7785,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4466,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5389,Z1796,Z1796⟩,⟨(R Z2675 u114 114),Z7104,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3639⟩,⟨⟨(R Z1117 u21 21),Z4650,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u55 Z1989 55),Z5592,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2924 113),(R (R Z7504 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3855⟩⟩,⟨⟨⟨Z346,Z4158,Z346,Z346⟩,⟨(R u75 Z1405 75),Z4932,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2285 112),Z6535,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,(R (R Z7673 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z634,Z4330,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5277,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2437 112),Z6896,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3454⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4518,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1853,Z5430,Z1853,Z1853⟩,⟨Z2748,(R Z7127 u89 89),Z2748,Z2748⟩,Z3674⟩,⟨⟨Z1148,Z4694,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z5680,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),Z7533,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z186,Z4014,Z186,Z186⟩,⟨(R u96 Z1229 96),Z4744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2138,Z5802,Z2138,Z2138⟩,⟨Z3048,(R Z7590 u105 105),Z3048,Z3048⟩⟩,⟨⟨(R Z405 u104 104),Z4212,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u96 Z1452 96),Z5028,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2343 u105 105),Z6797,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R Z3258 u119 119),(R Z7704 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u74 Z703 74),Z4386,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1644 96),Z5321,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2516 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3510⟩,⟨⟨Z1010,Z4572,Z1010,Z1010⟩,⟨Z1922,Z5476,Z1922,Z1922⟩,⟨(R u55 Z2791 55),(R (R Z7428 u21 21) u85 85),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3761⟩⟩,⟨⟨⟨Z263,Z4074,Z263,Z263⟩,⟨Z1307,Z4806,Z1307,Z1307⟩,⟨(R Z2212 u11 11),(R (R Z6054 u21 21) u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3093,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u75 Z557 75),Z4250,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5147,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7732 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u75 Z762 75),Z4432,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5356,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2648,(R Z7075 u105 105),Z2648,Z2648⟩,Z3595⟩,⟨⟨Z1035,Z4616,Z1035,Z1035⟩,⟨Z1960,Z5553,Z1960,Z1960⟩,⟨Z2893,(R Z7471 u105 105),Z2893,Z2893⟩,Z3820⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,⟨(R Z1355 u89 89),Z4839,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2254 48),Z6365,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3135,(R (R Z7659 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R u75 Z601 75),Z4294,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1556 96),Z5211,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),Z6846,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z7826 u105 105),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4478,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1815 u67 67),Z5396,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2680 u114 114),(R (R Z7109 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3645⟩,⟨⟨Z1134,Z4658,Z1134,Z1134⟩,⟨(R u55 Z1996 55),Z5609,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2959,(R (R Z7509 u21 21) u85 85),Z2959,Z2959⟩,Z3860⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4166,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z4946,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,Z6717,Z2295,Z2295⟩,⟨Z3190,(R (R Z7681 u21 21) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z648,Z4338,Z648,Z648⟩,⟨(R u32 Z1582 32),Z5287,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z6936,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3460⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4534,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z5437,Z1860,Z1860⟩,⟨(R Z2757 u50 50),Z7147,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3703⟩,⟨⟨(R Z1195 u85 85),Z4702,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2041 48),Z5704,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,(R Z7551 u105 105),Z3006,Z3006⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1201,Z4718,Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z5743,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3023 u51 51),(R (R Z7570 u21 21) u85 85),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z377,Z4176,Z377,Z377⟩,⟨(R u32 Z1425 32),Z4960,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2315,(R Z6724 u105 105),Z2315,Z2315⟩,⟨Z3207,(R Z7689 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z667 u73 73),Z4352,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1603 96),Z5303,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),Z6951,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3467⟩,⟨⟨(R Z986 u67 67),Z4548,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R Z1869 u104 104),Z5453,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2774,Z7406,Z2774,Z2774⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4034,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4785,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2176,Z5837,Z2176,Z2176⟩,⟨Z3054,Z7611,Z3054,Z3054⟩⟩,⟨⟨(R u74 Z498 74),Z4222,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1466,Z5072,Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z6807 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7710 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z715 74),Z4400,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),Z5333,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z6987 u89 89),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3533⟩,⟨⟨Z1019,Z4584,Z1019,Z1019⟩,⟨Z1930,Z5511,Z1930,Z1930⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7434 u89 89),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3767⟩⟩,⟨⟨⟨Z277,Z4090,Z277,Z277⟩,⟨Z1329,Z4816,Z1329,Z1329⟩,⟨Z2232,Z6131,Z2232,Z2232⟩,⟨Z3103,(R (R (R Z7645 u21 21) u85 85) u105 105),Z3103,Z3103⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4266,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5170,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R Z6829 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,(R Z7751 u105 105),Z3357,Z3357⟩⟩,⟨⟨(R u75 Z767 75),Z4444,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5375,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2659,Z7092,Z2659,Z2659⟩,Z3617⟩,⟨⟨Z1040,Z4630,Z1040,Z1040⟩,⟨(R Z1971 u104 104),Z5571,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2904 49),(R Z7490 u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4138,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1382,Z4859,Z1382,Z1382⟩,⟨(R u112 Z2269 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3154,(R (R Z7665 u21 21) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z621,Z4306,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5238,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),Z6871,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z7852,Z3433,Z3433⟩⟩,⟨⟨Z894,Z4498,Z894,Z894⟩,⟨Z1828,Z5407,Z1828,Z1828⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7115 u21 21) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3661⟩,⟨⟨Z1141,Z4674,Z1141,Z1141⟩,⟨Z2018,Z5620,Z2018,Z2018⟩,⟨Z2984,(R (R Z7515 u89 89) u105 105),Z2984,Z2984⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z159,Z3986,Z159,Z159⟩,⟨(R u32 Z1210 32),Z4732,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u9 Z2090 9),Z5754,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3032,(R (R Z7576 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z382,Z4186,Z382,Z382⟩,⟨(R u32 Z1432 32),Z4981,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨(R u55 Z3226 55),(R Z7694 u89 89),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z679,Z4364,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5308,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2499 49),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨Z991,Z4558,Z991,Z991⟩,⟨(R Z1892 u33 33),Z5464,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2781 u114 114),(R Z7416 u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4046,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),Z4792,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2180 74),Z5871,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3078,Z7621,Z3078,Z3078⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4232,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1489,Z5087,Z1489,Z1489⟩,⟨(R u48 Z2359 48),(R Z6811 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7715 u89 89) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z738,Z4410,Z738,Z738⟩,⟨(R u96 Z1658 96),Z5342,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),Z7011,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩,⟨⟨Z1024,Z4594,Z1024,Z1024⟩,⟨Z1943,Z5522,Z1943,Z1943⟩,⟨(R u55 Z2841 55),(R Z7443 u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3774⟩⟩,⟨⟨⟨Z289,Z4104,Z289,Z289⟩,⟨(R u74 Z1347 74),Z4825,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2236 u105 105),Z6349,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3109,(R (R Z7650 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z590 u11 11),Z4278,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1533 32),Z5184,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2399,(R Z6833 u89 89),Z2399,Z2399⟩,⟨Z3378,(R Z7780 u105 105),Z3378,Z3378⟩⟩,⟨⟨Z777,Z4454,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5383,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2672,Z7099,Z2672,Z2672⟩,Z3632⟩,⟨⟨Z1108,Z4642,Z1108,Z1108⟩,⟨(R Z1976 u104 104),Z5588,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2911 49),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3847⟩⟩,⟨⟨⟨Z334,Z4152,Z334,Z334⟩,⟨(R u75 Z1396 75),Z4867,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2279 112),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z628,Z4318,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5266,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2434 112),Z6888,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3439⟩,⟨⟨Z920,Z4510,Z920,Z920⟩,⟨Z1847,Z5421,Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7120 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3668⟩,⟨⟨(R Z1145 u85 85),Z4688,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2026 u104 104) u119 119),Z5671,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R Z2993 u114 114),Z7525,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4002,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z4738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2102 9),Z5778,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3044,(R Z7586 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R Z401 u104 104),Z4202,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1446 96),Z5020,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2337,(R (R Z6794 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3250,(R (R Z7698 u89 89) u105 105),Z3250,Z3250⟩⟩,⟨⟨Z695,Z4378,Z695,Z695⟩,⟨(R u32 Z1639 32),Z5317,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2513 113),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨Z997,Z4566,Z997,Z997⟩,⟨Z1899,Z5473,Z1899,Z1899⟩,⟨(R Z2786 u114 114),(R (R Z7425 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3758⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,⟨(R u9 Z1260 9),Z4801,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2189,Z5991,Z2189,Z2189⟩,⟨Z3087,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z544 75),Z4242,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5137,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,(R Z7725 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z748,Z4422,Z748,Z748⟩,⟨Z1712,Z5351,Z1712,Z1712⟩,⟨Z2645,Z7035,Z2645,Z2645⟩,Z3589⟩,⟨⟨Z1030,Z4606,Z1030,Z1030⟩,⟨Z1956,Z5544,Z1956,Z1956⟩,⟨(R (R Z2890 u104 104) u119 119),Z7452,(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩,Z3800⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4118,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1351,Z4831,Z1351,Z1351⟩,⟨(R u48 Z2248 48),(R Z6359 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,(R (R Z7655 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4286,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1547 96),Z5199,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2406 48),(R Z6838 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3390,(R Z7798 u105 105),Z3390,Z3390⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4470,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5390,Z1797,Z1797⟩,⟨(R Z2676 u114 114),Z7106,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3641⟩,⟨⟨(R Z1119 u21 21),Z4652,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1990,Z5597,Z1990,Z1990⟩,⟨(R u113 Z2930 113),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3856⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4160,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u75 Z1406 75),Z4942,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2286 112),Z6547,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3182,(R (R Z7675 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u9 Z637 9),Z4332,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1579 32),Z5279,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2456 48),Z6899,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3455⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4522,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1854,Z5431,Z1854,Z1854⟩,⟨Z2749,Z7129,Z2749,Z2749⟩,Z3675⟩,⟨⟨(R u55 Z1167 55),Z4696,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2035 48),Z5685,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2998 u114 114),(R Z7539 u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z187,Z4018,Z187,Z187⟩,⟨(R u96 Z1232 96),Z4745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2141,Z5806,Z2141,Z2141⟩,⟨Z3049,Z7591,Z3049,Z3049⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4214,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1456 96),Z5055,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2344 u105 105),Z6798,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R Z3259 u119 119),(R (R Z7705 u89 89) u105 105),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u74 Z704 74),Z4390,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1645 96),Z5326,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2517 113),(R (R Z6980 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3515⟩,⟨⟨Z1015,Z4574,Z1015,Z1015⟩,⟨Z1923,Z5477,Z1923,Z1923⟩,⟨(R u55 Z2795 55),(R (R Z7429 u21 21) u85 85),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3762⟩⟩,⟨⟨⟨Z267,Z4078,Z267,Z267⟩,⟨Z1309,Z4807,Z1309,Z1309⟩,⟨(R Z2214 u11 11),Z6063,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3094,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4254,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1519,Z5158,Z1519,Z1519⟩,⟨(R u112 Z2377 112),(R (R Z6823 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R Z7734 u105 105),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z763 75),Z4434,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5361,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7082,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3613⟩,⟨⟨Z1036,Z4618,Z1036,Z1036⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R Z7472 u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3821⟩⟩,⟨⟨⟨Z308,Z4130,Z308,Z308⟩,⟨Z1360,Z4840,Z1360,Z1360⟩,⟨(R u48 Z2255 48),Z6377,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z605 74),Z4296,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1557 96),Z5213,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),Z6850,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R Z7830 u105 105),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4482,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1817 u67 67),Z5397,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2681,(R (R Z7110 u21 21) u85 85),Z2681,Z2681⟩,Z3647⟩,⟨⟨Z1137,Z4662,Z1137,Z1137⟩,⟨(R u55 Z1997 55),Z5610,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2962,(R (R Z7511 u21 21) u85 85),Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4168,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1418 32),Z4951,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2307,Z6718,Z2307,Z2307⟩,⟨Z3191,(R (R Z7685 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨(R u96 Z1599 96),Z5291,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),(R Z6939 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4536,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1864,Z5444,Z1864,Z1864⟩,⟨(R Z2759 u50 50),Z7170,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3704⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4706,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),Z5712,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,Z7555,Z3009,Z3009⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3974,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1203 32),Z4722,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z5744,Z2084,Z2084⟩,⟨(R Z3025 u51 51),(R (R (R Z7571 u21 21) u85 85) u105 105),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z378,Z4178,Z378,Z378⟩,⟨(R u32 Z1426 32),Z4965,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,Z6725,Z2318,Z2318⟩,⟨Z3208,(R (R Z7690 u89 89) u105 105),Z3208,Z3208⟩⟩,⟨⟨(R Z669 u73 73),Z4354,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1604 96),Z5304,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2480 112),(R Z6952 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3488⟩,⟨⟨(R Z988 u67 67),Z4550,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R Z1870 u104 104),Z5455,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2775,Z7410,Z2775,Z2775⟩,Z3718⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4038,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1242 96),Z4789,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2177 74),Z5849,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3073,(R Z7612 u105 105),Z3073,Z3073⟩⟩,⟨⟨(R u74 Z501 74),Z4226,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1479,Z5076,Z1479,Z1479⟩,⟨(R u48 Z2350 48),Z6808,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7711 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z716 74),Z4402,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1652 96),Z5334,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2603 113),(R Z6990 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3564⟩,⟨⟨Z1021,Z4586,Z1021,Z1021⟩,⟨Z1931,Z5512,Z1931,Z1931⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7435 u89 89),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3769⟩⟩,⟨⟨⟨Z282,Z4094,Z282,Z282⟩,⟨(R Z1330 u10 10),Z4817,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u75 Z2233 75),(R Z6143 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3104,(R (R Z7646 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨(R u32 Z1530 32),Z5176,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R Z6830 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3359,(R Z7753 u105 105),Z3359,Z3359⟩⟩,⟨⟨(R u75 Z768 75),Z4446,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5376,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2662,(R (R Z7095 u21 21) u85 85),Z2662,Z2662⟩,Z3618⟩,⟨⟨Z1041,Z4634,Z1041,Z1041⟩,⟨(R Z1972 u104 104),Z5575,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2907 49),Z7491,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4142,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1385 u11 11),Z4861,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2273 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3155,(R (R Z7666 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z622,Z4308,Z622,Z622⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨(R u112 Z2431 112),Z6872,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3434⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4500,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5414,Z1834,Z1834⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7117 u21 21) u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3663⟩,⟨⟨(R Z1142 u85 85),Z4678,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,Z5624,Z2021,Z2021⟩,⟨Z2985,(R Z7516 u89 89),Z2985,Z2985⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z160,Z3990,Z160,Z160⟩,⟨(R u32 Z1212 32),Z4735,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2093 9),Z5760,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3033,(R (R Z7581 u89 89) u105 105),Z3033,Z3033⟩⟩,⟨⟨Z385,Z4190,Z385,Z385⟩,⟨(R u96 Z1440 96),Z4982,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2331,(R (R Z6736 u21 21) u85 85),Z2331,Z2331⟩,⟨(R u55 Z3228 55),(R Z7695 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z680,Z4366,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5309,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6972 u21 21) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3496⟩,⟨⟨Z992,Z4560,Z992,Z992⟩,⟨(R (R Z1894 u5 5) u33 33),Z5466,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2782 u114 114),Z7422,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1250,Z4793,Z1250,Z1250⟩,⟨(R u74 Z2181 74),Z5879,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3080,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4234,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1490 u21 21),Z5093,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2360 48),Z6812,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7716 u89 89) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z740,Z4414,Z740,Z740⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5343,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7017 u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩,⟨⟨Z1025,Z4600,Z1025,Z1025⟩,⟨Z1948,Z5523,Z1948,Z1948⟩,⟨Z2866,Z7445,Z2866,Z2866⟩,Z3793⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,⟨Z1348,Z4826,Z1348,Z1348⟩,⟨Z2242,Z6351,Z2242,Z2242⟩,⟨Z3115,(R (R Z7652 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R Z591 u10 10),Z4280,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1534 32),Z5185,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,(R Z6834 u89 89),Z2401,Z2401⟩,⟨Z3380,(R Z7781 u105 105),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4458,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5384,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2673,(R Z7100 u105 105),Z2673,Z2673⟩,Z3633⟩,⟨⟨Z1112,Z4644,Z1112,Z1112⟩,⟨Z1977,Z5589,Z1977,Z1977⟩,⟨(R u49 Z2913 49),(R (R Z7502 u21 21) u85 85),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3852⟩⟩,⟨⟨⟨Z335,Z4154,Z335,Z335⟩,⟨(R u75 Z1403 75),Z4870,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2280 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3163,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3163,Z3163⟩⟩,⟨⟨(R u9 Z630 9),Z4322,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1576 32),Z5267,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3451⟩,⟨⟨(R Z931 u114 114),Z4514,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1848,Z5422,Z1848,Z1848⟩,⟨(R u113 Z2724 113),(R (R Z7121 u89 89) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3670⟩,⟨⟨(R Z1146 u85 85),Z4690,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2027 u104 104) u119 119),Z5673,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R Z2994 u114 114),Z7526,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z184,Z4006,Z184,Z184⟩,⟨(R u32 Z1219 32),Z4741,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2104 u33 33),Z5790,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3046,(R Z7587 u89 89),Z3046,Z3046⟩⟩,⟨⟨(R Z403 u104 104),Z4206,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1450 96),Z5022,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,(R Z6795 u89 89),Z2341,Z2341⟩,⟨Z3253,(R Z7699 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R Z697 u10 10),Z4382,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),Z5318,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2514 113),(R (R Z6976 u21 21) u85 85),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨Z999,Z4568,Z999,Z999⟩,⟨Z1918,Z5474,Z1918,Z1918⟩,⟨(R u55 Z2789 55),(R (R Z7426 u21 21) u85 85),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3759⟩⟩,⟨⟨⟨Z261,Z4066,Z261,Z261⟩,⟨(R u9 Z1264 9),Z4803,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2201,Z6022,Z2201,Z2201⟩,⟨Z3088,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u75 Z545 75),Z4246,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5143,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R Z7730 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z749 u11 11),Z4426,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1723,Z5353,Z1723,Z1723⟩,⟨Z2646,Z7069,Z2646,Z2646⟩,Z3591⟩,⟨⟨Z1031,Z4610,Z1031,Z1031⟩,⟨Z1958,Z5550,Z1958,Z1958⟩,⟨(R (R Z2891 u104 104) u119 119),Z7465,(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩,Z3810⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1352 74),Z4832,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2249 48),Z6361,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3133,(R (R Z7657 u21 21) u85 85),Z3133,Z3133⟩⟩,⟨⟨(R u75 Z599 75),Z4288,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1548 96),Z5203,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R Z6841 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,Z7811,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4474,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1813 u67 67),Z5391,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2677 u114 114),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3642⟩,⟨⟨Z1121,Z4654,Z1121,Z1121⟩,⟨Z1992,Z5603,Z1992,Z1992⟩,⟨Z2946,(R (R Z7506 u21 21) u85 85),Z2946,Z2946⟩,Z3858⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4162,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1408 u89 89),Z4943,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),(R Z6645 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3184,(R (R Z7677 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z646,Z4334,Z646,Z646⟩,⟨(R u32 Z1580 32),Z5280,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),Z6932,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3456⟩,⟨⟨Z936,Z4526,Z936,Z936⟩,⟨Z1858,Z5434,Z1858,Z1858⟩,⟨Z2750,Z7132,Z2750,Z2750⟩,Z3677⟩,⟨⟨Z1180,Z4698,Z1180,Z1180⟩,⟨(R u48 Z2038 48),Z5686,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2999,Z7541,Z2999,Z2999⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4028,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4750,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,Z5810,Z2144,Z2144⟩,⟨Z3050,(R Z7598 u105 105),Z3050,Z3050⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4216,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),Z5058,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2346 u105 105),(R Z6799 u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3260,(R Z7706 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z705,Z4392,Z705,Z705⟩,⟨(R u96 Z1646 96),Z5328,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3527⟩,⟨⟨Z1016,Z4576,Z1016,Z1016⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,⟨(R u55 Z2796 55),(R (R Z7431 u21 21) u85 85),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4080,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1312,Z4812,Z1312,Z1312⟩,⟨Z2223,Z6115,Z2223,Z2223⟩,⟨Z3099,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4258,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5159,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7741 u105 105),Z3339,Z3339⟩⟩,⟨⟨Z764,Z4436,Z764,Z764⟩,⟨Z1749,Z5362,Z1749,Z1749⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7083 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3614⟩,⟨⟨Z1037,Z4624,Z1037,Z1037⟩,⟨Z1968,Z5564,Z1968,Z1968⟩,⟨(R u49 Z2898 49),(R Z7473 u105 105),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3823⟩⟩,⟨⟨⟨Z309,Z4132,Z309,Z309⟩,⟨Z1362,Z4842,Z1362,Z1362⟩,⟨(R u48 Z2259 48),Z6409,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R (R Z7661 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z606 74),Z4298,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1558 96),Z5215,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),Z6857,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z7831 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4486,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3649⟩,⟨⟨Z1138,Z4666,Z1138,Z1138⟩,⟨Z1999,Z5611,Z1999,Z1999⟩,⟨Z2965,(R Z7512 u89 89),Z2965,Z2965⟩,Z3862⟩⟩,⟨⟨⟨Z353,Z4170,Z353,Z353⟩,⟨(R u32 Z1419 32),Z4956,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,(R (R Z6719 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3193,(R (R Z7686 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z660,Z4344,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5293,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3463⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4538,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1865 u104 104),Z5445,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2762,(R (R Z7399 u21 21) u85 85),Z2762,Z2762⟩,Z3708⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4710,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2045 48),Z5719,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7565,Z3018,Z3018⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3978,Z141,Z141⟩,⟨(R u32 Z1206 32),Z4726,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2087 9),Z5745,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3030,(R (R Z7573 u21 21) u85 85),Z3030,Z3030⟩⟩,⟨⟨Z379,Z4182,Z379,Z379⟩,⟨(R u32 Z1430 32),Z4969,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2319,Z6726,Z2319,Z2319⟩,⟨Z3210,(R Z7691 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R Z670 u73 73),Z4358,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1605 96),Z5305,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),Z6954,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3489⟩,⟨⟨Z989,Z4554,Z989,Z989⟩,⟨Z1871,Z5457,Z1871,Z1871⟩,⟨Z2776,(R Z7412 u89 89),Z2776,Z2776⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4042,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z4790,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2178 74),Z5852,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3075,(R Z7613 u105 105),Z3075,Z3075⟩⟩,⟨⟨(R u74 Z504 74),Z4228,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1482,Z5079,Z1482,Z1482⟩,⟨(R u48 Z2351 48),Z6809,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7712 u89 89) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z721,Z4404,Z721,Z721⟩,⟨(R u96 Z1653 96),Z5338,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2604 113),Z6996,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3566⟩,⟨⟨Z1022,Z4590,Z1022,Z1022⟩,⟨Z1934,Z5514,Z1934,Z1934⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7436 u89 89),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3771⟩⟩,⟨⟨⟨Z287,Z4098,Z287,Z287⟩,⟨(R Z1331 u10 10),Z4818,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u75 Z2234 75),Z6159,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3105,(R (R Z7647 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4274,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1531 32),Z5177,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6831 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,Z7757,Z3372,Z3372⟩⟩,⟨⟨(R u75 Z769 75),Z4450,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨Z2663,(R Z7096 u89 89),Z2663,Z2663⟩,Z3619⟩,⟨⟨Z1095,Z4636,Z1095,Z1095⟩,⟨(R Z1973 u104 104),Z5576,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2908 49),Z7492,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3831⟩⟩,⟨⟨⟨Z328,Z4146,Z328,Z328⟩,⟨(R u75 Z1394 75),Z4862,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2274 112),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3156,(R (R (R Z7667 u21 21) u85 85) u105 105),Z3156,Z3156⟩⟩,⟨⟨(R u9 Z624 9),Z4310,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1573 32),Z5253,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),Z6873,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3436⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4502,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5416,Z1843,Z1843⟩,⟨(R u49 Z2698 49),(R Z7118 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3665⟩,⟨⟨(R Z1143 u85 85),Z4682,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5637,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2988,(R Z7521 u89 89),Z2988,Z2988⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨Z161,Z3994,Z161,Z161⟩,⟨(R u32 Z1215 32),Z4736,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2096 9),Z5764,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3034,(R Z7582 u89 89),Z3034,Z3034⟩⟩,⟨⟨Z391,Z4194,Z391,Z391⟩,⟨(R u96 Z1444 96),Z4984,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,Z6742,Z2335,Z2335⟩,⟨Z3234,(R Z7696 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z693 u10 10),Z4370,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1624,Z5312,Z1624,Z1624⟩,⟨(R u113 Z2511 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨Z993,Z4562,Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),Z5467,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2783 u114 114),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1255,Z4798,Z1255,Z1255⟩,⟨(R u74 Z2182 74),Z5973,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3081,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4236,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1502,Z5108,Z1502,Z1502⟩,⟨(R u48 Z2361 48),Z6815,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7717 u89 89) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z746 u11 11),Z4416,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5345,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z7028,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩,⟨⟨Z1027,Z4602,Z1027,Z1027⟩,⟨Z1950,Z5525,Z1950,Z1950⟩,⟨Z2879,(R Z7446 u105 105),Z2879,Z2879⟩,Z3794⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4110,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1349 74),Z4828,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2243 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3121,Z3121⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4282,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1535 32),Z5186,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R Z6836 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7784,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5385,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2674,Z7101,Z2674,Z2674⟩,Z3635⟩,⟨⟨Z1114,Z4646,Z1114,Z1114⟩,⟨Z1984,Z5591,Z1984,Z1984⟩,⟨(R u113 Z2921 113),(R (R Z7503 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩⟩,⟨⟨⟨Z336,Z4156,Z336,Z336⟩,⟨Z1404,Z4916,Z1404,Z1404⟩,⟨(R u112 Z2281 112),Z6533,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3179,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3179,Z3179⟩⟩,⟨⟨(R u9 Z631 9),Z4326,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1577 32),Z5272,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2436 112),(R Z6890 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3452⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4516,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1852,Z5424,Z1852,Z1852⟩,⟨Z2734,(R Z7126 u89 89),Z2734,Z2734⟩,Z3672⟩,⟨⟨Z1147,Z4692,Z1147,Z1147⟩,⟨(R (R Z2028 u104 104) u119 119),Z5679,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R Z2996 u114 114),Z7530,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z185,Z4010,Z185,Z185⟩,⟨(R u32 Z1221 32),Z4742,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z3047,Z7589,Z3047,Z3047⟩⟩,⟨⟨(R Z404 u104 104),Z4210,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u96 Z1451 96),Z5023,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2342 u105 105),Z6796,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3256,(R Z7703 u89 89),Z3256,Z3256⟩⟩,⟨⟨(R u74 Z702 74),Z4384,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1643 96),Z5320,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R (R Z6977 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z1005,Z4570,Z1005,Z1005⟩,⟨Z1920,Z5475,Z1920,Z1920⟩,⟨(R u55 Z2790 55),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3760⟩⟩,⟨⟨⟨Z262,Z4070,Z262,Z262⟩,⟨(R u9 Z1270 9),Z4804,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2203,Z6026,Z2203,Z2203⟩,⟨Z3092,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u75 Z548 75),Z4248,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5146,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R Z7731 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z761 75),Z4430,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5354,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2647,(R (R Z7070 u21 21) u85 85),Z2647,Z2647⟩,Z3593⟩,⟨⟨Z1034,Z4614,Z1034,Z1034⟩,⟨Z1959,Z5552,Z1959,Z1959⟩,⟨(R Z2892 u104 104),(R Z7469 u105 105),(R Z2892 u104 104),(R Z2892 u104 104)⟩,Z3813⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4124,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1353 74),Z4837,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2253 48),Z6363,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3134,(R (R Z7658 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u75 Z600 75),Z4290,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1549 96),Z5206,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),Z6842,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R Z7818 u105 105),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4476,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1814 u67 67),Z5395,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2678 u114 114),(R (R Z7108 u21 21) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3644⟩,⟨⟨Z1133,Z4656,Z1133,Z1133⟩,⟨(R u55 Z1993 55),Z5608,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2958,(R (R Z7507 u21 21) u85 85),Z2958,Z2958⟩,Z3859⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4164,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1413,Z4945,Z1413,Z1413⟩,⟨Z2292,Z6710,Z2292,Z2292⟩,⟨Z3189,(R (R Z7679 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z647,Z4336,Z647,Z647⟩,⟨(R u32 Z1581 32),Z5284,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2458 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3458⟩,⟨⟨Z941,Z4530,Z941,Z941⟩,⟨Z1859,Z5436,Z1859,Z1859⟩,⟨Z2754,(R Z7138 u105 105),Z2754,Z2754⟩,Z3680⟩,⟨⟨Z1191,Z4700,Z1191,Z1191⟩,⟨(R u48 Z2039 48),Z5692,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,Z7545,Z3005,Z3005⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4030,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4768,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2159 u10 10),Z5826,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3051,Z7599,Z3051,Z3051⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4218,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1458 96),Z5062,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2347 u105 105),Z6800,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3261 u119 119),(R Z7707 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z706,Z4394,Z706,Z706⟩,⟨(R u96 Z1648 96),Z5330,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),(R Z6982 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3528⟩,⟨⟨Z1017,Z4578,Z1017,Z1017⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨(R u55 Z2797 55),(R (R Z7432 u21 21) u85 85),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4082,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨(R u75 Z2224 75),(R (R Z6123 u21 21) u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3100,(R (R Z7643 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4260,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,Z7747,Z3351,Z3351⟩⟩,⟨⟨Z765,Z4438,Z765,Z765⟩,⟨(R Z1759 u114 114),Z5368,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7084 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z1038,Z4626,Z1038,Z1038⟩,⟨Z1969,Z5565,Z1969,Z1969⟩,⟨(R u49 Z2901 49),Z7487,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3824⟩⟩,⟨⟨⟨Z310,Z4134,Z310,Z310⟩,⟨Z1371,Z4848,Z1371,Z1371⟩,⟨(R u48 Z2260 48),Z6411,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3152,(R (R Z7662 u21 21) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z618,Z4300,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z6863 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R Z7832 u105 105),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4490,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5402,Z1821,Z1821⟩,⟨(R u49 Z2686 49),(R (R Z7112 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3651⟩,⟨⟨Z1139,Z4668,Z1139,Z1139⟩,⟨Z2014,Z5616,Z2014,Z2014⟩,⟨(R Z2971 u50 50),(R Z7513 u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3863⟩⟩,⟨⟨⟨Z354,Z4172,Z354,Z354⟩,⟨(R u32 Z1420 32),Z4957,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,(R Z6720 u89 89),Z2313,Z2313⟩,⟨Z3201,(R (R Z7687 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R Z665 u73 73),Z4348,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5298,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R Z6948 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3464⟩,⟨⟨Z967,Z4542,Z967,Z967⟩,⟨(R Z1866 u104 104),Z5446,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,Z7403,Z2764,Z2764⟩,Z3710⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4714,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2047 48),Z5720,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3020 u51 51),(R (R (R Z7567 u21 21) u85 85) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30032 ok30032)
