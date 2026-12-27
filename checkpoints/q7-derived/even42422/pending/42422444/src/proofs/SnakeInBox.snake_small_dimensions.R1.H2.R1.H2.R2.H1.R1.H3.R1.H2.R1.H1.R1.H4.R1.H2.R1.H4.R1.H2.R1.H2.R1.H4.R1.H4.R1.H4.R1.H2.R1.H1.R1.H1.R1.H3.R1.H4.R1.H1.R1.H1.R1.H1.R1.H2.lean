import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29410 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3244411) (lf 1335435) (lf 1335435)) (node (lf 3288719405) (lf 8043618172535514284062) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 9224065668171392303116) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 107763145932836) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 1134996726899245086) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 9150512902146787754038) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 8560027918612425900046) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 9224480013630762303526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 981886983952621706) (lf 918844286085726280) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292335) (lf 1157516373094875148) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 738671706104954900) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 1126030756914511922) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 7526983236581629083676) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 141303619682346) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 945840589646413850) (lf 8255266891) (lf 8255266891)) (lf 3539273))) (node (node (node (lf 10403045515) (lf 756694357259911184) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 133055538430163) (lf 1107962482066276364) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537855774774) (lf 9224416962136467374116) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 46732801187861) (lf 819749701120606252) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949019) (lf 8043735281518988918842) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 945833992576647182) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747998) (lf 1126007667169984554) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 846764701413228684) (lf 1135020366734786638) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2105535) (lf 1157555955648282638) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 9932455956) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 9224471022924181962820) (lf 3490079) (lf 3490079))) (node (node (lf 15637749925) (lf 6862972507520915324956) (lf 15637749925) (lf 15637749925)) (node (lf 1053962173263995018) (lf 1071967770646528074) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 132507192090799) (lf 107762474844186) (lf 132507192090799) (lf 132507192090799)) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 810737553325326360) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 9298239971626505338924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 9002920912068589207564) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950943288) (lf 11140481062) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12215107736) (lf 981880387217866798) (lf 12215107736) (lf 12215107736)) (node (lf 8389107771) (lf 9372081006510169096264) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356811) (lf 7748515294555805351950) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 1099005860212703274) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592719) (lf 5829873768000938803216) (lf 122608365592719) (lf 122608365592719)) (node (lf 178126521434181) (lf 17248190484) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990819) (lf 9076707892761608142868) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 9076897073632771997770) (lf 3260715) (lf 3260715))) (node (node (lf 90671650296583557193433100) (lf 9297996768450533867548) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879407095822) (lf 1157562559563251828) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507192074417) (lf 9076870025646728658970) (lf 132507192074417) (lf 132507192074417)) (lf 3195235))) (node (node (node (lf 96216999387275) (lf 1134996726765027356) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258023) (lf 9372062977818008420398) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667287) (lf 9002677718788222386190) (lf 16577667287) (lf 16577667287)) (node (lf 68727732002875) (lf 9076707902657212792870) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50029859676187) (lf 837769597188259894) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 9224317870850037137422) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1107993268392067122) (lf 3514795) (lf 3514795))) (node (node (lf 160532187643941) (lf 8043483061248158040088) (lf 160532187643941) (lf 160532187643941)) (node (lf 57730333745221) (lf 1157559255659610148) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598065704) (lf 7748371185964799000602) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3375425) (lf 9224480053213180903534) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810447) (lf 6862945487022662680606) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491791) (lf 6051198665889813790732) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727597867061) (lf 945846087204552740) (lf 68727597867061) (lf 68727597867061)) (lf 3178869)))) (node (node (node (node (lf 11342651537) (lf 3473789) (lf 11342651537) (lf 11342651537)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 90169349013516) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 111061680865316) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10035389090458612408332) (lf 819747502097350696) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416622745) (lf 9372026953419035902006) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 747675606824828942) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084797) (lf 127550328553514) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237069845) (lf 981894680869027912) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 693632416597884942) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 90169885884436) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 8781560013969997512772) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 8043492070646436053020) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 141303216980018) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16040943819) (lf 1098962979258712090) (lf 16040943819) (lf 16040943819)) (lf 3293515))) (node (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 1378133375436881971) (lf 9371846801737359360040) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327403610195) (lf 1044912086343630860) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421719) (lf 9003083054849314373668) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108525703317) (lf 927836092177694764) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393243) (lf 9150566947541339553850) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 1098956382188945422) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711701987074490430) (lf 1071967769371164714) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52228882915343) (lf 1135023665269669972) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 725164212334313492) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 1125981278890704916) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 9076743951245441122378) (lf 3227941) (lf 3227941))) (node (node (lf 32438747504683) (lf 7822230220953321111580) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1157555960211685458) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 111061009776666) (lf 140203773485231) (lf 140203773485231)) (lf 3424599))) (node (node (node (lf 918828891648401546) (lf 954852741401444376) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859460757) (lf 7600878309163263246382) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098997070630109380) (lf 9076743917160580661260) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775554793) (lf 7748515307749944885286) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14362787998) (lf 1144009973803499566) (lf 14362787998) (lf 14362787998)) (node (lf 4094009373) (lf 9371927886321861476428) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967331868874) (lf 9224254820455253835790) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105597) (lf 16509747242) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 6862900443329807499280) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 1157560354097512468) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 9003056024455457079316) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 8781695129655400267858) (lf 3457327) (lf 3457327))) (node (node (lf 846773498580074636) (lf 8043699236229295472668) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 6051171644292049518604) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731804336) (lf 747687701452734500) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3342691))) (node (node (node (lf 113811198713999) (lf 783715955963707422) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 9150422829054728552500) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967038163) (lf 693632411296284686) (lf 14967038163) (lf 14967038163)) (node (lf 13946297033705294348346) (lf 9002956955159259398182) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1270064576834289691) (lf 1116992774085738550) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 9372063002007264231514) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 130851414065166) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 1071967769371164722) (lf 3375377) (lf 3375377))) (node (node (lf 125906229469349) (lf 8043618169236979400728) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 91268122558502) (lf 14564270277) (lf 14564270277)) (node (lf 132506789159081) (lf 9002749782979330211866) (lf 132506789159081) (lf 132506789159081)) (lf 3506497)) (node (node (lf 131403519221927) (lf 6862972508620426952734) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465225) (lf 7453151215494289850380) (lf 5436465225) (lf 5436465225)) (node (lf 1675407239156768820) (lf 1098968476816850980) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3211639)))) (node (node (node (node (lf 11275534480) (lf 3383707) (lf 11275534480) (lf 11275534480)) (node (lf 7583703057) (lf 8043735266125826129950) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 8560036924712169029644) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 9224281854147646013476) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 927833893154439208) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 8043681238323460374586) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 8560036925811680657422) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498824769596) (lf 137447141163050) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736230924) (lf 1144024267454660680) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 88520215838734) (lf 1056831) (lf 1056831)) (node (lf 778329) (lf 747678905359712276) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 115461874925636) (lf 3391773) (lf 3391773))) (node (node (lf 11342766245) (lf 9371657643955939688476) (lf 11342766245) (lf 11342766245)) (node (lf 113813212455051) (lf 17248583748) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826572574827) (lf 909811792090644506) (lf 69826572574827) (lf 69826572574827)) (lf 3408207))) (node (node (node (lf 42334217805837) (lf 927831143100301328) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 9372026945722454507560) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1125976880844259340) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516011702) (lf 909818389160345638) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 116558702772373) (lf 810743601377476654) (lf 116558702772373) (lf 116558702772373)) (node (lf 1126004373065261210) (lf 9372026955618059157562) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 909805195020877838) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824383) (lf 1044950569250865194) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10551960982613844549658) (lf 1080983768276009050) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1450145) (lf 141297176690708) (lf 1450145) (lf 1450145)) (node (lf 1712289) (lf 1071938082557018132) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 9076843030437243453514) (lf 3211559) (lf 3211559))) (node (node (lf 10994736881380318609451) (lf 7379535384781250838556) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 114362968260804) (lf 1157555961688080488) (lf 114362968260804) (lf 114362968260804)) (node (lf 1080995317913600174) (lf 9224317877447106904090) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3375457))) (node (node (node (lf 2080514063) (lf 783715955829489692) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520925844) (lf 8043618181331607306286) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1098997070629994644) (lf 135249326424076) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445854497302812360888) (lf 9002893904764476096550) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573028833030774804) (lf 918833290969448500) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107373) (lf 9372062994310682837068) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 8781559984283183562766) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3219847) (lf 1126030756914511914) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 9371729694952907980816) (lf 1319069) (lf 1319069)) (node (lf 125358554284229) (lf 10805788698) (lf 125358554284229) (lf 125358554284229)) (node (lf 1099005867796758692) (lf 9003083046053221351444) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227955) (lf 9224444009022999085138) (lf 3227955) (lf 3227955))) (node (node (lf 103365704188044) (lf 8043735265026314502172) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714443) (lf 7231763265011608305676) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691)) (lf 3244399))) (node (node (node (lf 113811198828687) (lf 900809546275553310) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 9150548929844295155764) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 8781343811501069385742) (lf 16577716439) (lf 16577716439)) (node (lf 139105067163867) (lf 9003056034351061729318) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120407060603019) (lf 927843788759089210) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9372081032898448162936) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 9003083042754686468110) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 1071972167417741362) (lf 3490065) (lf 3490065))) (node (node (lf 1026919682362613922) (lf 9372080980121890029592) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15638143177) (lf 1157552658723962918) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 7453232287984164061210) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227973)) (node (node (lf 131404458745999) (lf 8043591150937750011934) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965261) (lf 8781316788803793485836) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576181) (lf 909817289648783396) (lf 139104664576181) (lf 139104664576181)) (lf 3408249)))) (node (node (node (node (lf 109962438312080) (lf 3506559) (lf 109962438312080) (lf 109962438312080)) (node (lf 16174686383) (lf 9298140884738121613342) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 1044912086343565324) (lf 185823505596499) (lf 185823505596499)) (node (lf 69826975031351) (lf 9076743930354720194596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 9371864826031473524794) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 9224119712466432475150) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 13153894442) (lf 2089087) (lf 2089087))) (node (node (lf 103914386137229) (lf 1144026466477916236) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 1157540562485264398) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 882786895388819476) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 134153572876356) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 8043555121041219354652) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 1157552661139882058) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856700463) (lf 1107970178647736346) (lf 62129856700463) (lf 62129856700463)) (lf 3195219))) (node (node (node (lf 95118293049483) (lf 1144003925214478352) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 8043618180232095678508) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530389) (lf 7748542315054057996300) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440393833) (lf 1125991174495354918) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282224793) (lf 918829992434565166) (lf 12282224793) (lf 12282224793)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 1071934784022134798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099197104318) (lf 1108000964973576234) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095707) (lf 1144046257687216240) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1157540562887917588) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9002893894868871446548) (lf 1990885) (lf 1990885)) (node (lf 3506473) (lf 137452510462026) (lf 3506473) (lf 3506473))) (node (node (lf 1417261) (lf 7896044218846057807900) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 16510099574) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577380161132323012656) (lf 130852219371546) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3490145))) (node (node (node (lf 3154370575) (lf 918823944650850332) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 9371873826633658515502) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822162) (lf 666610812995141646) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 8560199068592405823526) (lf 2056315) (lf 2056315))) (node (node (lf 12416393365) (lf 1080962877555081268) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 9372026969911710318676) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 8560235084195285319694) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 1044942872669356082) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 9372026932528314974224) (lf 1368227) (lf 1368227)) (node (lf 1687752) (lf 11007172644) (lf 1687752) (lf 1687752)) (node (lf 62129453998121) (lf 738675004102967322) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 9076870068527682142312) (lf 3391797) (lf 3391797))) (node (node (lf 26941189349391) (lf 9298140883638609985564) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717199) (lf 8781289767206029213708) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 9224119724561060380708) (lf 16577880275) (lf 16577880275)) (lf 3457393))) (node (node (node (lf 927837191354318991) (lf 963859941058854942) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 8043618185729653817398) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 738668407033200654) (lf 1777753) (lf 1777753)) (node (lf 138005018534075) (lf 135251071254566) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 837756402579759242) (lf 1080966176089964602) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 2105377) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 693635709294297108) (lf 6375989279) (lf 6375989279)) (node (lf 3293461) (lf 1126027458379579442) (lf 3293461) (lf 3293461))) (node (node (lf 3154452519) (lf 6641539521041959993372) (lf 3154452519) (lf 3154452519)) (node (lf 14027399365) (lf 141301337702442) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 9224119719063502241818) (lf 1925227) (lf 1925227)) (lf 3375433)) (node (node (lf 1071961176731410574) (lf 7527109338470707314718) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965201) (lf 693631311784656908) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 1071946878650040356) (lf 136905641205973) (lf 136905641205973)) (lf 3506553))))) (node (node (node (node (node (lf 1327242) (lf 3277179) (lf 1327242) (lf 1327242)) (node (lf 3288719377) (lf 8855274911780210950174) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 738667307521572876) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 9002893903664964468772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389081661512728588) (lf 1144003926154002462) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 90169483231246) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 107756703334442) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 927851485340483656) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 1157552656979132428) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 7231862348601457147924) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 7748542345840383574084) (lf 3473689) (lf 3473689))) (node (node (lf 95668787273890) (lf 7600770212876601507868) (lf 95668787273890) (lf 95668787273890)) (node (lf 58829979623499) (lf 141302814277682) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255266859) (lf 1044919782924959770) (lf 8255266859) (lf 8255266859)) (lf 3162443))) (node (node (node (lf 13624270987) (lf 774708755769425936) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 8043618178033072422952) (lf 16174686377) (lf 16174686377)) (node (lf 133055538446547) (lf 1125976880844193804) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204444672215) (lf 130852890460196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039680132481045) (lf 837764099630121004) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 67623924883483) (lf 9371900854828492554298) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 1044913185855193102) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747966) (lf 945866977925742634) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 846764701413179532) (lf 1144027565989544014) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1548473) (lf 1098956383061966862) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 1071938082556952596) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 8560235117180634153034) (lf 3522847) (lf 3522847))) (node (node (lf 15637815465) (lf 8043564128240474112028) (lf 15637815465) (lf 15637815465)) (node (lf 1053962173398212746) (lf 1157552661676752978) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203907735759) (lf 8781532969282489057306) (lf 140203907735759) (lf 140203907735759)) (lf 3391829))) (node (node (node (lf 112711552868493) (lf 837759151089598488) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 9372026947921477763116) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 9224281840953506480140) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445950812216) (lf 1071947978161668134) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14362591384) (lf 1080959579020197934) (lf 14362591384) (lf 14362591384)) (node (lf 4094074925) (lf 9150539935839179931724) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356763) (lf 107761669537806) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 1126027458379579434) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 6862891436130552741904) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 1098966829697499156) (lf 178126521466949) (lf 178126521466949)) (node (lf 133056612303010) (lf 9224281845351552991252) (lf 133056612303010) (lf 133056612303010)) (node (lf 3309867) (lf 9224471026222716846154) (lf 3309867) (lf 3309867))) (node (node (lf 11068316686594672459788) (lf 9371783744745506291740) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448523) (lf 1126035157578367094) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 9224443978236673507354) (lf 132507191877809) (lf 132507191877809)) (lf 3228003))) (node (node (node (lf 113809185431691) (lf 1144003926019784732) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639143) (lf 9372080992216517935150) (lf 12416639143) (lf 12416639143)) (node (lf 1777879) (lf 6051225688587089690638) (lf 1777879) (lf 1777879)) (node (lf 68727731871803) (lf 9224281855247157641254) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 927841589735833654) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9298239996915272777818) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 127552879132686) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1126007667169984562) (lf 3547567) (lf 3547567))) (node (node (lf 160532187676709) (lf 6862900447727854010392) (lf 160532187676709) (lf 160532187676709)) (node (lf 1477237858288402505) (lf 91270269976614) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 136904835899561) (lf 8560027925209495666714) (lf 136904835899561) (lf 136904835899561)) (lf 3408193)) (node (node (lf 61026049777679) (lf 8043537107742221467678) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 666609713483513868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 1044925280483098660) (lf 66528305913909) (lf 66528305913909)) (lf 3277173)))) (node (node (node (node (lf 13490135185) (lf 3506557) (lf 13490135185) (lf 13490135185)) (node (lf 7583703085) (lf 8043681222930297585694) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 9002749775282748817420) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 8781559996377811468324) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9731956877) (lf 837761900606865448) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 9298276005921082507318) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 7231871352502177021966) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227619388) (lf 409642) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025421) (lf 1080973872671359048) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 1157509776159227918) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 8781388850795878055956) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 9002920942854914785348) (lf 3277083) (lf 3277083))) (node (node (lf 57727112241189) (lf 8855148809891132719132) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 141303753916466) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16846250187) (lf 1107970178647670810) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 837759150552727568) (lf 24740957921293) (lf 24740957921293)) (node (lf 168228903354419) (lf 9371864816135868874792) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327672045651) (lf 9395650572) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310192311) (lf 9076870031144286797860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 1080958479508570156) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610971) (lf 9298140900131284402234) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905947) (lf 1107963581577904142) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889967) (lf 1098989367538040874) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52231030431771) (lf 1144030864524427348) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 738678859507204116) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 882786895388885012) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 9224317903835385970762) (lf 3260709) (lf 3260709))) (node (node (lf 58827026571307) (lf 8043591149838238384156) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249052440094493409292) (lf 1157559258746617938) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773255855) (lf 9224281848650087874586) (lf 140203773255855) (lf 140203773255855)) (lf 3391835))) (node (node (node (lf 918828892453707914) (lf 1144003925751349272) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 8855256906177794457646) (lf 134702322458773) (lf 134702322458773)) (node (lf 972894631594852500) (lf 127552744914956) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905775554777) (lf 8560172046994641551398) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1253401) (lf 819754099167117364) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 9298239989218691383372) (lf 8389107757) (lf 8389107757)) (node (lf 999919527894007962) (lf 7748542316153569624078) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105593) (lf 16778215466) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 8043492064049366286352) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 141297579278362) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 130851816718356) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 9076843034835289964626) (lf 3522863) (lf 3522863))) (node (node (lf 103365905588388) (lf 9298077833243826683932) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027448463) (lf 6124958620587021942796) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731607728) (lf 7231871364596804927524) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3211625))) (node (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 9371783757939645825076) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 7748326143371455447054) (lf 16577650899) (lf 16577650899)) (node (lf 13946306040904549089338) (lf 9224317884044176670758) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 87421711769739) (lf 1144014371850010678) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341883) (lf 9298276037806919712880) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 134149948997646) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 1098989367538040882) (lf 3408145) (lf 3408145))) (node (node (lf 125906229502117) (lf 9371864807339775852568) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 909818389160312865) (lf 15638012101) (lf 15638012101)) (node (lf 136904835670185) (lf 9076536759274302636058) (lf 136904835670185) (lf 136904835670185)) (lf 3522881)) (node (node (lf 131403519221903) (lf 8043564129339985739806) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 7748299120674179547148) (lf 7583965263) (lf 7583965263)) (node (lf 1675405039931916340) (lf 1107975676205809700) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3252619)))) (node (node (node (node (lf 13423018128) (lf 3408255) (lf 13423018128) (lf 13423018128)) (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 91268860657676) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511255) (lf 115459727441956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14026940557) (lf 981877088682983464) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 9298059835337991585850) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 91268994875406) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 909834881834975274) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 954875282128011340) (lf 86322065875085) (lf 86322065875085)) (node (lf 466993) (lf 141296773971982) (lf 466993) (lf 466993)) (node (lf 778321) (lf 7453232284685629177876) (lf 778321) (lf 778321)) (node (lf 3440925) (lf 9224317900536851087428) (lf 3440925) (lf 3440925))) (node (node (lf 128104447402149) (lf 6862945485923151052828) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 1098986072023400516) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856929839) (lf 945840589646479386) (lf 62129856929839) (lf 62129856929839)) (lf 3457359))) (node (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 9372080988917983051816) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 7748515293456293724172) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371592886) (lf 945847186716180518) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 954862087519273109) (lf 819750800632234030) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1126004373065261210) (lf 9298276008120105762874) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 945833992576712718) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 14093533226) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86441664369572614550798350) (lf 1144034163059310682) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 882794047583322132) (lf 2105521) (lf 2105521)) (node (lf 1153043564894748832) (lf 1125981278890770452) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3326247) (lf 9224416983027188301898) (lf 3326247) (lf 3326247))) (node (node (lf 1342130966160048171) (lf 7527109337371195686940) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 936861435992506508) (lf 1157559260223012968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144046262788145326) (lf 127553684439066) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3408225))) (node (node (node (lf 25840603766799) (lf 810737553593761820) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098979476296204436) (lf 9297996778346138517550) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 137448349712396) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 9076680881059448520742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253525) (lf 927840490224205876) (lf 1253525) (lf 1253525)) (node (lf 12685107357) (lf 9372081008709192351820) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9002920913168100835342) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 1126034055449444394) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 9371765723749927010320) (lf 1319065) (lf 1319065)) (node (lf 125358554316997) (lf 17248239642) (lf 125358554316997) (lf 125358554316997)) (node (lf 1908841) (lf 9224443974938138624020) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 9076897078030818508882) (lf 3277107) (lf 3277107))) (node (node (lf 846773498580074636) (lf 9298113862040845713436) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893197967) (lf 7453124193896525578252) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 91270471270436) (lf 16846332147) (lf 16846332147)) (lf 3285391))) (node (node (node (lf 783713206245908618) (lf 918823944785068062) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639465) (lf 9372026952319524274228) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 9076491716680959082510) (lf 1827031) (lf 1827031)) (node (lf 139105067032763) (lf 9224416963235979001894) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 954865386523361338) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 88520216551438) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 9076870019049658892302) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 1126015363751493682) (lf 3522833) (lf 3522833))) (node (node (lf 1026919682631049378) (lf 6198817663272125448220) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1777865) (lf 17248337958) (lf 1777865) (lf 1777865)) (node (lf 1117020815994978472) (lf 7748380193164053757978) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260741)) (node (node (lf 855780697969049742) (lf 6863008537417445982238) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448785) (lf 9002677717688710758412) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 945846087204618276) (lf 134706483601589) (lf 134706483601589)) (lf 3424633)))) (node (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9371927861033094037534) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 9395585036) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923154006) (lf 9224317882944665042980) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 29139004497941) (lf 1144006675268616232) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624193450011) (lf 8043708259921224646714) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 78068681359374) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 1071964470836232234) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6936696433977169445004) (lf 954876381639639118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564857) (lf 1157552657113350158) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 909808493555695636) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 9003083072441500418116) (lf 3408159) (lf 3408159))) (node (node (lf 15637749927) (lf 8855211860285916020764) (lf 15637749927) (lf 15637749927)) (node (lf 1053962173398221003) (lf 13557309514) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 61030076637231) (lf 1125984577425653786) (lf 61030076637231) (lf 61030076637231)) (lf 3227987))) (node (node (node (lf 112710479093899) (lf 734172511369134104) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 8855355984270085161004) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 8560199054298754662412) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 882796790993535014) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429708441) (lf 927837191689322542) (lf 14429708441) (lf 14429708441)) (node (lf 4094124085) (lf 9298140907827865796680) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 1098956382189010958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881518900173848766) (lf 1126015363751493674) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14966579355) (lf 1135043456478969976) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 1044923634168954900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 111060607123476) (lf 1876131) (lf 1876131)) (node (lf 3522857) (lf 9003083075740035301450) (lf 3522857) (lf 3522857))) (node (node (lf 26941055131685) (lf 8043618171436002656284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 17248993398) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 134150754304026) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3514795))) (node (node (node (lf 5301854223) (lf 927831143905607708) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 9298140893534214635566) (lf 31339772796967) (lf 31339772796967)) (node (lf 1540295950055702615) (lf 666610813532012558) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 69827377979483) (lf 111061815083046) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14563877013) (lf 1116991674574110772) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 9372081013107238862932) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 115458251046926) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 13153894450) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 1351717) (lf 1351717)) (node (lf 1753288) (lf 11006910500) (lf 1753288) (lf 1753288)) (node (lf 66527500509225) (lf 738675004639838234) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 9224471042715391262824) (lf 3359035) (lf 3359035))) (node (node (lf 25841409253391) (lf 9371927859933582409756) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845519) (lf 9002650696090946486284) (lf 16040845519) (lf 16040845519)) (node (lf 16846315731) (lf 90163309264932) (lf 16846315731) (lf 16846315731)) (lf 3482023))) (node (node (node (lf 927837191354310794) (lf 981874339568369694) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639529) (lf 9371783759039157452854) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 738668407570071566) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 137450094542886) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 981871590655615114) (lf 1116994973108994106) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 141303619682337) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 84672327663636) (lf 8523603999) (lf 8523603999)) (node (lf 3326229) (lf 15972810802) (lf 3326229) (lf 3326229))) (node (node (lf 3691323431) (lf 6715326497336932417564) (lf 3691323431) (lf 3691323431)) (node (lf 15638012101) (lf 141302814277674) (lf 15638012101) (lf 15638012101)) (node (lf 8255299691) (lf 84665751126042) (lf 8255299691) (lf 8255299691)) (lf 3424585)) (node (node (lf 8781505959783715618958) (lf 7600896314765679738910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 7748326142271943819276) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 1125990074983792676) (lf 136905641074869) (lf 136905641074869)) (lf 3539321))))) (node (node (node (node (node (lf 319503) (lf 3391869) (lf 319503) (lf 319503)) (node (lf 7583703087) (lf 9150422816960100646942) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 738667308058443788) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 9224254832549881741348) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 9371927874227233570870) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8781388847497343172622) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 111055640870954) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 15944730714125) (lf 954873083104755784) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 17248124940) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 7453223277486374420500) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 8560199085085080240196) (lf 3490073) (lf 3490073))) (node (node (lf 100066833784994) (lf 7822131141761518780444) (lf 100066833784994) (lf 100066833784994)) (node (lf 12175328519692063703115) (lf 1318962) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7181262891) (lf 10335109146) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 13624369291) (lf 783715955024183312) (lf 13624369291) (lf 13624369291)) (node (lf 16174686353) (lf 9297996775047603634216) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 882782497342373900) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 134151425392676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132513813) (lf 900814494413422636) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 94905178124558541550665754) (lf 8043744288718243676218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978131) (lf 9529802766) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711704186634616894) (lf 1044946171204288554) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 981901277938794580) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 1157559254183215118) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 115462277578826) (lf 3178789) (lf 3178789))) (node (node (lf 15637881001) (lf 9371729701549977747484) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 14094180434) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 9076680874462378754074) (lf 140203907735727) (lf 140203907735727)) (lf 3424597))) (node (node (node (lf 774704907479523466) (lf 900809545872900120) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 115458116829196) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955258445145505848) (lf 1098969576328544294) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14362787992) (lf 1116988376039227438) (lf 14362787992) (lf 14362787992)) (node (lf 4094074909) (lf 9298113888429124780108) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 8781532962685419290638) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 15972810794) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 8043483056850111528976) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1157559254585868308) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 115458653700116) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 9224480033421971603530) (lf 3326251) (lf 3326251))) (node (node (lf 97318390243469) (lf 8043681221830785957916) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 5460875833932270125068) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789224625) (lf 9076897047244492931098) (lf 132506789224625) (lf 132506789224625)) (lf 3260771))) (node (node (node (lf 96217938927759) (lf 756694358199435294) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 9371765743541136310324) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 6125012664882062114830) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 115459861659686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738740763) (lf 963870386754863158) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9372026973210245202010) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 8781695092272004923406) (lf 8389369885) (lf 8389369885)) (node (lf 3358983) (lf 945866977925742642) (lf 3358983) (lf 3358983))) (node (node (lf 99517413531813) (lf 8043492068447412797464) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 141298384584742) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136905372803273) (lf 90170288537626) (lf 136905372803273) (lf 136905372803273)) (lf 3440961)) (node (node (lf 91277957943850287122169870) (lf 6862963501421172195358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 666609714020384780) (lf 1712209) (lf 1712209)) (node (lf 68727329169461) (lf 11006197796) (lf 68727329169461) (lf 68727329169461)) (lf 3309941)))) (node (node (node (node (lf 13490266257) (lf 3539325) (lf 13490266257) (lf 13490266257)) (node (lf 3288670225) (lf 8043699237328807100446) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 747674507313201164) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 9002920925262728740900) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14026940559) (lf 900812295390167080) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 9372062982216054931510) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 7453232281387094294542) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 130849266090026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1117002669690388552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 738668412871671822) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 9002749779680795328532) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 9076707919149887209540) (lf 3293467) (lf 3293467))) (node (node (lf 10920940896786848227366) (lf 9150296715071022415900) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1486246157188972619) (lf 1157552660737228868) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 137454927306954) (lf 1125984577425588250) (lf 137454927306954) (lf 137454927306954)) (lf 3457357))) (node (node (node (lf 42333143965709) (lf 900809545336029200) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171789875) (lf 9298140890235679752232) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158341) (lf 1071933684510507020) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 9224443983734231646244) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 117110136348821) (lf 1135001675037114412) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637210) (lf 9371927876426256826426) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909840411) (lf 1125977980355821582) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578889951) (lf 1107996566926999594) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10551816850933027127310) (lf 1117010366271782998) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1515681) (lf 1157515274120101908) (lf 1515681) (lf 1515681)) (node (lf 1777825) (lf 909808493555761172) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 127556905664586) (lf 3309861) (lf 3309861))) (node (node (lf 58827831877675) (lf 6863008536317934354460) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1157560358258262098) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374734) (lf 115459056353306) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3440987))) (node (node (node (lf 918828892453732493) (lf 734173611149213724) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846777897163456660) (lf 9150404811357684154414) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1098997070630109332) (lf 130851279847436) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641107641) (lf 107763280150566) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10330573028833030774804) (lf 837768497676632116) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 9372026965513663807564) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868826) (lf 8560199055398266290190) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105585) (lf 1099009158747635754) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 8855211853688846254096) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 1157540563290570778) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547813) (lf 134150351650836) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 130855977467986) (lf 3162419) (lf 3162419))) (node (node (lf 96768634421388) (lf 9371864809538799108124) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405666967695) (lf 639588115719241740) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464106941382832) (lf 7453232293481722200100) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3309929))) (node (node (node (lf 113810124955787) (lf 819744752982736926) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 9371864822732938641460) (lf 3825655861) (lf 3825655861)) (node (lf 1761491) (lf 8559982882616152113166) (lf 1761491) (lf 1761491)) (node (lf 140204713140459) (lf 127554489745446) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120407194837147) (lf 900822190994817082) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 9372063014101892137072) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 135249460641806) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 1126010965704917042) (lf 3440913) (lf 3440913))) (node (node (lf 810742502202319010) (lf 9372026936926361485336) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1646789) (lf 909818394999078950) (lf 1646789) (lf 1646789)) (node (lf 1117024664621449416) (lf 9224110711864247484442) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3547567)) (node (node (lf 131404458746023) (lf 6862999530218191224862) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465169) (lf 8559955859918876213260) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 1125990074983727140) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277175)))) (node (node (node (node (lf 13423149200) (lf 3441023) (lf 13423149200) (lf 13423149200)) (node (lf 11879702697) (lf 8855419026968287068190) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 909804095509184524) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511223) (lf 8781596025174830497828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14027202705) (lf 1080956280485314600) (lf 14027202705) (lf 14027202705)) (node (lf 33539064422427) (lf 9371846811632964010042) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 8781397854696597929998) (lf 14564384921) (lf 14564384921)) (node (lf 140754468946108) (lf 945863679390810154) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386186389) (lf 1117004868713644108) (lf 103914386186389) (lf 103914386186389)) (node (lf 1056825) (lf 78073983025166) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 7748380189865518874644) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 127556503011396) (lf 3473693) (lf 3473693))) (node (node (lf 11879653543) (lf 8043537106642709839900) (lf 11879653543) (lf 11879653543)) (node (lf 129206375243915) (lf 945866983227408458) (lf 129206375243915) (lf 129206375243915)) (node (lf 69826572574799) (lf 10335174682) (lf 69826572574799) (lf 69826572574799)) (lf 3539279))) (node (node (node (lf 95117487743115) (lf 1116982327450206224) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299827) (lf 9371729710346070769708) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 107761535320076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280234678) (lf 1044926379994726438) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 116560313385109) (lf 837765199141748782) (lf 116560313385109) (lf 116560313385109)) (node (lf 137451571470490) (lf 9372062984415078187066) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694811) (lf 1044913185855258638) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 1071972167417741354) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613844549646) (lf 1117024659922944112) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105505) (lf 1157532866306408468) (lf 2105505) (lf 2105505)) (node (lf 2900074) (lf 8560172037099036901396) (lf 2900074) (lf 2900074)) (node (lf 3424553) (lf 130855440597066) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966965354539) (lf 7600896313666168111132) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114362968260748) (lf 17248927854) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144045712696787118) (lf 8781695098869074690074) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3440993))) (node (node (node (lf 43432789811215) (lf 837759151358033948) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675319459988) (lf 9371783754641110941742) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426915254355) (lf 9003083041655174840332) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302006923448) (lf 9224254833649393369126) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1515673) (lf 954862087988478004) (lf 1515673) (lf 1515673)) (node (lf 16980091067) (lf 9372026966613175435342) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 9076707889463073259534) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 909834881834975282) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 8043618164838932889616) (lf 1319057) (lf 1319057)) (node (lf 14430101705) (lf 1157559254988521498) (lf 14430101705) (lf 14430101705)) (node (lf 66528037642313) (lf 9224470996535902896148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 134155988795496) (lf 3309875) (lf 3309875))) (node (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 131406606491851) (lf 7748272099076415275020) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662547) (lf 8781397866791225835556) (lf 16443662547) (lf 16443662547)) (lf 3408241))) (node (node (node (lf 927828394321764490) (lf 927831144039825438) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639449) (lf 9372062981116543303732) (lf 3825639449) (lf 3825639449)) (node (lf 16577716439) (lf 9224065669270903930894) (lf 16577716439) (lf 16577716439)) (node (lf 140204578791643) (lf 130853024677926) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 102815008776331) (lf 963872585778118714) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 88520619204628) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 9224443971639603740686) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 15570108466) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 6346391615862070296604) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 1157559255793827878) (lf 1908937) (lf 1908937)) (node (lf 1117024664621220008) (lf 91269800181786) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293509)) (node (node (lf 1071961176731410598) (lf 8043600158137004769310) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965257) (lf 6051225687487578062860) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 1044925280483164196) (lf 139104933028053) (lf 139104933028053)) (lf 3449251)))) (node (node (node (node (lf 10403029131) (lf 734172510832263184) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 9372026940224896368670) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 1071933684510441484) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923153974) (lf 127554355527716) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46731190542357) (lf 783720904101576748) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 8855364999165921312826) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 882783596853936142) (lf 16711885001) (lf 16711885001)) (node (lf 69827243728991) (lf 1098986069003108394) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 720662262378037388) (lf 1080977171206242382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564849) (lf 10805690382) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 945837291111530516) (lf 729121) (lf 729121)) (node (lf 3440927) (lf 9076870048736472842308) (lf 3440927) (lf 3440927))) (node (node (lf 11879653541) (lf 9297933718055750565916) (lf 11879653541) (lf 11879653541)) (node (lf 981897982156300426) (lf 17248632906) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438094895) (lf 7453367395972985421850) (lf 69826438094895) (lf 69826438094895)) (lf 3277139))) (node (node (node (lf 112711552835723) (lf 734173610880778264) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 111060070252556) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 909818389160411174) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905049) (lf 954858789453594670) (lf 14429905049) (lf 14429905049)) (node (lf 4094124077) (lf 9371927884122838220872) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 1125977980355887118) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 15570108458) (lf 2105473) (lf 2105473))) (node (node (lf 12819095695) (lf 1144050655733727352) (lf 12819095695) (lf 12819095695)) (node (lf 1459212463857270853) (lf 1157552657516003348) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990891) (lf 8781559987581718446100) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 9076870052035007725642) (lf 3195179) (lf 3195179))) (node (node (lf 33538124898341) (lf 8855274910680699322396) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556239) (lf 16778535034) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161131920359472) (lf 135250265948186) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539297))) (node (node (node (lf 43433863667727) (lf 954852741669879836) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508531) (lf 9150666020136072118318) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564384979) (lf 7453151216593801478158) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979451) (lf 8781559997477323096102) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 9298239994716249522262) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 8781596013080202592270) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 1071964470836232242) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1753294) (lf 17248321572) (lf 1753294) (lf 1753294)) (node (lf 1621361844068098120) (lf 7231862351899992031258) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506491) (lf 134156391448686) (lf 3506491) (lf 3506491))) (node (node (lf 61026049810471) (lf 9372026939125384740892) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966972559) (lf 9076437672385918910476) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 882795691481841700) (lf 2007157) (lf 2007157)) (lf 3506545))) (node (node (node (lf 1187857) (lf 1080953531370700830) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 9371846809433940754486) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 7453223274187839537166) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 9003083055948826001446) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 981886983952629915) (lf 1135009371618508858) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 137449759055994) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 9224065672569438814228) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 16375513138) (lf 3375385) (lf 3375385))) (node (node (lf 3691372583) (lf 6862900449926877265948) (lf 3691372583) (lf 3691372583)) (node (lf 15638077641) (lf 1318954) (lf 15638077641) (lf 15638077641)) (node (lf 7449960523) (lf 882790193923702810) (lf 7449960523) (lf 7449960523)) (lf 3457353)) (node (node (lf 1071961176664227982) (lf 7822257243650597011486) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448521) (lf 84671790792716) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 7453367401470543560740) (lf 139104664461525) (lf 139104664461525)) (lf 3187075))))) (node (node (node (node (node (lf 17582833678) (lf 3416479) (lf 17582833678) (lf 17582833678)) (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 7748371178268217606156) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 7748542328248197529636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10035389090458612408334) (lf 810740302842593320) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622761) (lf 9150666024534118629430) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9224110705267177717774) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 115454224252970) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 963880282359513160) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 1157559254048997388) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 7748371182666264117268) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 111063828348996) (lf 3522841) (lf 3522841))) (node (node (lf 100067236438178) (lf 7895918118056491204636) (lf 100067236438178) (lf 100067236438178)) (node (lf 1486237360290627659) (lf 2105394) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846282987) (lf 1071941381091835930) (lf 16846282987) (lf 16846282987)) (lf 3260747))) (node (node (node (lf 909811796654784651) (lf 810737552788455440) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 32439284441139) (lf 9371783751342576058408) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 909804095509250060) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 137449960325156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99516339658901) (lf 918828892922937388) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550600218) (lf 8855419042361449857082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 1071934784022069262) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186097745982) (lf 13556596778) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696870927) (lf 1117009266760155220) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 1157562552718147598) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 1107966880112787476) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 8781596046065551425610) (lf 3195173) (lf 3195173))) (node (node (lf 8560118009301034123428) (lf 6862999529118679597084) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 17248698450) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507191861423) (lf 9224254827052323602458) (lf 132507191861423) (lf 132507191861423)) (lf 3359063))) (node (node (node (lf 918820095555379338) (lf 918823944382414872) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103915996881045) (lf 6863008546213539004462) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 8781596011980690964492) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955257345633878072) (lf 7453367402570055188518) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117659959279768) (lf 1135002774548742190) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107765) (lf 9371900864724097204300) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 9076680867865308987406) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 16375513130) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 9371648630159615164432) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 1107974028952256532) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 127553281785876) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 127557442535506) (lf 3391789) (lf 3391789))) (node (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 5682236762817187397644) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 747687700915863588) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309923))) (node (node (node (lf 113810124972175) (lf 774708756708950046) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 8043618184630142189620) (lf 16577388711) (lf 16577388711)) (node (lf 14967038163) (lf 693632410759413774) (lf 14967038163) (lf 14967038163)) (node (lf 67627146502203) (lf 8781596026274342125606) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1270064576834273307) (lf 1080963977066709046) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 9298276025712291807322) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 9003056021156922195982) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 13556596786) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 9371765728147973521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 91262820859937) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 8781388854094412939290) (lf 136905372803241) (lf 136905372803241)) (lf 3473729)) (node (node (lf 91277957943850287122137102) (lf 8043555122140730982430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 7231790286609372577804) (lf 5436465229) (lf 5436465229)) (node (lf 1675407239156768852) (lf 1071946878649974820) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3342709)))) (node (node (node (node (lf 13490266265) (lf 3359103) (lf 13490266265) (lf 13490266265)) (node (lf 7583703081) (lf 8043708244528061857822) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 7748380185467472363532) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 9076707901557701165092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114910844559503) (lf 918826693899681832) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 9372080996614564446262) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 7748380186566983991310) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227422780) (lf 134148203626538) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280076) (lf 1135017068199903304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 1157516373229092878) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 9224110708565712601108) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 9224281871739832057924) (lf 3375389) (lf 3375389))) (node (node (lf 10920940896786848227364) (lf 9297870667660967264284) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 120410416455883) (lf 13154656324) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 882790193923768346) (lf 1957999) (lf 1957999)) (lf 3490125))) (node (node (node (lf 42334217707533) (lf 918823943845543952) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171806259) (lf 9371927866530652176424) (lf 168229171806259) (lf 168229171806259)) (node (lf 46734814781461) (lf 1098955282677383180) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 882796790993469478) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 98966516727957) (lf 1144008874291871788) (lf 98966516727957) (lf 98966516727957)) (node (lf 137451705696443) (lf 9298239979323086733370) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195803) (lf 882783596854001678) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578824415) (lf 1126010965704917034) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10551960966121102983182) (lf 1144031964036055126) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105529) (lf 88520618557460) (lf 2105529) (lf 2105529)) (node (lf 2105553) (lf 9932521492) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 8781695125257353756746) (lf 3326245) (lf 3326245))) (node (node (lf 1342104577880981547) (lf 9371765730346996776988) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 112713566560397) (lf 17248878696) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374702) (lf 9002956948562189631514) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3318163))) (node (node (node (lf 1171471) (lf 774708756574732316) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 9371765740242601426990) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098995421161226388) (lf 134149814779916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445854497302812360920) (lf 8781532975879558823974) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1261056277933719577) (lf 900818892459933748) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107381) (lf 9298276018015710412876) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331803290) (lf 111060204470286) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3187075) (lf 1108016358136594474) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 9371720687753653223440) (lf 1319071) (lf 1319071)) (node (lf 125358017413317) (lf 1157552657918656538) (lf 125358017413317) (lf 125358017413317)) (node (lf 15369543845) (lf 137448886583316) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 134154512400466) (lf 3195187) (lf 3195187))) (node (node (lf 103365905588364) (lf 8043708243428550230044) (lf 103365905588364) (lf 103365905588364)) (node (lf 14966972619) (lf 639588116256112652) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011328954544) (lf 7748380198661611896868) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3211631))) (node (node (node (lf 113811198697611) (lf 837759151492251678) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655833) (lf 9150539922645040398388) (lf 3825655833) (lf 3825655833)) (node (lf 16577650899) (lf 84671925010446) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140411) (lf 8781695105466144456742) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102814874558603) (lf 918836589504331834) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 9372081028500401651824) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 137448483930126) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 14093533234) (lf 3457297) (lf 3457297))) (node (node (lf 1026915284316102818) (lf 9372062965723380514840) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1712329) (lf 909818392851595302) (lf 1712329) (lf 1712329)) (node (lf 1117024664621449384) (lf 747682203894595610) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3178821)) (node (node (lf 131403384938639) (lf 7822230222052832739358) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 81373255860236) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 882795691481907236) (lf 139104664576213) (lf 139104664576213)) (lf 3309943)))) (node (node (node (node (lf 13423149208) (lf 3473791) (lf 13423149208) (lf 13423149208)) (node (lf 11879702673) (lf 9150566932148176764958) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 945832893065019404) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 9002956954059747770404) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850316) (lf 1116985077504344104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 8043699252721969889338) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 9002758783581515202574) (lf 14564368585) (lf 14564368585)) (node (lf 140754468896956) (lf 1044942872669356074) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 103914386186381) (lf 1135019267223158860) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 909815644944941070) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 91269397528596) (lf 761937) (lf 761937)) (node (lf 3490077) (lf 130855037943876) (lf 3490077) (lf 3490077))) (node (node (lf 12416524455) (lf 6862963500321660567580) (lf 12416524455) (lf 12416524455)) (node (lf 129207314800843) (lf 1044946175029739594) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 1071941381091901466) (lf 69826572574767) (lf 69826572574767)) (lf 3162451))) (node (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140480991253) (lf 9371765739143089799212) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 8781532961585907662860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 11140415526) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417877) (lf 900815593925050414) (lf 116560313417877) (lf 116560313417877)) (node (lf 137451705688218) (lf 9372080998813587701818) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072629275) (lf 9529868302) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099733975230) (lf 1098993765584617514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579279) (lf 1135039058432458864) (lf 10671579279) (lf 10671579279)) (node (lf 9445588753034933305504) (lf 909815645347594260) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 134153975529546) (lf 3457321) (lf 3457321))) (node (node (lf 1342130966965370923) (lf 7822257242551085383708) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 112713499443340) (lf 17248977012) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 9224416956638909235226) (lf 1974385) (lf 1974385)) (lf 3473761))) (node (node (node (lf 43433863553039) (lf 900809546141335580) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002857885867424645268) (lf 9150512897748741242926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907539) (lf 5682263785514463297550) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854496202495295672) (lf 7748542329347709157414) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1777817) (lf 981883685752750132) (lf 1777817) (lf 1777817)) (node (lf 12685058221) (lf 9372081009808703979598) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 9224281842053018107918) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 945863679390810162) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 9371864802941729341456) (lf 1351843) (lf 1351843)) (node (lf 14362984648) (lf 1157552658589745188) (lf 14362984648) (lf 14362984648)) (node (lf 66528037642281) (lf 6125057707475405668378) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 9003083092232709718120) (lf 3326259) (lf 3326259))) (node (node (lf 26941189349415) (lf 9150566931048665137180) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439694991) (lf 78074720927756) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 9076545771971115532324) (lf 16846348531) (lf 16846348531)) (lf 3441009))) (node (node (node (lf 927837190414786698) (lf 954852741804097566) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 9372080995515052818484) (lf 8120639541) (lf 8120639541)) (node (lf 2023639) (lf 6125057700878335901710) (lf 2023639) (lf 2023639)) (node (lf 140204578660539) (lf 134151559610406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120407194820747) (lf 981886984287633466) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 141302814277665) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 6051225691885624573972) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 1071984262045827122) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 6420178592157042720796) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 17247387690) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 8781397861293667696666) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342661)) (node (node (lf 1071953480082833550) (lf 7379535385880762466334) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436416017) (lf 693631311247785996) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 11006263332) (lf 139104933028021) (lf 139104933028021)) (lf 3473785)))) (node (node (node (node (lf 13624254603) (lf 734173610343907344) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 9372080983420424912926) (lf 16174686381) (lf 16174686381)) (node (lf 133055269994707) (lf 1098955282677317644) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684412239320891446) (lf 8781695104366632828964) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949035) (lf 9371873833230728282170) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 909805195020812302) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227999) (lf 1107993268392067114) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846764701413228692) (lf 1117005968225271886) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564833) (lf 17248141326) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1044916484390076436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473695) (lf 9224444001326417690692) (lf 3473695) (lf 3473695))) (node (node (lf 12416524453) (lf 9371720694350722990108) (lf 12416524453) (lf 12416524453)) (node (lf 1053955576194228362) (lf 1071967769371164705) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13503584176538449985582) (lf 7748515301152875118618) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293523))) (node (node (node (lf 95118293082253) (lf 783715955561054232) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 9298140892434703007788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 8781559983183671934988) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943320) (lf 945847186716246054) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905055) (lf 963865988708352046) (lf 14429905055) (lf 14429905055)) (node (lf 4094124061) (lf 9372026963314640552008) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 7453367389375915655182) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 1071984262045827114) (lf 1056895) (lf 1056895))) (node (node (lf 14966579343) (lf 1144052854756982908) (lf 14966579343) (lf 14966579343)) (node (lf 178125984563269) (lf 10805739540) (lf 178125984563269) (lf 178125984563269)) (node (lf 1925283) (lf 9002920916466635718676) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 9224444004624952574026) (lf 3244331) (lf 3244331))) (node (node (lf 24741897609229) (lf 9150422815860589019164) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 17249026170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 137449289236506) (lf 132507192074449) (lf 132507192074449)) (lf 3162467))) (node (node (node (lf 87420906365067) (lf 981874339434151964) (lf 87420906365067) (lf 87420906365067)) (node (lf 65425170161715) (lf 9372026949020989390894) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384979) (lf 81373390077966) (lf 14564384979) (lf 14564384979)) (node (lf 68727732002907) (lf 9002920926362240368678) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 32437673631771) (lf 1144013272338382900) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 9372026971011221946454) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 9076743918260092289038) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1098986069003108402) (lf 3482023) (lf 3482023))) (node (node (lf 160531650773029) (lf 6862891440528599253016) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 1098968479837356068) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 7453223280784909303834) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3350935) (lf 137454926381166) (lf 3350935) (lf 3350935))) (node (node (lf 34637770743823) (lf 9372080982320913285148) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040714383) (lf 9224011624975863758860) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 909817289648717860) (lf 68727597867093) (lf 68727597867093)) (lf 3539313))) (node (node (node (lf 26939175854093) (lf 1116982328389730334) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 9371864823832450269238) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 7748371179367729233934) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 9224443984833743274022) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 981886983818403978) (lf 1144016570873266234) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 1157503178955145228) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 738671705568083988) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 16778215474) (lf 3408153) (lf 3408153))) (node (node (lf 1324087980348211239) (lf 7379409283991684235292) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 2105386) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 909811792090578970) (lf 7449960491) (lf 7449960491)) (lf 3490121)) (node (node (lf 1450033) (lf 7896044219945569435678) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 8781343810401557757964) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461493) (lf 7748515306650433257508) (lf 139104664461493) (lf 139104664461493)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x288636686cb135f15142b649538a960d4a1a3c01f000503c636386cd15121b2c54690510aae2884826904f001e00344b38953029612341fc80f114fe4154363833306522c1401781cf146d03c636386cd15121b2c54690510aae28840068953001e259c827904d11d614bc19a832920ae0ee41da8345068e2c140788a37005626bc0909059804a000a078c6c70d9a2a243658a8d0aae288436483330652074c07881650c1d415e36386cd15120fe43658a8d091a052c82ac02920a7022437686dd0e02033a828c375175d413e13d827d1442003c4b3504d841e0844510800d12a5412e10883f9011141260a580d0a08f08441fc85bca08b0b1c34850438fe241064038804a07f10d480287f0a07b1b2c366856ea0771cb43bac7af0ee940e62b68bb281e31b243638a8f0d962a3454185df0d9a2a242aa8a7d0aae28840078ff5016a03c2383c6e30e0d2d265a48639167940de38886db0dfe034281ac33f206714d43b78bc18ffa1efa5c0d01905652bee5bf8b05037e2d72078c6c706520cd409189af160e2d1408280f116a9293e06980c081e31b1c4758335065203c409189af00062c1c36388eb0a5e0cd41998329149e008404b818512a6064401581c9146d03c606e86c70d922a3c57d86bd013203c44d78a8589ca0b340868a7b8e2e1b84405869081e31b243638a8f11d60ccc190800301de293c01080f114f62a140c3866303f22f042c38680949f2dd43638333064200845c08b2503e6076c527503196fe2ed40ee8b729f3f0ea47cf502f8042000a4cec6c70a1614ca07ac2fd01ea050a4cbc99705820af44ce4997932e0b2c4e0502d8d8611fc274851ea057402c3b25029864214940a140ef81de000a813c01d0091401e28f9007086d408e28f90230d49409628f8fe32047203c3d8502182a20b4c17c8336a03f404c2654f6786560c6c7b3501d8a9205c280dc213039d406600e80028b9f1b3420485cea02f1b342e750158ec60c5a7b9c5351ee606ca809c41d083e176c2675003a0060c5a808c01d0089403e2eb862c92df1afc361896ea01b1b8c3de500b8dba1fca804c51f0e22201c3d950078f66401640387a28f731b843dc851e8f1f1eec3c750038ec2203e408880e9c37386c2598e10a003201c3ac4fff8f361c263f587089ffb0a847414ffb8a8e0d427fcc447049d3fde2b586569feb086c16b816503913fce2c583b09fe3175c2a14fef82ca0b5c1274b6596c62d9419b4fed85f20ab27f5c7d30e813fa62c28d209fcf3e6c0da4fe58e7e1e6a354c6bf09e61aa23adc8110eb53f8e35f86a89fc31b04272831702221d8c7efc8070e213f7636285bb062e1f643ed87669fb7201c3ea4fd98fd620027ebc54d0a851e9e40887a69fab092c0b94fcb8f8214d2589c1dd03c62c4a3a2c3bb1f451b6636c87449f4b16147cbc38d1f3606da399c6d90e652dde23680c88cf319e42c386cd0d8e16b419086790b0e1b24363832916ee0ab43404b778cf20f4419086790b0e1b2436385250652132c2ed8b769ed7161c3c2c6cd0d8e16b239fc7eb0f0919e636486c71ed619e439f868097173f2c5c3473f86520c8415646d38e7e057c3698728971310b4543472f8db21cba526c57f1f0519e633c8f9709463dac0ba833306422e9c0fa8b8b149a2e225c5c6c90d8e0ca41908b77855a19f2526cf6902ea1b2c363832f0642175c5c5826916ee14d40ee87c5149a1b543ce8fa508313f4e2168fd1882e3f3e1a18fcd9f1a1e5a7e2c7fd0de92eb608280e69757114c20c4ba98bc2177c5bcc22d169b3f1c20b4b198f5e1e7a540ca810a692a2e2f28a878a6a105c540c7c5148f1f4c3ce46799f2e14942658fc50ba6175c33c8a8b169a2eac5d68261175205d4190832f04d20ccc54083d303f62c640f18b79053a291a540cbad04c205d4190832f04d20d64540863906ea2e8a540c6cd0d961b1c5468a870b2a2a02545cbb71f9605d4190832f04d22ed42518a8b0daa1f147b4853495171b2c36487530f3a08ac5458416949b1b2c363857f03ba14d45278a4d0f8a184c36a879d08313f2e1308bba9f8b3e5c29284cb09463dac36586c90d8e19f41498fc504b209843178bba9f9310641178fc78f3e1ebc3aa4fc5974e08bc3aa86d70f3e1064229835d07a6001458f4f979ed61b2436385db1f2e19f27e1c2611f5314d47d4822e9517178c2f28a8a9f8304140524fbf84c208ba7dec7c50a693eee11c8faf1f73058c3a68fb78ffa1c927dacbb71f673ebc7d8cfa90a693ebe11c822c9f5b3dc43c24fab8a6a08b47d4c7c51f4f1f4c3a94f759eea06d27d2c6170c3229827d1cf8707193e863c4838c9f2f0a4c7cb8bb49f3f0e2c7cecf8f067d3e6e3a187898f5e1e227cccf8707153e5e7b48f7716fd3e562bf8f769f0f3dfc3c24f6b8d921b1c29e858b1f0e19fc5ce85250996128c2bc8b5316fe3e4c1c687890dae1d0c7b5829d170d3e4e1dd8f9188da0d727c7c7831f1b1ff43b74f8b8d961b1c235862c9f130d141d84f8785262dfc5da85791eed3dae5bf8f6b17693e1600d80029f0714d47b981b69f031fac39f4f7f8da63df63e185349ef714f47bcc46d08453dde7b58f758a6a3dce39f8f718fd61f0a398c7ff0e613dbe0ee8f6d8afe06da7b5c1dd036d3da62bf8b7e9ecf05640f94f6587ea083c2ac85ba9ec70ccc1978181034d) (q (ReplayFast.packedGroup 6 0x1b5c3db46df8cce1ec236bc6df0ddd199e408871881ef03dc001438381a625c20b5c6670a7205ac1c186d588da107a368c0d1153204421c1c6670a7614e429b816b0d921b2c2bb82310d8e2e9c5c383830c5a18bc229825904561d5436b879f0832128c33d8ac7177d0e0e5c38ab91776034c05880030cbe114c1c18259045618843a786cf8ffe1fa21c1c335030e030403583828ccf05ac36486cb0aee092c11886cd0d8e181429e85410ba2174c55c8bbb177e2d7406980b100062b3432f83550b5a2ed42bd85350f7e1f0436786d10e4a1fa40b08189030a114c12c86208cbf0cd41ae80c300da0e0e075902882d7183c0b5838302cd17ce0c88a2a8707056421f842517222e9c5c3838312d62ebc81c8bbb01a6000c36a85d30be62efc0578acd06be0d043b786cf0e9a1e5c3df8415082e14d422986670cbe288411746d5a0722eec36686cb0d921b1c80086070a862d7411885790a6a1efc3e286cf0daa1c943b7879d02c20d042ac8aeca0731b2c36486c70ba218b4317860708a609641188fdb882a3f1c1154383887e10943018ba7066a0ca400180d3015e2b341af83410ede1b3c3cb87bf082a105c29a84530706030c5ce80eb003e0482566c52f066a0ccc1ac80130066018c04b460f959a3f6c3078ab8a0031b2c364824b0a9a181a7fcc01d20513f6e36586c7065e0c8413485d108ee18b2568c0d301892b362e88ab895931b2c364853b0a82181a563c4b509622d4c5ce802507412ae65c38bbb065e0c8482f4a6d8ab628c2515c1570a9a05c2514c5571451288636586c90d8e2bc430b8ae092a702b4302416b888e254a0b3c1670d961b1c56886c915a60cbc194816b049e416c5db416b94420624515816a9443059c5ae816b0d8e1b2c56886c915a629b456385df176e15dc4a98a2104622e441af8a3d067d29b65c3816716ba05ac36386cb15a21b24569842514da2e441a18a7d0ede08c42f082370d9e2edc5a0874d0f2e1514303843f0ba2174c5d38bbb177e105420b86170cc608ba536cb8702ce2d7436586c715a21b245698ab914da178411b8bb7088e2d0255cc32f06523fe41264a8386f60d3a53ec343147b40ec0b04a2b8a8a40f24b5c6cd0d96066c2b7495782ce1b1c199832903a62bec51e41c38dc61bca0b5c16714fe059c36386cb15a21b345668a3d175e15542ab8ab91456003457d86cd0d8e2b344ab83f90d922b4c51e8af90596082c0b386bd005201245648089003e00743758a830db6201434541678d8e24643658ad10d9a2b340b38a2b0aae05ac0b78549175d05ae36586c715a21b3456681671456155c5d786cb038605ac36681670add070e36586c715a21b3456681671456155c48c86c915a629b40b885e10a9a15245d9416794fa00a40ad86c70d962b443648ad30d9a2b3435e896b157212241fa8555038628f40b2816714da0d3c2f082c704ee191c3f886db0eb2090404c9039139b1b2c364852b0c0e15dc2ea844a8387082c16581c30b7a3f6c3a3496b94fa00a40ad86c70d922b4c3668acd001a255c0a6821107f2022437586db0e8e25ac5368165147a0b2c0e1496b8d8e003c4b5800d12ae1b2c56886c915a617843638a7d12320cd419490010132026c4e6905da032047a800c6cb0d8e2b4424682770d922b4c163814d02b6400253ec15b0d961b1c56886c915a61b345668335065241742aa8557157228ac006895714fa0534831816514da0b1c8338123139a09dc007896b091a026c800c0d10482400437f50678d961b1c56882770d922b4c16386cd159a155c51585551572026412087590db61bfc007896b20cb1234068506394fa1b1c3658ad10d9a2b3482e85551572155c515800d12ae246419a8329147a2c145db802b0a9a27347ea812294fb1b1c3658ad10d9a2b3482e85551572155c515800d12ae1b245698335065217842ef8a6d158e059451e8a7d139a02b409150618a921b3436581930add417e5b9826904c203c282ec6cb175e152436681a10add416e2f08a6c8f3b1d4c3ce822b0c2e105282bd033068541563df8534a0a311fc3234fad8a6a3eb41c4504d867e2d8681d815e95931b2c3638ad10d922b4c19783290bba17842ef8a6d158e095c04c80ad015627344b5814909ca0b34088848d04fa40da54cc711100e1bfa546c6df0fb12a2601a80029507196436386c915a6149419483210566133c54c8663159129fe1998329039529f608181b9005629960268b04946f1b34365856f001e15b24d7c6cd0d962ecc5b08967834215d2307c6cb0d8e18ba304c64706ca1fdc3ed877c8aef183c29c860881e31b3436586c70d7a14ac5448a8d01e229f41fa84890aaa2a0c4d78a7f12ce052c13e8577146e082c2de87d70dba1c043bd80d120a20d922bbc6c70d9a2a243658a8d01e229f42aa86c9151e0ccc194904d0bc229945d781cb0d9a1b2c0b581650aed414619c904f8132114253fc9af176e29fc4d78a8301e21b1c3658a8d0d922a3c475852b06660cbc19485e114ca02ac22882570a9e000c1a7803d039d29fe4d78a830d8e1b3454486cb151a03c453e85550d922a3c475852b065e0ca45d78bb70bc22994055845104ae151c0d0816e935f1b3436580f1135e29fa541c6c90d8e2a3c3658a8d1506177c826c0f114fe28845db4a7f8d8e1b3454480f114fa1b2c5468555175d) (ReplayFast.packedGroup 6 0xa8414f8b4a81ef02ac36686c712721b2c576852f066a0ccc3ce85751606041400a8b4f205e025a066c0810132056c03f86db100a1d1c36486c70d9a2bbc16684e50d7a05a40b28191148603d406685dd0d21033636686c7127214ac228834f019a000a07ac6c90d8e1b3457782cd015614bc19a8333012e256401582091602070456a8afe819b02ac2978023076902060ad807f0db61d6438886c90d8e1b3457782cd09ca052405589390d962bb4297833506660ca419087c5021a03740668a730102256404b800300be0ab45858a1c81031b34363807d0056020452140cd8bc209dc120408182ca005203fc6c70d9a05243658aed0dfe01fc4b6848d04fa033a03fc7f101561b1c36586cd15da1af40668adf08fe01fc4ac812f01a600240058a310aea09ec5818b3d0c8a0414040407f8d8e1b2c3668aed019a2b7c03f8a730be603d413d80f7146103d636386cd00fe29cc0668adf0ec6052436486c70d9a2bbc16686bd0be60c5c3d980f700fa1b1c3668939002a000c36386cb0d9a2bb423f86c915de13940a480ab0d7a03d450e84f50a3e0fcc4ab836d072503d636686c70a4a0cd405c80f105ca0bb45588a5f00d603d207bc3350d8e1b2c3668aed08fe1ecc37586c915de13940a489390d7a003c55f83f70a3e40b404384f515ca013c50e80f72051033636386cd0ec61b2457782cd02921b2c57686bd017602f450e80f104e20bbc18b80d30d8e1b3403f8a730e36052405586cb15da14bc19a8333019a17cc4ac8009012e04bc2ba804f167a2c0c082812c8be702ac36686c7041a08245188ff51485033636686c70016003c4ac820d146101fe38d86ff0d8e1b340a480ab0d962bb42978335066603344b6807f0a2211fc56f80bb017a287407882ef026a013c04b89590d8e1b343658aed00fe122455f847f15be1bfc066896d04ee1d8c3648aef059a052435e80bb017a287407882ef062e08340078a3080ff1b1c36686cb15da1bfc066896d04ee1b2457785e104621fc43758149015624e435e86470dba028456c800300fe04bc4ac8b49160e17cc0444b4981561b3436383f307ee255c55f8345072517ce05586cd0d8e0ccc1948321041a08241018a311486297c0078abf03920fdc2f98083009e07ca097c00900161e7203fc3350d8e1b343658aed0dfe03344b686dd04ee1b2457785e10d7a1fc432187630e360b340a480ab0a5e0ccc082808115be02ec05e8a1d01e20bbc0968317009e01fc5a440818f661c6c36486c70d9a2bbc272814901561b2c57686bd0a5e0cd4199861701e202e450e84f50a3e04bc02780811693025c4ac46dd8d8e1b2c3668aed0dfe03344b680d31681033613b8149091a026c06640ab8d921b1c3668aef0d962bb401480ab12da052c246827d0dba29cc804833506522d247f7811e96931b1c36689391692000a7f7c6c70d9a24e480c4b498d921b1c3668aef0d962bb436e8a730bc200ec0b58bb69617037c5584a2996922d123b2c7030e6f1f6c39b46dd94521b1c3668a31015624e4197832900221d9436e824d0a9a2a240b746d182961b423b2c6c70d9a28a4518832f0652094436ec0990d8e1b347fc8a1d0d962bb4055896d04fa12340a589390d922bbc35e8329064203340018701003a1b74156876515620b041748317041a081c4ac8035148528a636386cd1ff2287458586cb15da02ac4b6827d091a052c3648aef0d7a0cbc81d809914523fbc52182cb019a030438081810dba297c3b282f304020c5a514d03b02d6026436386cb0d9a2bb4055896d04fa12340a589390d922bbc06680030dfe00ec36d89dd016213942238a28a0772c2c19783290322093281bc6cb0d9210ec2ea8604a0571fd4380500993ba139404d90370f893fe636386cd164e24e40014b558eca0c5a593c33500363fe2585c6cd0d8e24e40018b0b16fe2b545b94b0b8d921b1c3668aef0a4a0ca4190801b003a007c58786790566133c5938ab10cc62b9256ac6cd0d8e0ccc190804f03b607cc52f4ac7a0560c5a54cc34508a11e960a580d101121b9e38087f50dd91b8656c80ad14e502ae01486cd0d8e24e43648aef0d962bb4297833500061b8400d801d003e2a6404c902913ba28740a484e50f8a1c4c36e87a501562d5458580f102d602f41d88adf0672111c23f843715b102ae36486c70d9a2bbc3658aed0bbe178456c80ab14e51b8601486cd0d8e24e419a83290642000c00d801d003e2a6481489dd143a2b1c5aa80f1017a2b7c27a8ad50d921b1c3668aef059a13940a486bd06520c84087870f0e2e1b9c3708719101604c434682e90cb20acc5584b558d921b1c3668aef059a13940a486bd0a4a0bbc5aa810f0e1e1c5c37386e10e32202c098868d09de19642678ae496ab1b1c366832906422b52585c6c70d9a0cd48148a1d06520c845aa8ad581be0ab45584ac78d8e1b343648aef0d962bb419783290bba17841288a7295331b2436386cd15de1b2c57683350652007401d811f02d602a456c85df176d29b6804810e87271b34363852f066a0ccc19483b30726008c012839115ca025c090902915aa25644ee8a1d00aa03845854a298a5e1c443e28029077128863dd870492d7008c00147e984ce18ba3e2c2cd02211f062f090448f7f09dc323479d8d9a1b1c3ce855514d91e7636686c714522afa3b7c51f010a))) (q (q (ReplayFast.packedGroup 6 0x121604c845115b50e560fd8a6287271b243638ad700fe298c2cc86c90d8e2b5c3668a630b66015c59041c98fba02ae3dd86f0809b08441fc8084807b02ac2a9804d007a177436486c70d962bc436686bd066a0ca40e484850246277c301897104fa123432387f30fea1bb41ca814900fe1b2436383330652256c008821107f206841c946038156013451b44858156013436486c7090a28dc4b84485805202ac2a985dd0d921b1c3658af100fe1af40a5827d091a191c3f987f50dda1214825895a890b1b2c05581c9009a1b341cac00d0add05ae365816a8727022401581d3148908fe36386c912e224fc19a852b0652406408f89df013a2b6c225846d00062c9c06141c98d9602ac026816b8d9a15b2055c329007a0cd40558123023e007430740ab8d8e1b244ef81490d962bc403f816b04fa12340e485550aae2b04519800d0156256c014821107f2414a0e4c6c90d8e1b2c578816b091a09f411f89de82d70e5436486c713be052401e85dd0d962bc403f86bd12e20724005800f0156256c519802904220fe42ab827b011205ac378846d0f762b843fc9050839300f436386c9072a07244ef804d0bba1b2c578807f0d7a2b041fa8555091205ac2ea8605084a0e4c519820f04f6191c3f987f50fae16f21c9cb3d0d8e1b244b88a77127e0024001895b090a2d3c1c9801f164e006c0518b9916f6287c58d86f50b0a038402a87fd0f060e32242c6c90d8e00745818ff5005629120b5c6c90d8e14ac225816b15b50e5636386c913be052401e85dd0d962bc403f86bd06721c8c1b68ac107ea15542448b3d17460e541b2830d062609c413d827d0ef21dfc3bd8a8f146625c440887bb0fea002438c87f90dda256c05e80b90c7e02245708a1f020a115c098423f8292177435e86470ff21eec38280ce83931b2436389df009a00f42ee86cb15e201fc35e823104ee273419c81c912e20e5411f8ac0872b0fd42aa84890c1108fe026803d139a1b2436585770d8e277c1a2800b001e2b4c4ad8a2b005a29fc53241c9807a026c5a0404d8d921b1c2a6804d14fe2912026c6c70d9208fc01e893f066a0ca482e823f0a9a15140dc854b0a5e01341d8801f008a1b2436389df0392180c53b803d0d962bc403f8395158215545ab8b3d02ba026c519800912e10e562a685450d921b1c3658af100fe00340e48a330c06155c53b815d16ad01360dc86c90d8e1b2c578807f009a2ebc2aa855715820034519423f8a9600f436486c7066a0ca41ca8747024629145698b050062277a0e4c5390daa15142a5803d0d921b1c3658af100fe14ac2258adb02d615542ab8ac11466003c006897112b6084403f83f90d921b1c3658af104fa121401e893f066a0ca405580290f4a027482e89de82d72cf45c6842f174500f611f803d02d614bc0e484470771072601e86cb0d920ccc1948577049607223acc5d10db715142a1403d82d600f4307c6c90d8e24fc001423f82d602ac01485dd0eb2183c00f803b006e08fc3ce86da8f4715347ea479d82d61b34365852f0a8a15b41b583b08db72ebc36486c70d962bc40b5807f0a5e1554560836d076108fe2ee807f0d8e1e744cf894704160b2c0a683f9047e201436d86eb01111e7604c85dd0d7a1e160a482cd0f09183e30780028f0b139453d87c48c1f0564307475981321b2436386bd01ba00740898003127e218c0a48a8481571b2c36480ab0eb205ac3a3854b088e18142a080028eb302ac3ac476388da030a3acc003065e0ca40ab824d15911d1e29783b88e47152c81b47178ba240e421286048e23055c00146e390161eec38b46e18ba2150a36ec36d002d1a462a58542825f04bc4ed89c301ca2642097c12f1412038455645f386da0d3a1cac333065215340e9439396062d3c0828b3c84830d141dc410d8baa3de207bc6e30e4502ae07b8329066a02ac09080230a5e0ed40b3812d00c62e74582835907520db45c840f786520cd405581210a5e0ccc04b80f7021a04b41c883950f0a0ccc19081f90a5e0cd404b86c716fe2c1458f8bb503c225444d2802b146904362978333066a025c19481210d8e0ed40b3816b04822c14086894684832d4c5828105168108fe36486c713be1af429286910d16135c32c84cf13b507061b6801482d301fc36586c7156a155c513412f81c6037c50d40f786660ca40e740ab8a5e0cd41998329004a008404b80ab024603dc096c1670d8e0ccc1948b05039e04344a38031129d0436016802f133d03de012852f076903d61b68350815714bc1da816a81030db4009407f865202ac19a86c70d9a01fc4ee8123010205ac09089390a5e000c01283b481032edc19480ab066a1b1c366807f13ba048c3648aef0d962bb42ef85e10dc101fe36386cd01560ca4199807f03a62bec521407f810201fc36d87a30d921b1c3668aef09ca02ac49c86cb15da14bc199832901ea0ee419c83450a9e2b642ef8485086e02744b6800f039e05ba07ac16701562c1405586cd0d8e0ccc19480310259020603f86db100a1b2436386cd15de0b3427286cb15da1af40408ad90bbe1a42066c54f06a102060ad807f0db620143ac87470d921b1c3668aef059a139405589390d962bb435e83330652020407b8191019a29cc2f082770d1a08fc001810d004203d4096c1cf1485043632c86c70d9a0ca419082b11562) (ReplayFast.packedGroup 6 0x1d4c0da476b862e147c806876a8ec31d8418b49c3862e1db43b54801845e06dc3a9cfeb0ea51fae00d808b00911f0e1ef835c8f3f06cc0bc815e8e0314d47d487c70f861ebc3f5879f10021c0420c49af8b02160c75347d18afe3b2a39dc0210e7507f629a8f710fa107de0fb831d03f926962be8b9c8b3f15ec2cf499f84b208ba4c8c72502bd25c62bd8bb492db128c1498fc892cf18e430f495b94921b2c3638a590c2a295a3f6c7d30fd9200e3e9880292b3131c33c4957898e19ea392c53517821c924a8c6cb0d8e01fc5748557145d253e25a8aac928f1b34364807f15c619745534805894610623f9c57b0d3619aa3f8c4b71f451f662c084b707191f5e251866b8cd63dfc40047cf896a1df23e4c3bb0f8b07542d947bf826e03223cec5971f051e0631e86cd0d8e2a742cb8a9e8eff09647d4477d95021062377c5830ddd1de62c18f828ecb003403a47478cba196c7cb459f8d36167a39dc13700f51c663ff87ce8e0b1f2429a47018c3219aa379cb8b16e51bc6332866300791bbe1518f828dbf16147d646d183b63dca32fcb5305462efa31fca390cba28fa31ec59d0b3201fa31dc05500ae27aa307c4b70c1316047cc40d18292027413c80d08bdf17bc2fe85428c07087404b45bb8a021aea06cc0d9016914662018532890b1b142dd43b38816025a1d5c6c9051617dc329412382a2048a1cac2cd0d1d0e4e2a38a828707124428283fd0a650d8e19d83ef07550cd60a383e700ba08fe28f86df026905ae0a6802d09c60442096c149059200ac088403d825a00f400d860e825b14bc096816b076600f4011860e82d700f436486c7127e0cd4199832915a6073c5228b050062277c8178120825b04b41bd812d0a8e05aa096c60f007a013c36486c70d962bc403f83350652006c010812113be052411f85550aae2b04519800d0c12003c4ad897107f209f424680870dde1f6c38180d1013a2b6c1a2812c847f2e0c01e86c90d8e0ca41908021055a2d3c5bd829d156d07ee5b08340807b08fc1ba823f03f600f436486c70d962bc403f852b065e0ca41b18257072a29dc2ab8a3306da003c368845112e2027c56d4363847e1b2436386cb15e201fc1b18557146601fc0fd8333065e0db436386c9001a256c04c8609090a1b2c578800f12e2123413e86bd029a034438287bb0fba16e42c781a7007a24fc194832100060e0c7b18393049e0d5432f80ae870707e40c34363813208fc36486c707061b2436386cb15e212341b684850d921b1c3658af104fa2bdc03f86bd01a2182438287bb0fba16f211fc1fb0d921b1c3658af100fe2b041fa855509120d8c3be87db0e0608fc57b8395013214644b8827d01a1146636386c903f601fc3658af11582155411f80d3072b00f45d98b570d921b1c19783290c7d08fe03f86c90d8e2b041fa86cb15e212242aa83630efe1eec3fc81fb007a1b3435e832f065215b42a3823f04ae180c3df8a76847f1b2c366856d0a8e1b24363835b007a24fc295846d0892034c0588acd000507ee11f809902b61b2436386cb15e201fc28c860903f600340058a3312e2155c13d818f029612343b280d083f714641b684850c1208fc04c803d0d921b1c3658af100fe1af4199832112b605341ca85571466003c0c8897103f62dd413e848d01a22c9438287bb0fba1bcc2dc41fb8d8e1b2428c86cb15e201fc1ca85571466003c4b8819112b605341b684850c1208fc04c86bd06660c8431e863b01a21c1438087bb0fea1f7437680870b72163c0fd8a6303c62dca1cac6c70d92256c0a6851906da1214304823f0132056c3658af100fe1af41ca858f0b761f643ef87db0eda1c0c39d818f1466003c4b8827d20c9063e13d818e872b14641ba823f072a06440698010872b2ec458d86c90d8e0ccc190839516e1146636486c70d962bc403f86bd06660c8456083f50aaa12241b1877f0f761f743788b1b0a32256c00a8211032216ec5b886f38b1e0e560f183948a331bc436486c7158224fc19a852f0666025c37a86f30a311bd6236835a8a3301fc36486c70d962bc42aa803d0a562e342248adb0d921b1c49f833b0a322b4a378c6cd0d96259a11fc15b007a1b2436386cb15e224fc03f83350a5e0ccc11f895b012e1bc45608555135e1bd4379c54f0a320d3a378c03d0d921b1c3658af100fe0db41ba800d0dea28cc2ab8bb2847f00f436486c70d962bc403f83350a560ca411f812313be1bc41b6837508a21bd456d8bb3168a2c1c0508557005629dc519816514891bc636486c700fe0fe43658af10d7a2b042aa848906c61dfc3dd87dd208d08fe03f83f90422053436486c70d962bc401480890de61db43c0823f158215542448362847f00f436486c70d962bc403f852b06da0dd42288adb0de21bd45d985571466003c11f46f58d921b1c3658af1007a14ac2288adb065e0ca42f1825114ed1bc65a28b35145210b459c86d58bb23e2a368c03d0d921b1c1978329168a095c5968a7704722cc228cc0370005145e04e84df0da1121601e86c90d8e1b2c578807f066a14bc29583330a32145c1fc83f112b62b4c04b800d0016010c0208029146625c452289df04f60b24368809d090918fe59e8257047a29da304c07f0d921b1c1078211146600344ad4603807a1b2436386cb15e214ac197832904ae114453b85e315b5)) (q (ReplayFast.packedGroup 6 0x2a4a54ac6c90d8e2a4455e865d15752a4e54a865b1525422e36686c706660c840fa81f307b216b2844c6390c35421e2bd8534a10b15fc0d950838d9a1b1c1e885aca1030d7c5b2507f885a1f8283ec3a91f5941ee4648595118518f67c0873f036e18f41c646d38da606d252dc6c9128e165c52d8a50a0f341043b45033884a3e86819834094b7165c52d4b0f9f421d0a3f1c7890fc5297614f8fa894af2974365852f0a4a0f8c5878a56a0ef12c420c477d89621df283ac61d0fda3ef2839c6f103693ec67d8822a94b7197452d507188ee0d725b2c47706b52c4e0068358961f0ccc197832906422c4c5878b64a0df3f2c3db8560a0db02fc03c4b0f83c207745874f7383ba3dca54ec1bf153941ae25182930cfd298632d8fa294bb18f436686cb0d8e29742ca8a60a0d31e4c40b4991837e2642833c5ab0d75419610b9019012d0c4e0a687b30f621b5c815808706264122831c0970442005a82fc2dd039d06660cc8184a0bb08642e5505b83ee07e410a8184a0a70c1c0a1455f8c72157a828c30120970a0c134504783aa2a7a822c1d503521dfa590c29d164140f6346904120292d2e12c8b4aa07709640c2477f8efe061a5b0c4c516c13dfe2628f7ea07314340a15037834215240b7502d84c205fa814c2610455407610f85caa01b034c05a500987fe0d627fdd0030d4d3fe622983569fef12cc7be85350e7e2c645424ff58ffa1f027f7c45306b93fae2d8822500ed1ffe3ff87430eaa289a7f0c54903420dd42b84fd7882a0d7c229835a933f267c0c34fd588a618827ceca3f07193e2e2368f9106b60ff47c54f8f83aa06da7c5c35b16c20dc45bd4f7f88da2d827b8c3c9165916ee341867d060a16ea7b2c2d50d2d3d8e142865297632ec402347e38be60db41d287e297830e941a64bb3853a3efa5d8c2dd03952e8e2ad861e97330db437a45b78c7216da5c6c35f0fc52e2e04d9048970715c42b6828f0ca52dee25f853296eb152c1a74b718876107a5b0c5db084529ee1dd8a7a96af09143054a299452200219ec4150f361e5c39f8f8d0712290c19e4b4f8b0e2cc25a5c23104552d2620285ca968b0ffc2e54577846215da5a0c19b03052cf62c38690900b201433f4b3981f605442994b3588621052598c5d30db50dee1bd8ffa965b0d9c1ac468186d60d6233fc6810a7a19fa593c1e103652c961d285f2964309844004b1f86ea0d6258dc721062d1d76390875c96170dd41ad4b078f261eca581c36b06b52c0621287e095ff124c3294af781a6005a577c23904552bb614180c295cb0db41ad47ff96321e2425989dd082e0e9421287fe95c30db41ac4adfa05e0f8a56dc2590312061256cc6390bd51f863f0853495af06440c24ad59efa3ef47c08fa7144d2b4e0c8816e959b12cc7cc42ab85520aaa564c23b04550aae15583368d5f1abc2d64ac18bd61ed43a64abf832205b255bc19103052ac61ff8ab08fc71f8c1ac4ab18446405a54fc259030d2a767be8f810366075482a8fb703062a3e0c4815e950b1f041c687fd88a61ff2541c4b306b20d6c1dd8453071a3f943e04a7f83de060a53dc35906be0cfa53bc3df06b129ce16f869694cb08dc51a4a63886208ec7ed4a5f84b2061c0c281d5031228e252cc4b30f820a743cd8fc914933e04522c259036e07540c34a4386be28fe1dd835894731b4c0d94a378e5a1d0c5184a359f7208aa519cf9d071128c60af8a2f836628ae0c48a2983aa060a348c5d30d21289e14e822d036a08c450fc1b902e528762c387d2943710b420a433585e60cd2504c0d3016120463dc8818900f0d7c1ac45b78c36157434c85b70b591ffe2a783528ffb0eec1ae47f582ae40623f1c3bb07111f8658c84148fb73f3c20a47d382ae174c7eb47cb87123e3c19e47c789660a741c6822f0eae1e2a3e0c4b308311eee2dc8a8d0f651ebe0a48fe08a2f121c28b40d1890e03421b1c4db06c50e5636083948edb1b0c3e0475f8d963fda323c6c30c8d191636186448c831b0c320410f8292043a088c14902211a9635f86a48d4f1afc35346a18d7e1a82351c6bf0d45020e0a680828c871b0c321468b8d821a2a044c14d011102160a680848b7b1b142de40cf8296033a346c6c10d191a3e360868e8b731b142dc474b8eda1d2a390c7bb0e411d5e3af87568df71d7c37d470d8f5e1c3237cc7af0df11e4e3ed87928f1b1f6c3c647498fb61d223d4c7f50f511dee3fa877a8f57201c3d540079022001a3dec7d30fc51c2e3e9870a8def1f4c37b47b78ffe1f2a3dac7fd0fc114d63e385348a3f1ef428f47b38f6e147a3d8c7b50a3d1da63d9851e8ecf1ec428f43178ed20c5a372c767062d001e37280068263051c0984133828e04ca043c14d010d04d60a381348fa315ec3e845bb8d8e16ea301c1550c050ece0aa83b293bf055c80e404d829a013208fc151023d025e0aa8096823b054408e411b82a2046a090c1510241173636685cc8b971b342e545c98d9a17222e3c6cd0b8d27762c2838a93b71b147b2418382b2060a34bc6c90d2d195e3658656830b05640c2418782b2061a35dc6c70d75195636586548ca71b2c32946518d961942327c6cb0c9d05be0ab816e82e3055c0b8416d82ae05b20b9c15702e5050e0a781428d731b1c35c46b78d8e1ada35ac6c70d691a5636486948e6b1fd439a49cd845e) (ReplayFast.packedGroup 6 0x256c2eb8ba712b218b42298b8702ce2edc29a87e1085a1f8c5c84169a0621c8a006c6cb0d9a01fc00683750ad900360068b7e82cf01fc36586c90e2d00365d7800d094605a403f80ef0cb2059c1d383f506da2a4a1d3c52f076a01fc2f94167801a2e742c086cd0d9214bc1d8845714c2059c32d8acb1efa3eb47c0873f0b2a0e9c5da4457975e00342518169173a12dc53643f586520c845c041698cb20ccc19783290642055c0ac82af034e05a2006cb9d0b021964292800d09923df439f8456801b2e742c08f99175e19645ce860914c201fc077869d02d22a54297800d0762197c0ab9019155a2e744cd83f4955b1b1c4cd8aac8cbf298432c86c706660ca40e590270cbe0fd45564609959e18245ce4acf80fe2c921fac5811efa0fd47ec86688e8b114c3a2835c94970a8c0db495b80fe175c4a640f18d9a09844ad80f10b2a292a55ec47704d12aee55580df13b11af614f880080ff01fc35e8b9c8f930a7c7c146bd96fe14dc36386cd0d7a16b41dd85390b5e07547cb8bbf0d8e14dc36686bd0b5a0eec2d781d516fe2abc3e48b530a764062557c4b705463e92536d01916a51f2629b86cd0d8e1af42d781d50b5a0eec29c87c91f2e2dfa3e4ca6d177e2dfc57d87c90d7929b62a78a61177e1b1c29b86cd0d7a16b41dd8aba94c32e441d48b0494af14ec8174a41976a2efc51fc69b17752696259841692b326945da4947a0161ec23f4c80706811bc60ea818320611af65da86f1177e01fc4d286bd1ef91bc65da87e90de22eec03f8b9d0a72251c3f98951970e0a7c5bf4947894612c42118ba68fd32ed403f8b9d128e12c43f4494780fe26947de8453148e10643f4c46d174d1bc603f8b9d134a14e436586c70c5a18bc36a845304b22e9c378877d177d1e7621683408de32e9c29c85370d921b1c33d867d09460a4c3ce46bd80fe2e744d285390a6e1b24363867b0cfa128c149863d16fd115e7c9838c870b3e9c11542b39f0e0e1203fc07f0a6e420c5da407f8a7214dc36586c90d8e0acc5df867b12b22dcc3f4895105662efc4a386c70d9214e429b867b0cfa0a4c7b48ba717762d4c2518fbd148e106403f861908ab3ea45c3407f807a01fc2518af90d7a3df47de8709148e106420b845308aa115c26e835d071e059c1f8876901ce186e8208394856725445d38a3f16a60acc5bf45778b1e25c436586c90d363f2c3828fbd007a1b3c3ab8a470c36106420a85df0de210945db8577045928fe01289578a76000a4a3c5390a6e1b2436389568f3b3f245c342b38afe0374363852506520c8432c84b5054613341598aad0f3a251a51dc1e11f05266e1518b5292a33e44236853b0a72108c1cc800286c307543e28b7e81df0d840778bbe929b161c2d9880582b2150a077c35f173a0d641dd8b7f01de07543e2c5850d921b1c38285350db21e240db906b07191c8e36486c70e0a3ef436c8a47036e41ac20c40ef973a03bc1af8b7f0b0a0d6c22986c90d8e061c12c8b8708da2e9c7d48fbd0526291c40240ef81de2dcc33c86cb06660c842d981f5176a40c4462902f14ad16ce36686c70b0e1f142d640ef86c20d7c36486c70aaa156c2d984a301de2efc33f855306520c8415687230a5e14941ac8adf0f8b1b34363833306420f7c2c381f30b5d1e3e36c81b681df03bc1af85530aaa156c391835906c21b34363852f0a4a1e3c00987c501160f8c2d78587177d1f16199852f012e018c001478f81de0d7c2a985550ab61c8c1ac85b309460d84297801300d2419451f40ef86be0d6c3c787c5030a00241948333039616cc25185530aaa156c391848906c214bc51f80dd12a203bc80883b515f601fc27686cd0d921af4520894d133628ec26b814d07ee0b340168a6c92a31b243638950947f0ca436486c706420ab44a8c67f177d1f161af80bd06b51e3e3c78191017a06123c7c191002d1c8e3668333065e055c0ac81a7112916ce5ce835f16fe161429a87891f39163609880f70a3d0d861b086cd0d9216342d98ae30de22abc32c869d86520c8415745b38d921b2c36683610b1a2bac03f86590a4a13242d98bbb0c72184c5db8add0baa254430245b38a4a1b54264458d973a0d8403f8b7f07eb196c32e85810d9a1b1c53087051efa0eec36c863d036e1f145da4361973a0d7c2aa83610b0214d43c485810cb20ca41908a3f14c20e3425182af15790e9e2c086cd0d8e0e244ee83bb0de23e3c2d943618aaa2e7457383610daa2eea1b0c35f0aaa2e74839802915ce163410586cb0d921b1c578858107ea14bc34e869b1f7a16e43de87dd06c22b3c1d883510e4610942f38bb686c31e3c57c86bd06c6179c5db872317220d841d387b8a0e71b2c364852f076a2c1456783a9069e2e422c6c6cb0d9224ec3638af115ce16345dd869b20e62ed22c6c6590bb2150c839858c95cf196436586c90a4a2e9c26484b115cd41ce5bf87c98b021c147be86d90e7e41cc36686c703661f241c6416582ca072a7cbc5850d921b1c33d867d09460a4c7cb508f834e0052846c23d02c128b67e68414944b161440049518a4a106c2644169944a05a43788950944b1b3436586c9145a1bc432d8aaf1566155c5124a2d8d92251c5748557145a19745114ae98d961b24573865d155107f60fe859e957b1b2c3638ae90de22ad255dc5811f592a4e37886c90d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae67dc822c956b08dc7d54763829e054c3b149dd93ba16147f34ab3a09240ac5aa4ab189f60bdc0994aad859a1a3251ec40114792a8e143827f03092a5e25a84188c07008409b812301f1074600880170816180a0e6c1cd064a074254ac0170022124420580fe952708441fc84848dcf09f424680cf0dce021a547c05305e604d2545c27d0c8529b625a8416838f125c247835a838b07140e380ac94d710b4531c4151f9a0d02530c3050a0e18ac35d4a5d80460f4c1cf45cf8b9e402480b4a5b881a005252ac265030d294e185850f0285290634a860c947f15343704a3d842e01a404b47c586121f1250fc67f0d0a174c34b4a0d860a1ada4f3c5ad13cb16d410c9016819b094c28280cd1393123c07f499f86b20d743bcc4fd0ef1266e1d4833e92eb14248294971a0f21a324adc19f02e1256620485cc929f06444a7495183de061a4a7c16f05ae05c24a6c47701891ffe1fd83e28fc718bc31a84930cad1f5e28586b88f8b142c83347bf851a03023d1c4ff0a0a108a3c0c40d0eff08942e54779892209523afc36901fd1c8e28683e307fa02fc1ad47178a1a143c2da471584360b44056471188660d02379c15502a6064400846e388921e8c22546d58812171a365c50501fd1b262c18a5c8d8f1aac31646338b5e16d455881828be3189c7b145d18926195228ec5150a36147432e82eb2079168623785d9083d15de147875e821f1394018810f0dc61a3a29ec20b0b7114ce28383050c561ada295c491093e0312292c5a10b95146680b85cb07071a542c3833796621a5a08cc119015d0cce1c98450865f128432b43298be20b6c2a185870d290c8629d856e801b00347c542b7801a2ce215ac00d16f50aae00682aa84ab003428c4253801a0e0a0d8c00d204103fe0068532815b003419b407f856a0c6415b403d84aa0c8c129400d807a2d740068b8706422ed47b48b7f00fe3ef47be8fa91f4e3e0412c822d015a08c450f81b0807b00345c38321176a3da401e80ff0ba63ed2006cb8716fe00f400686c90d8e0a4c14e867f098e2d4a190c03d001a162c84140ff801a00f42c586c90d8e0ca4190867b0cfa131c156403d801a0ccc29e9083176a0ccc01e85d1177e25c4382875717760ca419082af065e1bcc5df86cb0d8e2dfc5c3829f0aee08bc30b8ab4807b0ca419082af007902b60ea8187206100f65df8951176e1b2c363832f156a00f4379840f177e25c4006852b0bbe178436a8aa314d6009422680ad0fae03fa197c6f3177e25c419986cb0d920ca41908a410ba20abc5bf8b87176e0a7c3198b7f177e0ccc5208b87053e1bcc2e88bb706520c84157840f12e200343658525065e196c5d48ae9099a2a2c0128a690e22093a319cab30d961b1c7d4870504b21d5c319822d08a6178c3f046f386662efc3798ba70bb228fc5da46f386661bcc2ec8ba68de71bcc5d3803d06662efc36586c7065e0ca419085d5055e2dfc5c38bb715720a7c8308ab5049e178453546f3975e0ca419082af06662efc36586c7174e17545bf8b87176e2eec14f863915691bc655d8a188d9b03844e04333801a01fc36686c7066616242d7854302b2422a36acb53177e1b1c2928ba7099a253a199c333176a2dfc5df832906422e1c157829f0f022dfc5df8b870d3b0a7c3bc4333976a2efc5bf858306520c845c382af053e0ccc34e81d50efd1a761dd869c872f0e5c529469d96fe2efc14f85830d961b1c0db88010e7a096438c862f0b3e2eea1cbca550cb62942199cbb5001a01fc36486c706660c840fa903114aa22d4529865b0a860e5c52d4679853e3eaa32fca3d068118f61e983a28c13128c5d545b388622a1a2b0c4fb05ee408a297c2f70d4d115e21687da88ab09642298a6286c3272450680df152d05a626280fa82cf25d44f380e313c903c6045801281df1b5c38a400d82ce00345df807f01de2e9c2ed894d12b203c403f85db16fe253436486c716e640c433c84c50cfe2e1c3798293100103c65c38b9d00fe00345df80ef174e176c5bf894d176a256407884a3098a2d4c14e863d1f263e943a881d5133d03c603f800d177e03bc5d385db02b23dec2a140ef970e2dfc0068bbf06c225640778b5d20aa3edc0b480f10e461bc48228a8e86c300345df8b9d0d9a1b1c7b5858707760d820b4c00d177e16cc0068bbf01e225640b48b7e81e3114c1ae83bb001a2efc5ce86cd0d8e03c42c3836186c216ba078c16708a60d740068bbf0a5e1494197832107c603c45b9867904d21efa078cb7f173a25640068bbf1efa1cfc229835d07761b2436387c5071a075425181870cfe0964149845481df055c2078167177600345df8b9d00fe1b2c364852b06422e1c0778bb70ba6287430290010c0e2564212844b04622dfc3ff8b5301e210543d08757205208ac5b98259030e40bc82d40f18a5e14942298adf06b903be0b38bbb001a2efc5ce80ef08a60d741ad83bb06be03c48308baf0c722dfc2c287c51f9607543db818307eb06242b040f188a60d740b3800d177e14bc292832f06422dcc13486790f7e16cc1f140ef970e059c5dd800d177e14bc2928333065e0c840778b7304d219e438880210b6640c40fa83e301e22ed2077c16717762e7403f9061175e03bc31c83a71f9616145bf43a78f6e1b3c2b08adb0c3d059e0068bbf173a01fc36586c70daa) (ReplayFast.packedGroup 6 0x163c2d385a51416283c0978a1f07ee13dc34a86a70cba204242fc68d14311f7e14b80df029e217c4f8863f028a198c15f8b552056270c40683270fbe1a5c30087fb1421217e0a2829701be198c15f8b5520562e2c31f47fb813a41223efc29701be020c0a7865d072a28622b4c531066215a480b479587ee1d66824868b820a0222331c14f0d8a1b0c50a8bb5142d0a5e31f8155029e05140a8832702a626244a282e9052e276434b86630bee17d44d580b313a20aec13a809f090e2bd43448995176a27541088ab28d1308345594663864e054414b89d90d2a1a5c2e9814f13120ba442f863f0a620cc44eb827d091a198c80b89d50d1219b434582bb135617fc2a1468b82a205544a283f90422123413e86c30bba149c0a2831f13861fec3ef8a8b0c221aec2c785b88d1305440aa8945066214c414b89d90c7e275c13e848d0cc6405c4ea82110d860c9c34a86970ba6053c4c482e901060514342812f0af2162c27d8b7d052a270c40d86a70b2a3e8c5cd466382a2275c36183270d2a1a5c2ee814f13120ba40aa894510be051429883310aa62d3c2a286470b961fec4ea821113860af415d8999135605942b743618a4e0c7c336875916e50a5e0a7815113120ba40aa89450c7e14c434382c1052e275c331867f06c2154c3448209040608444cc89a313aa169480e46898d0e19fc246827d0d8205440aa8945029e26242938145063e270c3fd87950fbe191430886bb0b1e25947ee89d50b46273c27c805507810d86343827d091a198c33f86c102a205544a28527028a14c4198831f202e275410883f913861fec1b086451fba18442c786ba86c320340a883310a62405c4ea86870106053c2aa89c50d161a3c31c85df09c22ee44e883610bae0d147f986828cc7020c5de42978d0e020c14b84af8cfe2ef214bc6870a5a149c196831f052e1aec35b86530b0e174c3414297829e054c25740838a4e053c18f81530cb2020c35b8297095f189431180c689531ec4189c7a908b10a5e04183270cb21a540a78151052e0c4c07280e30cc6263a189c6590a4e0c7c35b86110d7205540a88963062612a44af80e112860fe41f689bd0b4626d2254c7f7091a09f419386590d2a1b3436084af095205540a281510a620cc41cb87b90aa61fe480b86430d121dac4b080e1128608444de496182aa053c4a4821114050c4e32c87f70a4e0c7c35c858f0d6e18444b0831292c7053c0a88a0501c226fa366c14f02a21b324b0c15502a2257c07082f3128626841fc85a51379257e0aa814f12920fe41f68a030b4627ea3fbc14f02a2054c4af80e112c50c4e1878311095e12a40a7814502a214c4198848d072e1ee42a987dd202e16e450180e113790a5e32c8527063e020c35c858f064e1a540aa814f028a14c419881530626405c4b0829714022554555896915522a9c36082cd04fa123410883f90fee070c38389c3024e0a6e026810520910a5e0aa814f028a0a5c14d863f01be285c50c894b154a28524b0c155028a05440a989bb13b2275c4a2896113aa0a5c14d8aa58d8209f410883f913861fde3ef85b886271964293831f01061adc30886b9064e1a542a987f7062525962c7815502a2251454983ed13aa168c4e747f785462df232ec0df09ca286231fc14f02a2054c4b280df12c10e5e361827d091a251c32243138b1e05540a7814502a2054c5008955155626ec4b48aa90d82139413e848d0c8a1fdc3fc8a8d15262a9c2d18a9b09f20fb43dc4083864e196434a8155029e05140a885310662054c09786bf0cba2e745008955155626ec4b484fb09ca2ebc552820904220834101863f154e288c1cb901d202e159c2b485a715522a4454d848d07ee01543d983130dae04140414aa582a226ec19386590d2a2aac27282cd029e280427d82f702a625a40aa89550d7e05142988331176e0c5c4e1881b1fc618445dd8aa7202e2a94554856515220fdc245876a954b05444dd83270cb21a5455584e5029e280427d815312d205544aa86bf028a184c2468aa50f720fdc1f68a9106aa2a6a5ddc14513861f7c0a9896902aa2554296832d07f22a4c3b58553091a19545544bb7829e280427d82f702a625a40aa89550d7e14b4196814504f209bc13e8275144629e45548a67176a2a9c1fc8bb70caa2d74308862715423f8c552847b10212ede2a9856b090a2a443ee848b0f712ed629883310ace405a5d7c3270cb21a540a78151025e19745ce89bb15560b3450084fb05ee05544aa86bf0a620cc42c785cb154e165c10883f9072e054c4b4815512aa053c500814506620c7c0fa81f9009e2ea453c8181144609e45d5c0870dcb1b5c3724ba984de2e9e58d81348de311dc13380c68cbb053c0a886650cba1bc25cec14f02a2196c366c6cd140d2e460ee8b20970f071c07f4b8186b20d741af845314c52dfe5bf8d0d085e380a5bfc42d0862340a5bdc1bf02bd2dce35b8b4f0d752d7614585fb0cad110622080fe96a70d6c1fe835c85af0b5c1264b3987420fec1d14b2587fe1732582c0e304592bee28786b695f310b456c4af18afe14d2575c42f082d2ba621c845f08392b9e2c483a28ebb06fc7e081630def1bdc39542a785d20a9c3ae813295c714c41d8815502a2011a56fc32d029e0c7c0a980c1157a030a56ec6ab0b592b3e0c48572959705540a783d300e9)) (q (ReplayFast.packedGroup 6 0x1bb405587350fba063424281750b1e165c0fa89e88257053c0aa894902a225f42988029005a09044fc41278a620cc40934129829e05544a4853106620fe41fb8a0313ee049e2b29016820b03440a7815100f225f426c81450f72147c405870701a2053c0a8807912fa13643fb8083064e04142ee8697072a1b32082c14f02a225f41938aad140e1a5c2fa85f713fa27b413a87fa80f303443fb8155029e05140a8832702a60384277894300f204bc35f8105137a0fe409386950d2e287c2ee858b0252258c2fa85f7136e269c05984d3090e027c3b48b37200a12cc21a4129864e049c34a8079143e162c29b86970bba05540a880d101c2250c08289bd07f2053c09786bf09de1fdc298827d091a04ac0b28555136204a40a880d101c204144de84ef029e01e409786bf02aa250c1fc8327024e1a5450f87f7091a2df42bc8083028a1ee440c870502161b642cb81b682cb05145cb8647094e251a095c63702aa05444a189bd07f2051429885530ada191c3fc87b90253135426989b31f1226da093c079010612ba083c3270b0e287a082c15100f203440708855010614c419885cb202e0424257407982aa054406880e11286053c2988331020a26f42e587df0b46268403c8053163904160a880d101c221540a78153020a041c0948962820f05540a880e1128626841fc86c509de1fdc0a2848d020e1d9c3338a8e820f054419384d71382049c34a4105820a0344070852702a20c7c08386bb0d721844095896302ca135c4e081278cda049a0b2c0d10fee123413e815502a203844a183f904221b1408284ef028a0c9c19883970ed61ee42ab87f91326190c2ee86970d9a265c1638165134d04ae0a880e110aa053c0a981298a4a074c063410782aa0544070894307f21b1442a84ef0fee05142d485ab136a0154093810712c6074c4dc8481047d041e2468106824f054442a832709ae134c4e089b70bde1a5a083c15502a2250c1fc82110d8a051428f81c3010d04160aa815101a203844a188550fee053c18782f7024e0bcc177812f134226b43ef8525137a258c1fc86e681a3053c0a881051402041c55380d105ee0bcc09787df14a103460a881051376053c50088f70a620cc40838aa70b96405c0848abb059a13942c7815312d20344554848d04fa06040aa895501060514094812f09f61a9c40c881b0f72270c1f682031536169c52841298a620cc42e5815512aa053c50081450fbe168c5288a9b040613e41f6876a821713ec2974109864e0e0a083c153020a25a40688aa9091a09f40c08151137605544aa814f1402051410883f902520424083810b0f4904a60a9896902aa25540a78a01024e1b9a084c12907f208443b58317021228848244129842204ac09483170156288414d40d18302041447b815312d205444dd815512aa053c50080830a5a0cb40a28327058a034413c826f04ea288c53c8a67176a1494553812f07f213ec14b86970ca615dc55d8611152213942458560852f054c4b481511376053c50081450bba17ec2fb8aa11576137c24389708303041447b814f1402020c0a883270a620cc436286bf0d822bf4553812f157619b419b901681a3041418682c50302054c4b481511376053c5008083028a0c9c18b9015144241041728a2301a22a8414b8697157613941ca42e5820a0c34162818101060b92186c8f7029e28040a882f705de04bc2928a78858b054408289bb029e280419382c5059a299c3128aba85cb054c4b48151137605544aa814f140214b40a28317202a288482082bf152215dc14b8aa1090e1fea15fca210156122c3ca42978bba17d455d84e50d1906060aa8955041a08445118bb5154d04160418155029e05140a8863f052e037c15f894b10f60414288851b0a2a121c240848b091a28445098a0b142e06040e9812f05ca0c344e1820d0422278c2b48a14861b14b40a7827904ea278c4f885fb0aed0b96296832d029e206c40686a50c22194c2ee85f510bd074e2968527065a0c7c311865516e6194a0c0c14f10f6054417282eb13ea14940974105829e0a5c06f887b02aa252c15f863f01060cb40a28151064e06044f1820d04f20c3409783ab142a1b141fc863b05ca27d42928a170aae04143d280890132026c37689f120161cd4323818f0bba056c12b410584f208340a78151064e0cc4014802b020a059c82481d30e06056c39b818e8c7709e410683170d1202ac34543ab82aa053c4a581450a620cc42e585a30fbe283c03c89eb07da18ec1738af317550c3631f827902aa053c06f894b041a0afc0a2853106621afc175868913860c5c082881b0156022428983f90d4e28542c785ca8303053c14b80df10f605544a5863f010605140a883270cc60604186826f04fa09d44fa8a1713e22ed450a83f90a4a04bc1d586110c4e284c27986a510321ee432e86258bee1a5a1d5c14f02a2037c43d8525025e05544a583f9057e14b41968145075619547b1865d143219fc2a985dd17861a34404880b151a1ee434f8a928a4b14b4293832d063e189432a8b731ec5060614b80df029e020c0a8852505ce0b9417589eb13ea04bc0c08811128a0cb418f8268928b1aac5de481186620c7c0fa47df8a620cc42d285ca8a4b0a5c06f866302aa053c4a58083028a0544193853106621f7c101821113d6285429285cb0ad2) (ReplayFast.packedGroup 6 0x12742bb424185220cba11fc4930be107f6200809683a714a41fe834f069a152c22641c387f202140e48126831f099c0c3418d842607ca0c0c32b064a09320b3d049086e401437f41658c720e9a0a2c57f1ee504be2bd81fc82571764235842282530f645734127842216e2084c21107f21eea083c69b0c4101e60a7815101fa01e45a840ef81de0222082c5450c9215b2068c5450c9215ba055c4b11f31020e13a851680f314b41968155029e05140a8832702a6020c068807901ca038c4ae8941020a262c362821107f20424055858f024e04bc08382eb0d2a1a9c4c78813102e203c26b82c120822a343b3868d090a12342ee85530cae2632093c0ab0b1e04240a880d100f203940aa814f01c62504082898b07f21b144268145064e049c0948a930fba1ee426b84d3131e261434a86970cda17ba094c0d100f2039407180ab021205440a781051316020c4a28553024e05440aa814f12820fe410886c502a62574296832d0caa263413e855512fe05440aa814f1282054c4ae81450a62033c381902b0dae1ec404484d509a600a44c08241130902ae041832701561a5c257815101a201e4072814f01c60c9c34b898f0582135c0848155128204144c583f90d8a020c0a281270ed24104347412782a2053c0a9895d109a1204246898703a62632055c10902a2034403c80e502aa053c0718941020a262c1fc82110d8a054c4ae884d010605142ee80ab131e135c160868d10161ee42438481091a26144c3898d0bf6074c4bc812f04ea1472055c10902a2034403c80e502aa053c0718941020a262c1fc82110d8a054c4ae884d028a0c9c34a85d3015617dc30085ff131a26142a1827d091a134c33687b9025e0bac18b829516f902ae193869502120544068807901ca05540a780e3128204144c582110d8a054c4ae8083028a14c4198831f12f20aec13a8127025e287c175858b062e270c055881b0d4e165c4bb81f9009e013401483b5039e26040178166824f05440a78979064e1a540a9895d109a19b42f789850166027c59f410981a201e40728151029e038c0a9895d109a149c193831f09d213b425684ab130e04bc08486bb0d7218ac314818d12f6162c2a186830d2e17f42ff898512f202cc04f8227165d04260a880d100f2038c072814f109a0c9c08482c10576263c4bc86970bfe0ca2084c07901a20394071814f02a213b409784eb130616ac4bb82e70b1e054c4ae884d09d2261c0e9898d04fa05544a0810513160fe410881451fba15541aa897e820b034403c80e301ca053c0a885310662172c08284ed09d604bc2d18982820b034403c80e501c604a4082814f02a2213429883310b96405c084898f0582135c360855302aa054c04181450f72147c3d8880b0e721c1c3bd868d024e25fc1b28339025626345da8018825717740a7815302a22574296827d0bbe41248278984824f1774094814f02a2213429883310b96405c084898f0aa605544a0815312ba0cb419381270ad226344b9827d0bc208340c789792092056c04c82568253053c0a9815112ba122c246897f024e2632082c079029e034407280e302a2213429883310b96405c084898f05821b042c781551282054c4ae8083028a144c1f683f7130625fc09485a7024e04bc4bb898d05d6080c13e8ffa80f303440418155029e05140a883270a620cc43fb807912fa25244378181020a258c13e812b0a260fe41f68a0313f6172c09485a70a32163c09789e90d9a0bd410182cd1ff504ae06887f7020a258c246827d0302053c0a8807912fa13640aa8949010605142988331025604bc27687b90a3e20640b285cb0b1e1a9c187823e82cb03443fb810512c612340a2814f02a201e44be84d9030204ac09784ed053504ae06887f7020a258c246827d0302053c0a8807912fa13640aa8949028a14c419881650a3e04ac2e582788257060406887f7020a258c246814f02a201e44be84d9028a059428f870703861ee43fc827d10de05544a4853106620a5c4fd82bf202e1f7c2a9810913d2191c366820300ae177c3ca808513fa04ac4fb42bf829e01e40c080d10fee04144b1848d02a225f426c814502ca0a6e28f827d02aa09e44a44297830203443fb810512c612340a7815100f225f426c814502ca147c13e8155129204a413cc961047f1c1c0e1875882cb03440828963029e054403c897d09b21fdc27484ad095613ac4ff89fb0252280c0b2823f029e0d541e889f70aaa2e5a11fc48d029e21bc0a8897d0a4e0c9c18f86bb0d721844314818d0b161a0c2a186970bfe17742fe89ed151627f404d903e831b11ac5ca416580f2053c06884eb13f604a44b084e913fe1fdc0828963091a09f40aa894902a225f4293831f0aa6059435d86110c8a1fe415f835513ed05962a98079029e280c068815112fa136443781551292020c2c7810915261b3430d87d4825314c419885a30b9504160c0814f00f221bc06881510252059408284e909da27fc0e9812e8303053c03c886f01060544193853106621b1435f86c115fa280c0978a07202e0d8434b4165829e01e4437815112fa03443fb852d065a121c240848b13fa27fc4fb81d3025e049c4b0812b02ca195432b8b5d0c4e17d44f689f30d9a0b1c04d827505e21eba0b2c12712c2053c501812902aa2524198831f0aa615ac4f082790112))) (q (q (ReplayFast.packedGroup 6 0xea46094ad3854229b47e38fbe9597132c03c4a49853e3df452486c8958f08dc115875714092aee58c8aea9567112c306497792ee028a556caad1d46160475d4aad8b0616147954aab9d5e15ec75449af954e26bc7654aa98b0215f47af4aa78b06161479c4aa585423b2a550c42d13750cf61d4833c95370ea40df89dc8ecf10b43b34a9184721f3a3bec237140a1cbc3ab894702f608aa3a2c4b10e8a1df2545c00519b529f60028cee872b05f40db42b1863e0c9c158839494f312cc731438384760e0a4a2c29f128929a6563864294cf00146584a5f8a0e1ae21c2c385128d1f3e2bb87048c130f4c7f787ce873b18241ce49b787a60d723f6c9b70c59041632481050ae6088c5a241079f7a1fb408347378de61cda52cc7091ef929467f1813501ef03dc40d4a459e7a0f7c66a4a438c9218b251cc29d1eed253e0028cca8e6f253c55b819115a606140b8821306021cda51bc3df163d28be14f8d7894330014659418f9b9e001463f40c7818e063c50c90710a1a414a1b2c58906c9288e14e82a11bd9287e3a687b515b1286683880c700e2063a50bc4770f8528560ee8a3894271cbc5024a118a7211dc31845ab861216ac3eb43298b0a0a742598a5908a60d741dd8329208e3e92507c2630c35282e711854d1eb9281e641854d19d51e3e14e8fa90e0a05f43c740c784ce11dc5b28185001e031a502c42f1375280e0028c629403001462c49ff8afe3cd24fec3a9188927e60df89f88ad31cbc3ab856893f710cc68e49f987521dec51b49f799c6151467549f583c23db24f9c3dd079603fa4f8c77b0a69263611b898c93db0f7c5c049d9896627624f5c3a9068527662be89d88a3b268428e49e9863a072a4f2c3a50fd5278e2be85851d89278619f8a431f5927664e88b191fea3e8a4ebc47113ab0f6c1ae49d18afa14d24e7c4c7074125462bf866c8aeb15d458547cb853e08ba0f7c7c307be07bc4a88a7f162641b219ec33d08a60d6c1ae835f07761f2a4e2c3751505270658c87ee937f0a747b7446188c21a6a4dec30103e512be1188fb0852b0a5425749bb8f421ddc3b349a1885e1daa256c42f13420d7c25649b983c206da4dbc631060a1f5a257ca5d07a612ba4dac431082d26ce142865693633c1c2a78e08931b1c147d8872f1319252e4a58704935b297c53246638b0a198a4a0c9410a96151c7aa49ab95b608a24d3c29d101a1d4e3a98fae934738242a68f36934310bc7d047eb97fa1fac63749979bca153476348119022265a4cfce6d0a8a39da4cccebd0a8a3b1a4cbce250a8a38724c0c9811e8d26566a685451a8d264e79685451e6d263e21689a4931b2b6c4a3498b9812153c61a497d92fa35924c4ce010a9638924c3cef50a8a3bf24c2c54b1869260e6d985451b7526062a28f4e92ff062c5bd497d8a9e36824bdcdf70a9e3b6a4bcc23d1df925de7e2874c92eb10bc6844973844207f24b8c0110766005a4aec42f12b925a6217842d1a9925962a68c0892c708dc5f94961945e2dea4afc239046e34924aec42d1a49255611d863e92971cbc4a34949898e0e8a4a3c23702c125160db90450369250e03d85030999250678c85451e29217e74c857f1e2d147611b851c902315342a48f54833f064453f416d833e090c0b6480d853a06d214dc4650535202e3e88f5f0b063b12404c26703091c962bf87248ff710bc11b8a7c8def08f421880a30dee42323fbc4331e9d1f7e2bf8eb28fbb085c05647d58a6e1aac4f282be8f8f1a5c2dd47bb891e112a3d8c4ff099d1ebe4ba80c08f2b1cb43bdc7750f122e3419f4575963e066c0c18185047e15d23b5c77516321d9e7eb83408ebf11b45854759843e08940244747874613f42664739849e0b640584737954602b2081c10301cd114624784508e6b0b3c127470783120582381c09300911bfe2bf87048dc703cc34546cd85f202b2365c3ad01fd1b1e1b780128d3f14e4344469b86e60d6a345c2d3023d1a2622e867f838e107a336c29d0e0a3ea436c8a448cc70a747d9465d8c7633442bf8c9e8c7f0a74116463b8afa1614653462b87462ce43654629a032050a312c52108a1188629484508c37065c0c246018c7229a22fec451083d17ee0cd81848b53054c2d445f1997208e467845a982a202ba2bac3550b5215d22b7c56f18c208dc65d457586aa15d41ff85a70b9517be0b08385870a1caa2dcc3090d7116a610c85748aef1cbc3ab851a8adf08e411e8c5a8ad308e428d456188a62c2a297c5850a691496355862e8a3f12cc1c5451d8e5a1d5428dc161031240ec115451986de0d6228bc1dd194112b6256835a8a2b1cb40b045138b0a0e32288cccf0b0a3292275c3d106b9136624a80b489af117c20f44af933e0e8a256c4530fc112ae11c81611f6e1d347d744a7877641c221bccef0b02333a21ac4b10b022a1a1d5c29d1f5d0e9e1e89070872f0a8425a8fc8872b133403c4383854212d45bc436587a20d641ae839f0ef20e8a1b0c21903e50cde0a58ba882130534084433389360cca197c1470ac10ade00e82b6865316143e3430f86ce1d7a186c1570dc50b9e2c0874683a70fec0e942e58baa2dc20e1c21103850b362c38ff0821f0b2c087412787f2049a162c4e515590b062a5844706a10afe2c38adc8537175c36342978b0a0e2214ac023159509e61858afa84af) (ReplayFast.packedGroup 6 0x14b603c8f548a4f01e431544c980f21b3222ac079170d067603c819c888301e44f943f580f21b2a1b2c07906c90e2603c8440838b01e40e2438580f22a52198c0790ef1033603c80cc865b01e438a430f80f20c3a006c07900190ad603c82b4855701e4155425580f20952129c07904a50c9e03c899c81ff01e407f40ad80f202b218fc07906ba13fc5a9869f01fd0ac613381850c62158c14785f90932195a0e7c7ef0f9a18e40e785910abe15740c4835f030a0d6c12c825188a6259a0e7c6390fde1f34844861d08a609641ad818506be0fd2094c0230251064e2be8acc82ab278c1c44153837e269a0a8c44706a501e65c2876300f1053e11b838480f305545d2814f02a62b7c06080c304b2114c1588151171e055456f8ba5039e053c0a980c10186114c12c82b102a2349459f842f158e064c20a82310f2e1e847c68757045e0a4c03c825107321fa2128c52709962b8c5ac854d02e505460ac814f02a2094480c831f01f225b407d431f82b209442a58531004a0ed41a942b182a6053c06184530182096456f833102b2073c0aa8ba50a5a149c1968151064e14c4212844b032610542a582310f421d5c117829300f2094480c80f90c060c7c01285d30d2219c42c3860707c61a0432a42518de20ac20e7c15102a602c40e78ba482ab2e940a8815302aa02c40e7c5a9084a08c40c9c14f02a60304061825908a63f6a0aacba50a5a113422a819316521bcc5a18327065a09440aa8153165608e4264842d01022cca0c9cb43064e0cb4128814f02a62b7c06080c306620964229823f168e064c59582390ad208ac599874f0d9e259c59d85ef06d6151c5674193968e053c0a88193082a106421684a3166603ec2a78025039e05ca0c9c7990d9e259c59d819313bd115622a823704762d7c379c6f315bd11565d28155029e054c22a80c101860964229822b0eaa2c6420a842f01022e4a22ac14f02a6030422a80c28993053c0a889a913de038406f8b78863f0ac40a78151064e0c7c26482af004a03e2378c6910b162b2a158c52705610cc60a781530de10ade2c281b2839f3fd43798fff064e0cc45b181cf1fea055c0dc852d0a4e05540a781510a6200747c28047056e03e458889dd162d2d8e0dc852d0a4e05540a78151064e14c4198800516da2d8c0e7801d008e400415b4ae3864e0cc40e7801d15c5400607c89dd874a128c14989dc8993149c193831f055e132403c4acb8a4e0c9c18f8aca9fff0c7c2938327055a01e43b184ca964f15fc5934b0f961e06ca565c2ad15952ae61188ab89feb0c9c19881ca8887110c07f46618eee1dcc3ba87570f7a14d411686610bd93eae05e8016833b3fcc0c38307015900662a7819d1f5600627f9c185042a061a7f8c4950936107a7f7c2a31fcf0a7c6ad4fe5860603125bac6310d6d1eae2258b7508991da63b484bb8f5612ea7eec0eb0285046e70d811a9fb3210c00147dd86021f727cbc2d91f2d3f5e43780029f9f0b4c1564fcda086191a7e4c40700820ed27e3c33b1b393e4e2068f929f730c0c5ae4fb58436417a7d5c21d02dd3c0e17981328d9b09fc3664977886208ec4bb8ac8870710c41c14e7f83da295272bc4250169074606981d09c3704840574b05960a105a6d3cc6b199612dc6704d9d9b3a367e6cf84b3096a3c3a6cfcf13096e3c0a6cecda71b3e12c46ce4d5f9c3635b46b084b11abd386e70d84b7096a381a391c7230a1a414c0c34d719cfe35dc25b8e5c94f329e47358d73096e395a53cca79096a12c46b84a7994f235e27d2c3ff0b4e41727ccc38f099d1c6605087848b3f1c642cf45cd881a17327cbc0a7023d1d2e3a5881a9f27089404b4f8f860208640564f8b893a193a357c3db0d5d3e26247862a9f0f032c0624f7b88020d627bbc60505b6093278acf1506a13dce20380129edf0ff47b6c40100250e2e1d4838a9ed7193425080c501863da618182689ebb14340644f55967226741d14f4f855e0be4064451f8f823f9428f4f398002044c07d4f178a0e1a1278ac3530ef2108277ec50301853bd629d8287051615ca746c9c906a12e0e29d8b829c07056471b4dd99d36078c7174d4783b607847334d2582b2000a4fdc42d13f534360ed81e31d1933be1e9894899d72ce41dc433785de0cda19ac4f9066904162a2810482131b14084432f8d7e0cba4ffc9e313fd1e1636087849977056480c4a4b8b06292a4e7c025139d2526012894898c30a241274365803e0d9251fc157147d316e16882ac901b15fc37f86d910192f0e1ba8572966305645984a2583aa09645124b318b162cc25dfce0d0b0a37a2512c29d14492ef66ef824b1a35041658f837502092eee2bb89ba977305644b54bb787a60d625dacdd9000a321a14ac02305292ebe2c28e08975716143c749cf8b16273a4a4c58b12912ea611185ca973b0ea47cc4b9b89663aba5cbcdf90af637ea5caca3d00292e4628386b4950b12cc3d0878b15092e360028c9a95d72a045754b8b800a32825c0ca1f15912df64a88de096e715f42c28eb496e3001463c4b5d850209a25aac5811fed2d462bf878e966f005c0098221034d2cbe231869a820f15ec0834569885a15a44dd4b1d800a329257ecfff17592bce21783d314ba0e8c1d284a315e52bee2bf8b9095eb001463349ff93fe3a9a579cfcf15d52a863ab8aa095bb)) (q (ReplayFast.packedGroup 6 0x17de339869485170a2c2fb824ea10b0e7c2608d4c88d311a407f508387960d9c1ab44698a42148c15a85db08d141e627f850300f511a62348422890f0f0c59640ef841203ba0c0c1810991059e2438166a0e70ff42058074a0df11d407f506d878e0e7a835c3510a72107a34fc5810d3d419e1ed8b3289af2b9426b8358a0cb0d6c5a9852b01fd26f62c382bf0b6a08644de4a25830a28940c1506189fa133a33cc5830cf118ce0f68633060a061a82fc4b5096e3a8a3e3c5370f8d416e10981caa0a7140c829463d804618f2828c34d07220d62827c46b208f108c822c41f06ba2d4c27f845489930b3c26446f389fe0fec07f437b8a8e2c2c1bd8b1f091e141437980fea087153c39b503f846e146a7e2c1d316593e7623983cf06ad1b7611d8a1f2051028e11e84150f2e3f147db80a3211a032c0c486dc96af1e6c39f8f9c8c9b0c6419281f2888b174c326844516ad1a06581868106d6135e2829022887310e426b4a35847206fc51a503d8c7241ba81dc1bf056d40de0ee9084a06309fc1348319049d28ce1d48a32a0470d3c1a883fb088500661a280d3010200642038037012e110c23980d30e2a004c09f808d088529562c585d31009099652a8265060e0302551c0d3016a02c45519022a04f0a1c1c247398e7202d2811c2d9049d40860108510803b007461e501d8b023b4a0b2c45302c94056192832b049d402606980b1016a0454075824f04fe03024f0c3a913c1401e23b8267018a090431842b18a7211bc15885a08a6314c42105005892a02c27eac08d00e90c7e29c831f084504b62da835d0d323f52077c12d005603ba2f1c6ab0b0e16ba1e0c3e9078109de2f18276a00313ec02e859d14a11d2e7f1874b03cd3ffe17784f902693fd618c832503f13f9e80d8213063207e27f2c4ff07c51ade18486b69f9b08dc11d8d689f1f0c7435b4f8988e6158a7bbc49101fd3d5e17c832c95273f9c6ac46ed952607243b143158dda1b5c81587b3062a033a147c28f01593d562ea843f083d3ce6241833b200d09de13b86469e2b17d432b4eeb88361eaa75cc2e9026513c62fa86528953104427484a8878313c41e04e8d8c462bfa3b1c3f90ec539f624a80fe9caf0e9419d834d1869385e6478d471c65362e0f181dd195935561188e569a9b12741fe80fe9a6734cc0c58f5704723bda699ce7d0472390a359c53f0d6616b2107c20f040e22aa697c8bb123a165c4914ab190321c845584d278a7616fc2b84d0798ee3ecc64b485d8a7e16fc2d842918a7e16fc2d64285851e0a14148885d0a460e1406245f1912a20844488159000214fc0ab889b0b5a16540fa888500ee015c2f88c8490bb0a4414280c51a0e0a44142885c9a0f0a4414284930189240e481840b106132be1d2800102ae06e40ae802f00923022629c47301fd2e96283867a972722140ae889c90bb2e4c07f409f813e026c42e4b9b818a2e4e28480c0968f05641408b46971f088c0ac8157092a0a3407f85bf034d2d760ac8b5c970f04c407b86a4970b1b14107876096ff13d427d892e96c7055c053824c967f032406182f920952cae1b085ac8d132dfc3448ae51d3d1a2659f8b7f0d123ae45b1835f165641547c68341067e10bc1d48d2718420d747fb84ff0a1a3ce46c54b3f96fe2d8c5a98b3e96ff2d8c5bcc49108e62db61b780fe8d1315042338b6d0d1203fa5b6c46d16a52d8e1ac8e03000a32ac5afc35b16b3118c2204b47860a09a25a1c21503e52cfe1b980fe96771414599c3c901fd2cae2c28ec89653001465546eb82b2030c82880c88d1f150420f84fd0841119e2a0846706ba13fc21143f387e61384042868f20821baa58bc1db03ba070a588c15702b20004004828d01ae069c07f821b07f6012241dc0a1013e20ea144c5410a76055c01e82891eed2b8e00088f701c23f5a56fc53b080610142b64acf81b602c2446c895112e15544464acd9fca050a565c8ff0b3a22d254ac23b1bed2a265bf8dff1c2e10cc68349fb82ae37ec5118d6c93e7001465749ef896e0a8c47b49df93f63a542188d1893bb257474e49c99a7e08dc77549a98e861c34073476d8a7600041a9804b186a313c2198bee8bc3000400480468913122413b876d0bc23f322dec2df043f055c10f81ca87e30fc42de49699a6e25a46a24979935208dc4bc49a99a5e08e46a649a79a6608e46aa499d8002055c1688777008e08740e543bf87ce0e041df496d837e304a3a9c753036925865cd8eba920335fc2588d808fdf314c615829f18351fa63d08d648fbb1a446c047cd90ba0cec42c47a197fa06fc6c2402d805600b4453477782ae07323b8c27d019d1d8e108808683a31ddc39787711f0206fc4b0411b8ec60d7201ac0d303a200d4008403981a602bc01c82dd02351de6011801f17ad1d8e27f8b5301fd1c5606980c2832f06540cb80ac8abf0d242af835a8de70fec1bb834e8de314141a783fb0ac510ee3d8842280f3175421d80788d9b055c81b81a115121b2e1ba80148c5714340338143060618ac568469f89623e8a348cdb1053e364a338c53107420104058462b81a6118c07f836f1ef61b1a30ec58b052901e603c841e8c070ff420482be8bf324042a145a98a723de4236831e80f301e478a459180f21f722b1c0791d19110e03c84428abf01e44e4455d80f23e3a298c0791f11) (ReplayFast.packedGroup 6 0x272c16a82f9055a113407d80a90185043e24c85f50d7e055c145886b0a76000432c867309fe1bcc7eb8d4d01fe21cc1a782eb05760ffc20086210d4a21f440f80991026206c108814d1fbe270c0b58275109a02a441e410986ba01f480782850a8218d43088659056a030c25082e90362043c27f86f301fe0e4c0c0892b203e037408441818186128414285f503023c52087c6110a8218d4807828500fa0d7415a83010186128417481b1000214fc32c868513960b5415680dd01f6042408742e98602150429f865907ca03fc27f868505aa0ab42c8855d01ba042449c83f9107106c62a08635201e0a1415a8301028e01f4308853f0cb206c434282d5055a157406e8109125e24cc49c847b09a61b1425441b18a82109420f900f056a030c2508b7f028e0d7403e86110cb219cc27f86f301fe0ffc1c984cb01ba04240d8892f11fe24e426d847b05d21b142c6439382b20f141e381f6856b0d74807807d0a8214fc15a82d50d0a13fc6a6835a865f128406142b596fe0d7403e900f0a8218d430880010a7e19641ad849d1a9a119c27f868505f20ab406e80fb0186042449788c905e604c438e87a908b611ec087c92b0bea02a4226407da01e150429f867b0186128403e86f306b903ce0798fce80fb150431a853f0cfa0be433d86110cb2244c03e8325055a037407981b1110204244578863021e24fa0d8c873123204265bf82f7170d01f603e858f0a7614fc80782850a8219f433d863505f2244c06184a10c2205640008659036213240fa804b02122b8c12b84ff01fe35341f28401069e0ad4324844909ba0e4c19785f8872702dc19988d510a6233c27a889e8667055c4bc8d09152a389215ac15902ae423a084c5410c6a14fc33e82f900fa163c0ac81f5201e0a1433d80c30942055c15a8109034e172412b83fd058b100400a42579a5e068e83d859d0b3224e2084c5a1018619240c0407da01e0a1406184a1120e04242d0807d0cae060638a8332829316fc2f1407d8a7e150433e863505f219ec26282ad064a12fc80782850186128415a861102b200040ab8a43034e05240fa807d002a01cc6a68ce9030221a44128055117506060c0805300ae21d20c0c81f1072192c481407d80fa1004205890310e2244432588b68293180c52d85e282131964807853f0a8219f431a82f90cf6244c4838257018612840ac800102120524521818103460ab419285e3202e0ffc20680751379068e26180ff0c061eaa0c0c5410a76055c306871503010526142853f0a8219f433d89130942195c162837703460c942f185bf0aca03fc48288a5121e233c27f82d310ae028401885e50291068e25082850cae02b42e081a286ef055c39a42c5850a195c29d8449089a0d3c1bb84430aca13fc3594109a01e0a1406184a102120b141c98656858b14ec1a9834f0cb2403c29f85410cfa18d417c867b1226241c12b80c3094218440ac80010bba290c22386d50dc60de4005882d01fe139c27f84c300ea0ab40fb82b90d4241043468861115a24dc41b8921118e00c402b81c28213403c29f85410cfa18d406184a10a76055c084871503022aca084c659201e14fc2a0867d0c6a0be4142867b1226241c12b853b0186128430881590002195c22485c503460c9415c82cf05a60aa40fa80b7021215c4842800b0996139c27f82c50ca2219c4328caf103d04262b5800902110b160a384a108920a1432b86110a76000429f86590ae22a24842800b05ee132c27f86510be209cc107878c8347128414286570a760ab405684c3034603fc1be857084af0a142a0853b0a7e055c2fc8873114e245c5bf82cb058a177412b87350f0922064338881021e21323d5c7150f55068e25082850346195a2e2cae3064a171415684c301fd2b8e000853f0556172c5a28523073e132a544c157113624ac4578a8911bd178e0ac85e3057e07cc27f8929879a03fa489cc5b01e62672162c919122e0bdc08588131032410439082c50262216406e8fce920f0d7c1ad482d89c2138c430478590e6246444788d1114e051c5bf82f704e6081c3c6432f922621cc197891881c72b8c07180df10f5049e546812689eb00c472b44df8d8a1b0c49a4109920a20b44388857120e242c26f84f508f604221b1c6a7021613cc43c414982921e14494890f1242245c1b1893e9a9f0c2417d867c95fb05dc2cc8c94958b0be41344483861601ea197c483065d2a3e27d87b293a713f407f4113822609324dcc963047608e45f0473d8af6353a2cfc57b137207842cf873c8ecf1dd458c87669397176421149c7896a2bf45364113822640423dcc3cf061e408a38dc0d3002501e62a580788d53186435444e5830e069a26ec71b09ca137426f89ca89cb1c6c4e384e515891c6e26d84e109c6274a16dc14d0f710a2e16d828a8d43204c38d86a11106232454788388fc7051c3d9465191be234c43588b10c970bcc80046278942127400b409d8ca2189c325409b8136027446a464b850a15045cd87e30c9603fa32ac223034d194614281590ba219547b5865087d314fc4f385c686c70fa435f84f706c5302e19d84db02cd1ece1f784db1e711e3635f8ffa86c7136c24187b30f1a0d8a4efcde11bd210b46ee45e98f6a17a24eec9df13ba3ada354c2f10d512a260ae8a8892c7302c4b18c2e8d2b1afc27986192049))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e3bb80950116138429d807d012616f440e80ff092615cc0d28495007e123c058809b0a82182c02184dd159e11e42a980290d6617c410f899d065a0ae42d1808311a621ac46888dd09f212fa041c53b069e055c04181111a0634ac11c8d388107211442b8083120904463e681110e1e1c4c333900b04ee21dc45e891b11e6017427c80df1d7109de19d827689c305640fb85a701a3056406881f68913224402e886484ef09dc48a441f83ba327204ac07d012a1254248801287e30a04060418d8ab22232068c54102b214fc0c68d4f0d6216f42d6409582ae02542de82df083e034482d83f088f7161458743f18a7e055c2d885af064e177c0e541c998f2077463b40899186209445c86bb07e20724044445b9952077464b437d88b611ea068c07d012a16f429d841f01a2094c0ab82df0ae2086c0e540d1883e154c04a82df0b7a1acc0ac800102ae01d40fb87ad06fa095c64a8cb90be2072c539832b043603441348cf304c220a437688e686fb107c04a85bd00fa14ec283837d0ada17c4356437d80fa141c07f837d083f1acc0ac8157083e086c0d382810f7d107e03e8c5306de0052190c07507c224a2163c10b0d4621fc30a886c84f705646488ce503ba328a04ac7770002055c40e80ff012a10143ac8bb0812b207407f86b300fa0564000853f0be202543f183fb00ea06342d8827b050a1ab4196801484f705640ab8adf002a086c2f181a6812b1ddc40e85f101fe0f9401486b300fa00040ab8659008e0b740e581ff0656086c109809501e61ab420f827a81e7150429f867b01e619f213dc821000201cc2a0853b0642181c24484e104f6192448a88d10aae13d213dc4df10fa24d441988d9126e051c179827b010a0b1c37246498a8214ec303864911b6155c671464989ea155c41a881f127513d60ab8cb5190208e467344e19162231c412881f117112262a0853b0c0e13d4324878d0a1e094c45888c71172231445b855909c21222324c321002a094c32440958002055c3bb881d008e0b740e5821304360cac07f853f012a16ba410c8651042221444c888f110e014c40fc2c707e51f8e03e84910fc5207603e85410a7e13f45d247e380fa150429f840306622e9407f47ad89ea21d4418805311751ea6437882b00a622d23c6c4f50a1e22ea324c15902ae234c3248d331c3d1ace359878d00fa20743d485090f5a1eaa3d4c6b300fa14243f1881d0f5201f240ec07d0a121acc200881388c603fa3d5c0ff092a1eaa3f1c09301fd1eb620583588f57025c110838485130564144478d8d66019c03e878d0f5312441ac478d8d6601f42848785811a03fa359c07d01761aca39acc09185608e462746d582b22f2c5e7826117b91ace35980128163150429d81570162181401e46c187fe10141cf46bb840a084441246b380fa1424309c49116d9027e0ac861317ad026e04f809b10a51ab631186ba87970f2c1ac46a18b9615b234dc8e311661674475407d96a601f4346c69b01fd195e2a0853b02ae00f412686930c0907ae000853f03d63faa287c1e303c2380a04dc09f0136210217ec1591ed101f603e85410a7e140c28786570cf60bf416a813b055919ce11b8e288caf150429f85030a1e1a1204fc83b013e2122328c15718c1192e19281f4865b150429f832d043619f416f80ac8be3055c18c89e8805b17c401688a68bf3055c2fc8be28c4305643104649923e155c48e462180e207da174c1590606412a16dc2e905b624b2174c2e9125e1854472456786062d722adc159060e159a2acc55b126a1564486455b8aae156c4854613800a304a1bcc379069d00b62f8802d109d180e6678cc307522f5a2f8c603005617c2301c81d005e21622fccd09037e2fba2f8c02d105d00c60c48014805b00b401888228bcb100c20380148113022410882031185070e01781c28bc70a3400945df8426086c42e83fd1a4d172629486530b1917160ac853f08020a242d845c18aae1bb22dfc3bf09aa2c1a2d0c3cd000214fc03b840d0b61023e1e6800103d6023c03b458d8b7e14ec1be856c8ad7056400082151faa07ca2b3c21503e913d627a886900ae207a27ac05d00aa2092269c28502b2055c2b38654898710342048014812b14fc35880ad0b8602542d883fd002901f65a9807c897f1b0446d88d510d6233c2ef87e28513085c0f9407d80fa032206dc0db051112e60ac800103ea07dc10b8074860b05640ab8b3680fb2bb403e830502b209a406186ad05690a2e14580fe8953076c0f08e6e88b712a40ac845b191112a60ac81db03c2390a23dc47b1c051276000808d00e511ee6868c9a88b7077465c441f8a8214ec0ab82d9049a254c12743f981f60ab2189c8ff0c2623ea175c6970cf90ba6309861711d50b6e49e861911d10ad606b80fe8517035c0614275850e0dda03ec07d019106c620685ac80fb01f42a0853f01860a0c087868502d6030a0c0c92f12561044499416b86b6127c08d410f82b22b12084c159167d01f62a080010cb2184431a900f00fa0d740848879110613cc35f810f10ee11ec0b586731fae0bac3528819065e13fc37980ff10e60f9420084db05b6207a0b5c47b110613cc2a0853f0cb21a1443d82d505f20ab4269841101ba12e418987ac821f0424441887909e60d7403e900f0a8218d430880010a7e17d424c810f0d0a) (ReplayFast.packedGroup 6 0x37c80a804281bf196403e803f0056022c06f80ef03ca094c29d834f0d6615040ac80010a7e02bc05b84950892106c0b4823d0d061a1434b83090c9508f60ac82fb0c960ab20f2c15903ee013c51e802d04a614ec1a78157007a0794105c45104161db446a420b82ae26e44b1823d180907960ab803d005a14ec1a78be317ca2fcc5f88be117ce15fc4dc8fbd113e209c467885311a21ef416481bb06760fcc2f640ef81be01f4015808b0a0a00fc35980b102ae0f94200849d005a3134088889d10a2209445c84e301de0264199803d116104460ac850f179607745e6408983ca022206fc07d01be00ac12981570a7604441ff820b0a522e0c23b807c843f379c0ed8dd4843b06fc762405390ce014c411420b81be01f4015825302ae14ec088840100260a340ac81a7064a081e069812283cb22dc462855511850446282825301fe123c24984950026088451e86a109ca0c8c14380d90245037e03e802b0a0a094c00a8385080239f2021c54102b214fc02181f481171acc03e802b0a0a0fec058402b8d66150429f802b0972010e18c86971a9d00ae01f86b30002055c03d804301ba037c0458111113a21a445d88b3104a051c17784f907da0824099871f0cce1b5c042802b10a2030410588b1058609b43b08b23162a08e4586411181be010c4a486b3007e19640888293000201ec10381c88223000403d81c903ca037407c811104160302088c8cd11a621ac088889e84170b64328408b80fa022c025821c8357107c662411189f20af40d482a681171acc02180df01ba0aa4088826b050a022c13b81aa840f081c000807b06fa19747d9408b85260004359807b0086252406f865d02ae022c63c81c91f05022e088828501be010c00086b300f600fc0f2889d10d222ec459808b118a2e4c16184f90d860a3419b883e83cb0df411c820683570004359807b007e22c4469886b1196227c46d81c9028e0bbc27c82010d863c0c38f86670e921d8416581bd11ba0794337859d11bd044606f804301ba0004359807b007e05641bb82ab0442089408881ab040e072411c88d911a6232c57e8886839305640ab81c91909081e0ac845b19e106ae44e8869117622cc45888851186051c17784f904da0b0c5c28667026504460ab8c7b06fa2e4c45840df8d6601f43d683590222029e40e8f650095022e01f889d03fe081c10582ab110a230c0d285cc80871acc04580430f021eb2021c0010d6601ec65b804300021acc03d803f014e06ac10f889d10d222ec45984f9044e22c416f8c6701be21447cb80c085bf0bbc0a382bd02b2055c14e8c6518c62c24099825b03762c6a10fc159194a0a740ee8c648357055c45a88f10b3606ac0ee8ca91f6631e20d5c15902ae341a053c1570355022e02180010d6601ec01f8157043e022c18b82ff014e06ae6388ca7190a33c414e8239045a228c45a8fa703563ef2053c2df014e22a445d88e30352089c70188d302ee0a1c448431780021acc03d8cb685ff010c10f808b00021acc03d803f02ae33a416f80a7115222ec43a88e30352089c63388d301be093c16c885a814f137c053887d126a22ac47388c3028e13e41778271057a08045d340a782ae166444e8869118a22cc15e820b028e13e41778271044e0c5c19b88b10e4220fc01e8133014e037c42842df91f222d42cc88f081170004359807b00fa150429f81570c6e0a14746867d04ae1a1c6388cb9194e3214678829d011509de32880c0843f01f4021804b0d661eb410ec3590223124420580fe809701f42a0853f09fa3c5a021c0010d6601ec01f807d0a76055c0218111043a087c13b825705fe1ab4156832506460b3c169804b05be0ecc2b684e5031a0cb404a850f17263872196c4f504f622c216fc001009601ec3d6802d17ad09de000807b02ae09dc0258f930f5a00b45e78bdb17922f345e3866317a509de00082d30d160ab4090831b00920ddc20680ff091e136210fc21d00861acc01f807d0a42141c40e82d5055a0c6c10f84750ca5087e12b869b0a8218bc10f868b01a62e6a10fc00100f6012c7c987ad005a1b5210ec21d1eca207210ec0430d6601f40588157080e100c202825705fe1ab41568adf002a0c9419184e482231acc03e80010a7e0e7c1d186770136095c20289d281a32074058c0ff0137125406040959162234c02e886a81173ebc11c85e90e99010e1ac803f0d66022c19282d505a61f8c021408b80fa1acc01f82ad06360c741bb808b01360254359803f008602a4060409b800200fc05b80b5024202540058048812b1a5c3f1408b8922000403d84530a7e047c02183a508060cc454c80ff0a4e1a3c04a808b0f590256638865d19a2147c66e4043800201ec02583b30f5a00b45ec403f8d6601f42a080010a7e1ddc04a803f0086124420580ff09fa141c40e868501f60b7c7f6808b80160302041c86d11c6017445940438d66010c00b808307e20c12021c777012a00fc02180930106026c04586b300fa15040ac80010a7e12542f080ff0a0a13f4283881d073e034434280fb0b7a0b7c2d88fed04ae06343178f2f1d7e39bc77b8ce51b6a3d642c284a91641026e03e8285092641bc2e840838eee0254049853b0d6601f42a0853f010615c42b68009034a124c07f84fd0a0e026c34240838eee0254049821d0106172a04dcf570181)) (q (ReplayFast.packedGroup 6 0x14c2d88051898603fa022c0010d660754041807b008a010c03e853f011203fc27e8507103a012c13b85270122014404ac25719d101460158277007e14ec00085cb063a1d64136805102a2048a048c02b00021acc0ea807b007e150429d8157076a0ec4048834519d2095c5a485c7063a0cac1128565055a044c30540918a760d442fa857307d2063413d408980021acc0ea808300f60114021803f0bca000429f839f0e0614ec1bc80508107010c03e850501fe022403e404583aa010c359807d0a7e011402980ff0106022612982c4810714fc2d8840d0f59014e28285070b69011602281db0a1e056473a40458162143c021803f0d66000402280ff010610041fd804900a6087462640839c0602c428781d50a761eb4244840b081a062c2b88ebe808b380c058850f03aa00fc359807d0a0a012c244817701060114433805d115101163d6821d189a057404a80910991010e359807d0002010c02281d50112148c282850700f62ea412b8ce916261eb2058c50f02b2055c10f4051839233a40888051013f06fc6524089808601140ac80890a1e3b140ed8e7481131acc021804501fe075424e8159192632940ee8ce880a3180c4534045807e1acc03e80010a7e01140288527098203fc04486c11185022607f849d000214fc293889d011222ec379840111722094024802f013d022607f8869000214fc1dd839f0806101c41287ad00261d8c05e86e91166199c7ff40518d660114434803f113a010c03e865900a2148c27385050a0e22ec46482f71752230c12b83eb0d4e205c546853c80a300fc02280430d6603fc028840b1ef5014624e886900a21ffc201835880a3209444e8001009222e4017805117ad011602186b302b200040fb821503ea0bec02580ff20e60f2a021c07d1676010c359853f0b6a085402280ff009609dc17d80ad034a279a022c53f0b5a16d40ac800102ae06c41488f670ca9010e359807d0a0e1ac435580ff00861f142b5404380fa141c07f81590a7e055c02185b110ba102420685e30ca9010e03e8507166500ae01f807d0a76000429f81570056010c0448099007a079407980b10a0e1aac07780ff0656088411180d5008a16c412983fb005a0d3c10540b181e60794021802b0d6601f429f80b10b6a141416440f383ca010c01586b3042a03cc07780b1054e0b22077c1e5008600ac359807d0a0e1ac435580ee81e7010c10a81e50112026401586b300fa03cc08f82750506141c35880ef81de03fa141c04301e6079401586b305fd09d60f2804300561aac05882ab050a0a0416140f383ca010c015803f00fa0c8c13b80f30d5603520f2c04300561acc03e8495053607920a3c147029620f20f2c07d092a1acc06081e50086150429f8281021e0a0c33e408981120bac079804300561acc13a82ff81620b2434b881c81e70c6407942758d2e01f424a848f05d6022402185410a7e19ec33e86e304ea02d2175c04300561acc3558b470f7e01f401586ab00862d1c2838089007e1acc04d80d5800214fc07f85c901aa170c1928215044216c412983fb060a0124103408f850a2bfa044c04300561acc044808f05371aac5a380c0811f1acc021808907e200ac03e86b30086023c04482a70592124c060829b021d0b26000853f01fe06c4164815905d506c61e681b106410226047804300561acc03e8159000214fc24a808900120c841538b8f0b5e0bae17d8b42854f01f429f850504ee0a9c1364089808600ac01f86b300fa141c35886ab011203fa16fc48f2009023e03e808f0162125429f85410cfa1acc02181e501820a0e5ae83190d2d079603e8493053600aa0a4c7ab002502c629f85410d0a012c021802b0d6605640ab80ff03ca0c64192832301de05240d3408f8d66012c021802b007e01f435886ab16ba02c4044c0010a7e0f94077832b0b86023c10a82211d1a17242d8804504a60fec182802d01a602245e285f900a503be5ae87bf01ab05640ab85c9034d029e06a887312322ac40854043814e010a06ac0ef01aa04cc38f87210f2620643538923077e24ca077c87510f613541df838109761e4206ac14706220bdc1778923127a24cc47583e70b7e0a0c246884a81a3055c39a404380fa184c359807d0086035419280ef0d2e0342165c5050a0e16b2077c0d5063a0aa401540d5805601f4077849501aa0c6413b80ff05530054261808d0b89035603e80ef092a00ac29f80d5015a1ac416580ff0a0a0aa2165c02b0d6214fc0f282fb059316bc1ff85b481ab035407742c38a821492136c6b300fa000427e826c8553012c153c2fb0b6903be02180ee84ef207416a804a81e70b8407940439f5601f2015c07d0056010c140828304ee20741c2427780860c8c34b426d87f2012a11ec1bf0289010e03e802b14c20564021831d157907962a0853f05d5010e01585410a7e010c05682f905d505a611d8672811713ec09a4043805601f4359854102b2000429f831904d211d405e846508de03fc04582d505c21a1407c84cb02d2010a045c15900560c64134807d08ea119407f846f017a150429f867b0cfa0aa4265808b02d3101c201801281170564015826900fa11d423280ff017a000429f8043873e094c7b6402b808601f40158505007e00040458049080203fc24a80ef8d66030206fc15900d207da021c15701de) (ReplayFast.packedGroup 6 0x2bc40d68585189a08bc61e801d04b213ac3d78186855b14ec00181970b5231143b58535000a1de41538c3c844b065c61585dd042a259411b82ad044a304c0c582610cbe42046284225855a09646158965030a16a40c4822518890ab66158965046e065c2ee82150bde2b1c1158c450e9e1d5418f86cf0eea114c2358341174631420cbc19717de10bc155c5a91889065e29d8003084a25942ee8215032e06240c58c130306034c0304197985625941558c13032e40320f6cc1318362f5c0f78a57189a25445fe419792ca14e429b82310bfe09240b085ef1f6e096482a8185030e065c0f68d4f0fa23132155c0d3016a08c42f7825904c2253462842a9800a2f5a153c5851835085e4c28c4e80c3005c0088061042e0eca14dc5830b023052148c7670a690a0e01582cc84fb11ac18f4277989609162a48c08843308e42c287ce842b09dc10c824513ee08544c9853b000a267c80c85a91306261c4c08329133109de12289f704ee00144cf42779022250410a899304ee087c4cc427b884a403213bc189030607544cc8215132625041d488110b0a40ec3bd874284eb2dec136ca2b2075091610a8993128214ec7c28219075226642c2877b042a14bc4c942259426251a10fc58507521e545bd4215933214dc10a899f000a089210ac53b042a0d1c10c4215843e20444a081bf0452260c4c3829d0b52260410a89bb132a10940698ab9016908a60128d24843f14dc10f8225852a27da10fc7570e5e204429d804f000a267c4c3851b046208dc4ca80d3068e416470d821913320c945bd818912e108666278545189508564a0842f102208dc3ae8998841f0bec7fa82ac841712544e9420988fa1a52098c4f9026108060cb818283ff18e483a40df8136037a0f9c3d701fd028e5728453014507ae5338e3c814710c405141e583ca3bcc25b8ee483cb12cc25a8eec829f09840a74045808a00520e4c495010106de23b8ae48357164400841a58b061614787418d800a39320b3c9d91d35049e093898882cb15843f041518a223fda0a3c5450ae904ce54f87ca814b2c1405241278a9a3c62091c1230356322a091cdd903b60784727411386ba0d7c0b2411188ee41c438a80d30217143456640f3800a3272077c06d2071037e572836d1f8a3e2206cc24501b1035617a874a8163052c18a40ab88621b7204ec5810155026e1b684d6803b009400e408b85ee022a04cc025204102562a386808123126427840858b0e1aba041c4ff1f3101f616a85f680a717648274051853a08a2022c1cd04362ec2021c6ff0db22c9a00fc96b0006004c00f906280831614731403f860e0c04060402b8a76150403e802b008614842478493092a182c029803f008a00ac03e8043092614ec2488495088a14ec009830501be169c2b6403f808a00ac2a0807d0086124c29d848f0c0a1a4c305803f0a4212442948563092a11e4000853f02ae010444e88c5107e22dc13e805111720ec41dc838f0052409c12680990ce220941fb82090f49014603e8043092a123c249853b0a8200ac305852100a2014e813865680a301f4021848f008222f426d8491116e0cec24a883f0926231413e802b0bba02640b34041808a00ac2a0807d0086124c29d848f0c0a1a4c3598495028e182c01f8521092214a42b184790bba055c32c8051050e093404c82df00260c1411085530ada2d14056858f0b460b8c020808300a60be404288a710e6245448c88ef0402042c3618094810b0214488893d012224aa042c6bf010a21c4452890d11da042c100809584fa0af48014085810a21fc43b809184fa302a042c6bf09f6042c3d98815124e402c13e86468107051c41e8845109225bc4258a8f108d010602083b880a7014c82486fd1442203c3fc82c70c8e24f2029c26f04fa23a2028c0430a4201f424a8384808b01f4359804300561484249853b0a82123c30586050d26124429484950a7e01142b685731dea088c5d480ad0d6216d42ae809a80970a744d481b6808b0e1414383048087020c021804508120d62022c0430106014402786b300fa14fc07f804b008a014c3bf87ac808b05640584043810601440278045008600fc359807d02b214fc32c808501fe141c16581f7110a21a445d88c30f5a095c464820f07d6042c40b8a8d13b6121445b85530aae2314005809c810b020c291808480a3010c03e805104a6141416280fe80a31acc03e80010122014404285070096025403d82fb097102560ac81f70129021628c80fe80a3010c0288091008a00fc359807d0002055c29184e70a0e012c13b905d0b962274434807b1176232418e81ff044a0bdc156882501ba0fb4099871f0dae021401480a781123292048c6b300fa0564000853f0122029c20280ff13a6141c02582a700a6149c17d8fc904320c840f940a78122010c03e853f059616b407f86b108060aa2048c6b300fa000429f80910642029c1658784814f0004359809100f607c419081eb0b1e01f432c840d0b4a03fc27384fd009609dc15680ad01ba0a140534091808601f40ac853f012203fc02582cb00a602c617d8360812300fc29f80010b1e1acc0ac815709860afc2d685b10d623d9c326828904d20124652808910ce22a441188ab114213e409386d505de1c7c016813301ba0482044cc83037e2f5a022c04300fa14fc0ea8083008a))) (q (q (ReplayFast.packedGroup 6 0x31d40ee83bd877a22ea1bec08300560df414e829f1b850f460ac853f03ee19347b3855d0b590f2e015807f11e214fc45a85b5159601746388cd119ea27bc65343b1805641821bec0830056361c1508ed0866300ac16f89011b190b7e82f802b12c104ae01584d1010601fc0ac8a791c0623dc14e8a2e825300ac000853f074604a426687471df904a629f800107460e7c25e812901fe09547b941298a7e00041d184bd0761020e01580010a7e04ac094833103aa0f2c1be8083073e16c42da84050a0203fc1d884cc81070cc41e5837d025204ac015800109fe020c26683b105bd0f2e095853f05290ece0009078866304a4095802b00fe000429f815707720f2c27e83b3073e0cc424983f507cd0cc61dc802b00fe04a41e58001025614fc1d9839f066223b427e815711f60fa44e983f5080a2b7c0e688f9114615541e88df487d304a41e5802b09fa117c26643b3805601fc1dc8129079613f426688b502560e4c1d943e7839a228c6fb83d19d160f360df8c2a879700ac03f83b9116a04a4095854106ba13fc1c984cd0cfe03fa1dac62d0dd50ece22f80fe825300ac03f8129077223da094c3b3025607941da812903aa1bbc6ca4129877204ac0f283b50a7e00041d183b3005601fc0ac88b5025212d471f81dd03b63bc41ec8cb282530ee4015807f116a04ac0f283b502b235bc0ed81dd18d204a46cb43b98056084a1dac3b31af612d4743433b894203020f2c541000214fc298842282570ecc015807f0a820f441df81e508761504210848f00560564095844120ce2e441be81f7056723244608665116907961e883bf03ca0ecc0ac83b507d2094c15983cb07920f32159c3b303ca0ed41e883bf07d2094c484802b00fe23dc1f383bb077214ec2b180ff059a123c492833b05650fa61f38b530d190f9e1e883bf03ca0ecc2a081590a0a108c1da83dd07b60f361be81f711810efe01587b083cb00ac0f28467099e0f320f2c02b09a201fc6c883bf03ca23da1e8c35916f20d721e6c5411ef10efe1d98d9105463a121dcc5830b023a121dac4b1096e364a1d9c02b1dfd0ec62a08ff108be0e9e56680c28427084c1d38aa51b090e9e14f829d1b7d084e7458eff054636520fac62d136618d20e5c21303ea0c640e5439b854208b20f9c3c703e50e3e5708ae5079e0f0c1aa844306990de61bc81e303c238c21bccc8d03ba327a1bbc58f1c2e078c28b4371881a01da16fc589073e0e841e282de86cf351c66e4365879e03fa1b0c43d20d50d2619b843d09fe407a1a2c0ff092612648094337887a1072196c423083a1754312431f988a06fc709431786ce0d341fd8b2c8207040c05b43158316053a188ce93053e167a17fc02320d90ab65a982ad06b50b1e1b682c0855716241e882c706b20e9c1ae84730556102458f82fe860f001472a42ff8b9e3e3c4f342fb83aa292a0e8c58303a10bbe65080051c650bae67080051cd50aae16383d10b1216c42d682ab0d6d0b7e25e80fe859b0b34151829f1b1d0b367fe8d7c85971b3c3db85b6859325a41648f1108623c62164c42f0fed0b1e1e882c70b120d641cd84c10c2613aa163c3d106ca0d64201836d07710b161ac835d08e60952161c4151d650afe0028cc2857b39240028cc0855b0dc407f42ab8b120b2c27542a78dfe0a3e0df872f0db228c213ec21b051d09de2598b57082504a6011812907b21cec4a14251800a2f5210bc21715ed091606982ac842f0d6429d80030e36018c4b941ed803a30aa0d6ca1b1382259a0cfc76715e1065e3678250803b065c0f68bef033e0ce42a3898b035a062400e823b02c21cac3de8c4b0bba14e410b900718a1085e00e8ad908620aaa0d6c01d030a096415f8ac8833f07b45f78197003a177429c819f0aa234940c882bd030a032c06b80bd04b225dc2fe8c44833f00740f68bef0476065c0cf82450bf609645328fb1035a306a0f6c197003a177429d800301a607b415e85511682066c03041ed81a6065c507801d0bba0ce42a3854f1316312c39c8239084a0d240f6825904ce08ac50f8c5083db1c6c0c38a3d06b1065e00e85dd182609f44c58c350472151c625818b0bde0964130819718a1005e069871b002e088402f81a706360a1c7ee80ae833f07b410b8bd718360afc0cf827d1825067e0f6874d1f6e1d5c0cf8277054e05840c48185030629fc12c81d5189a15fc400419f867200742ee85530dfe15440cf8c4c857f085c60d8bd70e9a3edc3ab801d131630d411c854702c2312c0c4818b0dfe304c53f8c4c842f1d343da8755003a177429c8005182616a42ba9007188a312c62887670c72262c61a815b0472028c2f58bef084a2a8a0f6c01d1f5e08bc13b898b181209640f68ad71825007610b801d189d0af655b819100c10ab605a81c708910a9e13b8239042909f60f68c4b0b5231144ab800517ae1de41ba802114ee30f45fe822593fe2a0a0f6c1ed18a216a4622827d08a60d74112801d0ece313a13ec01d189e18e450d87990d9e187c1308c2a83db11dc1ae81ed044b14d41538c3d07a2306c5788c4c83db0074627827d0ece31120cbc94d0482284200ec2ad182614ec1128bef0006065c4b285a9188a034c4dd876b0e5e14d400e815f031201840c1401d983630ac0cb85a9188a26ec3ab876b044a2fbc06982ad03da013c609853b0006) (ReplayFast.packedGroup 6 0x1a9422c840f094a133447b4055809a030c06b844100150136015807f009a141c47f85090a0a015445a84b9063a148c47880750b2a172c47c4075805601fc02a88b5009a141428484b90602238418d850711fe00047eb82f709fa148429f852709ce002c027809110321c84045404d8016118c07f808d005601fc0268055116a002c00080750ab602ec1c2404d88c603fc015807f00aa22d42dc88ff0016013c000840107fe0fec310882b11f23f5c053804d0dd2199c04540a791de05640ab802f0396228a02ac00b0002075402a80bf16b201ea02ac1d5001600ac03f80551086125405d805d800201ec24e850501fd0156015807f11c20bb40ea800b010615040ab80cb029609bc0608b9b027a297c47f86bf08c603fc02a805d099e09840bb88f7111613b403b846f0c5e0cc46af81dd03ae3f8c40d89c3057206f413e88a280ef00ac03b868903ba3d8425b8dc080ef3ab40ee8f3c80bb00ac03f88ff03aa002c0ac8055099e23dc6b88acb0b2e23c41ff88f880ab000429f82ff078e101c03b403f810600ac3ee829d05423aea005c03f0016015402b810b0185015e282881280ab00fc7b7800a807f002c01f850d023900fe02b800b007e029c02a8c67078600ac6c68e0300fe000429f805d01c214b407f83d51b0e078c15940a7807e002c015854102b207dc2d5839307aa03fc24a84a10769015601f80570016029c02a800501510156015807f02b222d43d481db0a1e10046bb805d07aa079447b80ff1ae6125424d8054814f015c0058083005601fc0ac8c7518ca0a7c45a81dd18e20f541e2805d01fe079447b8495093631ac02ac8f5082223ca01fc057001600ac03f815901c600fc45a80e500aa31940ee80a718e1015607280e3005601fc01f88b500161ea40ed84010256015415a40e5805601fc00583bf007e23dc071805718ce0cc43d4805508020ad201fc05701522bd40158057007d038e0058159014e07da054c083005605645178e02814f0f6c1e482b480af002c041802b00fe150429d815900ae0a7407280a7077e0ad447b840107fa0fec476834f11de04a4071885502461ea4326811f015210847e388f2824700ac03f805701060a74053800b077e23dc07282b508020ffc47c83fd0a760fec1a788ef0252048c2c780011fae13bc071885509aa20ac10886c5029a0f942a081c311460b7408f8121015200a421088f30ede36742138da6824720ac015815903ee22d43d48123077a0ea425b8b17193104a6072811d817202ec83240a7801603942a080a71fe20f0c07f40a781ca029c15a40e58106015c14e800b005601fc0ac80010a7e148428284ff0a1a015447a88f701c6215407283d5074207dc45a8129082223cc054844b075e0472094c15906ee0d9a072c02b00fe020c14e800b09fe23dc02a812b01ca27bc25a894e81cb002c02a812b005601fc041829d09fe23dc0028cd70966369a02bc083001600ac03f8e0300ae03941df82df11ee0a84092c0051959039602b80830016029c02e80e505420ad40158cad0016056428683d503ee0df428783e910d103960058057014e0174701802b00fe056447b80e101fe0f540fb88b501ca12d46c58ed081cb05641bb8eb481c3125424f835a80bb13fc02e40a78056000429f8523099a2ce202bc00b005615047f8805501fe015c1e184ce80af002c2a08ff100aa03fc015807f000214fc59c812501c6029c02b80e11f2e084c42a40e1919a21ac07288d6814f020c015807f02ae288c6f68ddf096e23da02bc5410842020c015807f046e08e402b82a111ee215425b80a91a35015e0158d29087e3b4a02ac5410f4500fe0418159053e31d40028d7880170ee4015807f007e23c400580010a7e0e7c1d18055116a015c1ae405d805615042668ff101fd015e0ab820b075a101c0e6882b1146015c05340558a7e000400583a3073e00ac03f88f1007e05640ab81f70c9a416c45180550b5a0174202820a80ab0004015807f20a63f5c2a081570a020c2426682891fe220ac1fa8055014d0176000853f00160e8c82983d10191002e005803f076205aa005c001005601fc0948fd711e200fc0ab88f706ba125400585070a6603fc07088b500ba04c435a86b90c460c6c18e83bd070223bc56f84070806139400a43bd82b20de46684131892a03fc29f85b1171e130a070c50700023f5c478802b02b207dc2d286b70612163c47c8623051215ac47d83bd1055002e01f802b00fe23dc478800102523f5c27c815911fe0f2c17b81f71ece0f442c788e101222064390800a812300ac03f88f7010615040ac86a71fc6196c30882610c2a23f453c88fb01221082005c1590c9a0bdc015807f011604c402a80e110562154005800915ee047a1dec88b00aa1702094c03f01760d72092c5410176108a01fc02b00fe0564000853f025204941f3803f0b6a0ef44788fd7116a2b2c1f588f71ae20fc47688ea9096e361a1f8c02b00fe076c6388cd113de33d21f5c02b0a06133a01fc1590a7e07dc01f8b2a877b0f9c094853f077a16d41be43e78056294c061853301810ef6041802b07ce380c1f582a11d5e32b46c583bc824b04a4041802b0a7e049406180c1076214cc1e885b507960df41f383e905420fae6bf8c670a1e0ef21f4ce03005636346c580e511810f9e041802b02b20a7414f8dab1af2)) (q (ReplayFast.packedGroup 6 0xaa200ac009005604ec7a7804c80172cbc0328009001604ec07f840100260054146853b00ca0024005813b01fe0ffc2b6840100260fec05d8541017218c409c802b16ea0b6c00a8b1102b2055c02e81a7043600b4628400b80ca00c4005804d01fe100402a801480630194004853b000200c402680f901fe0ffc200856d002a0176032815902ae069c18283251622081a018c065005614ec0ac81570062141407f83ff080215b400a81a7063a0c94157403180ca00ac2a0853b02b200040ab80c905f2043c157805d0c5a1fb419282d305a20b54193860707f610042c68047005a069c01880d1110d0196004854104a60ff4597832701fe18b409d81090099017601582cf055d015620085e2809b002400084ff0a1a040201fc45d0881002e015831b06460aba004c03f00160024038804d04a6030c24f8440809b002c5af800986b20174039800903162c7c026400980ca002c0008009027e1d92004c065001201a429082c480132244032803f00e60024005804f0106055c18c831b063a07c4180814106120df4444886500aa089c130825b1ffe2564443871d0aa61594127900b112e17743204069911e000429f839f112201942908009010600ac0348075054201da03ac0751afd01de75780758702224c1d8811a80d3223c000853f073e224403284e7007e0024005804f010600ac14c829d053e36ac1c0889307620fac28084b910ca226c2c78eb901ee0d8a033cb4b016901961ac8b2f16d9017600480830056055c5118a9313f5013600480830056013414e829f1b6d015644a889b0b2a2242026c009010600ac6c182a11d8500fe004800b000214fc026803f00f616c402a837d00ea095a01fc00b07ba00ac02e8067099a2304004805d00ce00fc0058441038e22f42088463117d017600583df0012019c01f805d00e600ac2a0837d0b2e164c0ee806500d213341ad83fd1a9a03fc3f6849701620602034c06700160ecc28583d7066224ca032c453001200fc005853f0a6a2c6420c82950661017602e806500cf002c01585410a7e0a54220845d0875019602e804d118601cc004800b0a7e0a541ef83bf06fa01a4498405d809a002400580010a7e01ec2d8891d00aa0df403a81a2809b013403b835c809b019c00583df0016019402e804d00ee03fc06b802b0a821fb406282fd06560ab459240778016019402e881280e700240418e03053a02a2034c1dd0661019e005806500ba000403d828b01fe12445af405d8016000402a83dd00f50136005805d027e134c005804d00cb00041ff837080bb002c000807b0882124c197404d8c4e03fa004c009009a285c0054009809a002c041802b00fe150429f8157001209e447f805d116a1c5c2d085b505ea03fc1ec806708f20efc41588f7029a080c03288e1017e0bf447a843b04d60a1413f8d5f11f60c4c04388cc80cb00ac03f800904f223fc026853f00ba16d400583d9077e23dc27688b500ce20ac101814d0e2e168407f847905ea16bc35f858f010605640ab806504c2096c0bb8fe31116205440d84d30446402c4e188fb0c8a190c2a98235034e0a1c4664065805601fc004827911fe013429f805d0b6a002c1ec83bf11ee13b445a80671056080c2d087170b1e013c06a812b0c2a0d1447d405d805601fc004800b00e223c4032882b07da013c000805d05d20bf42b38fd9050a222c47d820d0dcd0176015807f0012002c03888f104f223fc026858f009e238402e806901fe14ac476846311ea1aa483483c080d300ac03f800904f223fc178800b00e223c4032882b07da053427b804d0a7e16b435f858f009e0004204840511da0e7c47783eb11ee13542df8209091623d405d884280bb002402ac13f00150026015807f00aa23fc00486b70a0e1baa004c02b00fe015447f80011fae013400588b500f601cc24e83d907c2168c19383bf141a23e423c88f7040a13bc015807f11c222d4179804d0b1e002c0278083000204d438e871f20561d240f3825b02ee222c00480cf1fb10156000800b00aa01ec02683df00150156000802b00fe3f5c005804f02b2015402e88e101161c7481583010dd609a405e82851fb223ec246877080bb0004015807f1fae0bdc27d8699009a163c005804f0a7e186430a808b11ea23ec3908493050a206402e8321036201a407f84fd15ce024202ac001005601fc7eb82f709f601342c7800b009e2942026c04d00aa0d7203ac02b00021ae42dc848280ab0134005802b0a82015403a87ed0c6a16ac28587d70616127419d80fe80eb01540268f5d005601fc02688f500aa238405888ff0c3213cc35f808d00ea002c0278d4d11da11f406d81f301fe0efc03b83e508020ffc1fd88f7116a20ac47c88ef014e053410884d50edd036e02684a1018902c628586b4811b00ac17182f10fae23fa03ac02b00fe015447d80751086013447a88e10c2e09c423f800b010603240388067116a20ac0a6808d00ee080c04381f30162233203bc04d005601fc2a083bf087604ac03b88f68163126c06d408d82b2055c6eb8e2b03ba37aa043c6c3047208cc5344075809a3e1a02ac00b00aa019c18180b900ea2d740084075805601fc02688f50002015405c8fd90902002c03888b506061f5c47f82f509e6019c41582030a1a013c2a086110fda353447683f7010e1ba4058880f0f4e) (ReplayFast.packedGroup 6 0x446217842d1a7d029611b80a4821734fc4e48fc082070aac6c340e586e60952071c2ab190903861558de6819f10942088102818700145e7408999b225fc5ea408388c6035c1d3407f805a01fc30e82ab000a02240a28ce880ff187458e40798afe038a026cc6b01e22fea00fc36d15ca0d6422983bb01c9006e026801f1b5236142c28d651b2a20240c48267132226345fe801b19f501366d4810b0186013403c8d6b1b32036c6e282390222007a03cc01f1b52042c061804d00f201fc067801301c2020a067c10b009a0ce44be811280ff01342a5807e810733f44c68d9a80ff03540264079821636a4061804d003e01e403f808317321a446c98fb31b5d020e5cc8d8080ff36a400f804d021601e403f8d611ab2356c6b68d6908da1bd40678fef16063e2c01e8cf71ac63f343004079818601e46c08db11b263df47c080828227103c00f8da9018601346b68d5f1ad2045c6b185b30d3e3f2c67b83bb0226135a08bc36b012a33dc5ab89b480270db41ac8ae501a6004c55184730802110a088c7cf1ad5042e6d48d651b2a007c026810b1b7608e405f87ce821702fc085898d19f5042e085854b017e0b04223836906a63df41d2873f02aa0eec162404d9aca01346d0406583362d042ba8375163e15147d28570809b013400f8da9017e14d46ca87cf0ed608c411b8425201a33ea026cdad009a007c2378064809b01346d640838b022512026cdbd1b4236a400f80b11aca030c382872f0a6a1dd4026846d0dea03242ea835f1b12020c3888d8719f207bc73f89d502861c52049c0930d8d043e396875513560582086c19b1785020e6c68d891af6020c11c8706803f007c6ba40e58fc23eb41d28425069902460788af4803f007c0db8090803f0244072801f1b5236fc253869e81cb36b40298090803f007c6d040e38316285200fc01f1aca36a46d9818b017e41547db815f0fd200140788c6e803f038c07240018002007a085c001167904260009058820f00044b5410580021b8207dc001169d03e6000902e81ef000480c40f180023e12001c001000503be000854281c702446d480bf01c600146dd8001085a415c63783a91f0a2ff2072cdad0122175c02640e380022d3c0824091812235d2046c08d086903862c08fbd148e0db407040cf88da0d247c840919b7a033c6b280911b52036c05f8dbb1b661c140c5872f207a42341af818b1b0a33ec002899101a631bc0788bfc81b7152c06acae506da1bc41ac40cf86f602466d08091019e36a406a8d790b021d1206ac0d50122033c6d480db1b7e160425890551f7a14d47db8f8d148e1e241c58db30316057c0dc80e106be0cfc1d280050fd50386070835a81b736a46df85811f7a291c06d40e188a641da06dc56120ed035604880cf081e36a46ab8d5f000235b42c085350f120e2c5fa8f85140503461d490568177000405d40cf9b5202446d680c31b0a032629a87891f2211b41dd835b0a260d7c2518fa1084a0022061c5810b0a3632060c46d00a902466d080911aca36a46d98d75017e1c1429a872f0316057c00281b90f4200a44f2877a812302446d08da9018236ec05f8290818336a46ba8d85017e00140008535169e1dec6dc83a5075205140dc87ea807f00fc1ad40bf8b0a361205dcc691f0a2fe2058c5db009902a60d4817e814f07540964091801a36b2047c43104762e02046c42500b9022e2a687368037000400180d315a2006c13280c108ea18a2043c42d04721dac28a4083830606140ea8259025e1ff4083400b8002152c0698003088e0d4c50480b505b2002a03ec36d06b63f142388562803300042a785f301ea0064001407b86da005a03bc453008901d60d08b1f0d9a3f8436580631f2501ce11b842f1fb501c638d807115ed005e38d8af7002e01c61108281034d005e000800315a2293c239801680db293c315871a80d3000436d40658002176413382b1139618d42a185010cea133a02fcad10e2a0c0c1348243007205b2019c33706c21c54281830e8023000438a80d300062b441818011206209a402f80af065600cc4b8405d8462403202ac5d5208a043201fc03f06b101362369046809310942518008808f11dc838811100da1c52022cad10e2a0c0c077835c8077090c4ad4031831240f2017c0ff20ce1462016c001068d00ae000836d20a2000a00ac1e11499002e01d8120801311b420e400180020dbc017400180160d74000849518a500060058009000202fc1ae40098002002409d881301890006004802b000200b407d810105a60052016c0c3005a00be0058358805b13f47bb4015855e0be4060400b802a00b4005802f0a0a124c7b680fe805f0d6c00ac00b04a600546a6402d80020d6c05d8009005e03ec07c800b094201f4069850501fe0fec29d800b0a823bac016860d16ca023a017c00b09420d6c28280ff08020fec05d80090a8214ec00080470202011408b811505ba0b8416c8eeb0c1a00c4199802e808b002c250835b0a0a03fc20083fb0002055c10380450091011e005835b0a761bc4142802b0a820b4c5b18b6508da2bfc06987bb14810056026801505a60152017c827113e00bc46840318056055c6048c2b0fde2fbc11b88cc805b00041fd8401008e002c142800902b2055c12682d7059e00b407c8031182501560048001027613fc07d4031826e)))) (q (q (q (ReplayFast.packedGroup 6 0x194c7b1819880f306fc3a94073846e269a034c1bf1f7501461bf8051003616147c883bb0ebe1fc477c405188da161437a8f9106be0eec07b8b0b173230a45198ed8807f0034709401d8eae3efa006c00d00fe00fc0288ea500a200fc00e800d00e63ac42ed814117323de42368e97094602945ce4051803a003403f803f00a23c8c2ed815f00e63de423684c50f86413c00d8f2f15f63cc2028c07301f201442c2803f02be0074006807300fe006c14e80790bb601a203cc0471f863d2a028c07301f200fc0af801d001a01cc03f801b053a198c7a385db0246352403d8f7908da0b942518a9b1a6900fe03c85db00e601a404d803f00a201fc68d409b80f2176c01f805100e6026c034c43908d211b4034409b80e6176c0af807f1ef211b482784c50f86350400d8afb1a7901e6039801d00fe00fc0af80f118723a8c0c581bf12fe01e43938f270e621b3c098858707be0984053902c807f02c400e8eb300a2062c0af801d00e601fc2c2803f1f863f2c3828731021606a4816403f826e161406e829d0da606fc01f804701e23122028c0b100a2026c00e807f1d45026e0af818b128e1cac7d38315046e0074039807f0e4a04c42368b61013504c67948a171e4d0146058815f003a01cc03f81370316251c3958fa70e523e0411b8eb30b0a0142097c57901dd026e31f801a80a30a741ca805080f703c45f6406988820dbc1ab401d803a057c039807f0006008400d8bab003a01cc034815f001a05d40978156803b057c034809b03160034039807f000603c4010801b00f60a74098801d01a904c64bf81bf0e521cac7c08fa7026101ee0ba836d00f62d9468d814f1d59026e039800d02be01a403f809b01e205d4097807b027904be0ac812e827b2fb409a8d1e814b16142be87c31d7d026e0aa8ea480d301cc04d806901e230d2034c0a50136057c006807302ea04fc2c28069025e08c40788585027a2fba09fc09b029601ca052c09b00e601fc09f409b813604d474c8073013601fc1d480a514ee1f0c1af8453067e1dcc52387c1026d02960af809b014a062c1d487fb026a00340ba81611a46005c1af821d209905861d4807300fe064c09b40a5826a003475e409b82c2062c0af807300fe026c05281bf12fe1ca43958f811f4e04c414e807300fe04da098c22f02fa06ba052ce9314ee1f0c50b835f08a63ab45318261029e10942f7805d1a35026e0b0815f00e601fc32c809b12fe08f4396872b173e2e8478486f916323e9c0b28d3d085e0294098416580fe03e400d804717663cf20b0c00d00fe3cb20afc07f1d163b9c03980f1026a30aa0acc36d14ee278a0abc07b1a4105560788c3b047a3cbc1b68a76829b152c755414b81e2306a0a0c0f1183104de07c801a808f011c0014067826e034c0338a4e824708dc034c5850271003603980f9001900fe0788bea801b0dec0348073001a0dd401f8f10810f08e409c400d810e003458f83bb00e603c451b806916e6048c18f810b0f1627f414b412396e641f460b410b8e5e1b643cf408780d201fc0438073146e01fc0348073021605140df813e821700347934087801a3a8a034c37b010e01fc00d814d010e01fc00d8073146e01a40b384b3021615f44e2410b9d9a03c47e983a9183901a62e989c50af201a2043c07f0036048c043829d00e628dc7ca80f1187e06fc0a28f34810f01fc749807300fe03c460a812300fe006c039814b163e0dd404381410005021e088876b13761d5437d810b010e05ec577414b8296174c034857902a304bc68d41239d1601fc039801b0296048a0a6c5851389052e0018b1f06ea0506031871a82470dec0a58a370966050476e8b1f01e207741dd8123184905062c284b301e205041d4814d1fa210bc698414197ca10bc0a0414d8b0a06fc1c58f9b206d052e6968ed5085e052c4f68ee8829715fc217816482830dd4585845304ed04fe0788c3c81f7278c7fb409f88a60d7c535409b80fe3a9a039cb1d000a01cc03f81170036027c04d80f7026a06dc5ee409f80fe045c00d8073000a2c740908261013603dc2c28fb1026a04bc11c809f058e2f6a04dc07f00e6001404d837b00e5027e07b8bc480e701fc08b801b0242001404f80fb00e603dc09a8bd080e7027c03f81170036048400280fb00e603dc09a8f7f17a901ce04f807f022e006c090800501f616140398135025e04e411880f70b0a05d45e2813d802e034c1af9033016901ce07b807282731c1409c8fb0825f08dc4a5817b1f6101ce09a8b0b025e114c23b8bc517ba09840394135837e161438289910db205e415b40fb81f6333409a818b0a22264207dc0fb001a332a07dccbf01f604d607b8bd281f706fc0a28cd101f6334c51a817b010d027e0028135027a327403f81170036027c7bf8ca0813f01fc08b801b01ee04840ba8bcd19460ea40c587fb18b2005c1af809f209904f60028c9d027a0034650413d824201fc08b801b01ee1df40978c5882731cbc0bd8160826b001403f8c9e82631dd458c83430682105420b84e909aa11f41f78768825f2c7c1ba812b8e3625cc57b4129885e27aa091c1bf08f504860028cb6822f02c408b411f88a61c5208ec325202a386a08dc46d0e29045e545807f000a333c03f8150813705d46668cb103160db400b8b6518ba053c66a407d813601f2089c005199d) (ReplayFast.packedGroup 6 0x1604150805b9f7a3e8c385805b01d105c625b816d80122ab4004866d1d75055608b815502da05c45aa8cc882e33fdc2c0830682db002415e4155822e05540988ff682ab002476b80091e2616045248e948233161471b4117823205544e2858500ca045c71b4155822e046400480651cc9046608c815502d9059e0b38c7a82db3fdc2c28de482ab04640aa8ff70b0a003471b415582aa03740b6416f92be2eea0b6ca0f1cfe043c1928083010b173c042802e82ab04644ff8ff6807b00f4212815482d30ca474c415581a61ce208cc0091dde04640aa403d889e277401e8a6e823300247098169001a00247328a0f1cfe043c08c816b8b0a3aca08cc009131a1f3c0198d4504623114069811882d300340048e6500123d344a88eb282ab0024788415380123bba0a5c0091e2227f43bd41439a860c54799400988da0d740048b2f088104fe7088eaf1e86054c621411b801a3772020c5830081043614d8c2281db15fc2c181a505563c7a060c3a9206902ce0918dde8163407475540798a9e2b52029c147021900d67578033184500c655b819100c2000a008cddd1a3226347414009801200c401a801100a63352008c035006232c40088c8d193e02c466b829f01d9014668d823b1d5500d600280311cb6004601a8b990021007615189f4802300c400e801105563b9a008c01d055600c40088cbf18fa014408d813d19ae11b41ad80c101660d7c6698c5d0ade01e208dc031003a0aac0088c7d0162030421b813e80a300c400e82ab0022163c00d8051027a323466b82a11f22014c52280ed886e3f0a028c01d0556006c018801118fa3e4405880c100a2335c6698b77054208e412c85ef086e327c0c48a28802300741558031002237f4236835b016203041af8e111c1a03b408d80b30286341208dc031055602c40b48e1081db00c4155811b055600c40588e1100360a8423689d5074e0304706835b06be3e446fe805116ee096411787550eea1c440698d04816711b402980c106b63e44833852b038e127c5748715206203b40594011803a11b41ad835f018200c40aa80b102960aac0b7829f0021052e155814a82ab055400e865902ae030401882ab1d5608e44d787ce82ab00c400e816b055602c40b68239154e1f3a008c05302aa001472f8faf0eaa1dd438880111a2505be0028e3082db0aac0608f4282d70aac0588eae82d3055c6ef41658af605920b3c0051b91059614f8a3a82c3376c7f78a3a82bf160c54e401d803a00262368b531f22000c1e7839908aa00220accd6d002b37b4511801482af160c524414f853a00520a1c23b00f31c442198660803b01e4018814f00f200c40f5801d00f200c40a18c8d19a22f4c11e8c9e828700c403c80b1028505560028e46829f046c63e401d80f200c40f58079016200c40a78c8d19ae334407b857b00a6006c3828cd5054200720a7c0310287052c0a18031000a397471883790f91052e0028e628287160c555413f9522334a03cc03100f202c4029813f1c1637c463e8ddf1c22383c7c8829f0776167a09fc053006204fc236835b06ba2d4c1af83bb1fca1074212814b028632fa0a5c3410eea052c7548f3f03a230fa0a5d08715e23aba0a1cf091e1a0c44787413f984e3bb47748e850af60a9a03cc0f708da0d745a98078827b32340068c7c823700146e640498b0a3a62008c46d02362b447aa8fb9002100c60588b9900620dfc21b80310092330a09dc36d0be602040018407006e418a09bc0b702e23ed40b9413382d2342a098c5850b023a82091c5811c4d00c60028030821f02b40f4820080a31c8c2868e7f028500ce1d489f0806302c402980310066014406086f51f220d7c1dd80c900922e647708ee31dbe3a0c31c903d20aa3e8c0c487b5094606140c1800904b2075421281ff05ce179a064c5850b023a42028c03500a100ce0188033006a03240608b991d42381410c8f20819316040608b99149237745488e9c806700cc02485850afa3b447c88b2f20cd01e61f18fe50e4601e201ac5a90e6d00c602980b100621d7c73680c1006a3934062c54f01a900d673b8e791cf616042d486f50a6a000c1af8775207a1c440c48d17006a05ba018c0b100a600c474080331732394a019c581009100c606480310b022e6472a403180a21c143ab80c90ebe0304091810f006200cc01e86390189048e5cc8dca821f2e6471d40c588da08e4577825916ee031413c824114ea1864538403397323942018c46d006600c472840c98092029e2c285811c7100c600b801106be00c2024c5350f121dd4236835b1f220d7c1dd834100920e3203ac0750005020e290808280f701ec32740a58a9a3592006c15b0019015629c87c680a32e643af805108da0d741ad805507760d7c71a8ec31d2e3b042c08a3318323a246f1837f047232ec00d82a10fb21e24087409b8da601660df81ec80a30dfc028846d00b20d741dd809b0036289405280a716163882053c189053a11b402a875f09563d6a052c7d9155e1e1c0ea8fa70265026e5cc846d06ba0dfc04d89d5165e00ba04dc46d16a63f941f1813b00f3046c196405988da01441bf807900361d7c6e88e731f2201541dd829d096e1f6455787870e163e9c0748faf00b2325a03cc46d00a216143af8dd11ce60a7c04d8e4b01ee0b9460880791ce1026e2c280c880f7)) (q (ReplayFast.packedGroup 6 0x3d140a183dd088501761b68a770a9e152c57285350e0a03c42298b190db22a5c043800d027d013e003803b00b601744d780c502ea001409e4037800a327a003c03b06da016c01b8a77000e018c718857f1cb9001e01d803700b6001c031806a800f00ec1b6803700b62d941b68a77009e018c5b78b6b1c62398472e829d101a3ea40de81bb000e097412f876080d738c403c8dcc806f00ec06e805d06da002406f835b06b2141400189ff004e3dc42af803680bb00ec066836d01ba0d6c1ac84530006009c58080378a0a0db418b834d07c600dc0e490668077016c01d8ee6808310bc15089c68077017402d809f0082021407380ef007601ac03b810d135d01de0018075019a10b42bf805b00ee02ac0768a770f860d7c2298a2d0f3903b60028cd481572a845d9407782ea03747978f3d04c202ac0d680771a7901ae02e809f0082016c04280e7007603345508140807703bc2bc805b1c1200ec0868a3f022d00ee2bf8579007603b44d7403b800603340ba805b1e763d0413080051766334c3a7875707be1b3c502812d1a7e07c4035803b04d2293a077c0cd00b603740a380ef1d560414023810d1a360e0c757410d8bae04ba082c003019a016c7568155021903be6ef857901da3abc08282a11d5a3efc1308ad30eaa0e5c217870d1a362ef406740ed8af21f4a073c09f02360102042ce9301da15fc0068f091bfa0a0c50e80751e1a3c2c7828261000a2ecc65f874f032e1f0a020c09f0af20174066805b01ba3c1c04280e7053a03bc0b6842d02e201046e685d700ea39840018e590c7205e4118823b02e600e46894179958208b20b8c7371c1105b62bc80e701de160c0b6873702e105b670885d3177d0216066805b010a05b20b8c0410ba6397a0b6c579135e03bc02d85d31e6d027e04f878f00b63a9a086c0cd00b60374756804504c2023c68d409f813e017402d80e70cda2b546e640e79c621cdc6ef409f80b60334073800d013e1e3c06e8eaf054212d47e18ead008e2bac68d409f80b6039c749800d02ee3c3a042c5690ece38c43aa83aa80bb0174042805b019a043408d89a3000a27fc2888a77013e1f0a0a0c05b01ba377c4aa8bb30281055613084530359046e00689ae822f3aac2c18f42821b26c4749800d01d9017602e805b010a043408d8116828f377c03a8ea4828334140238e0e82370a4406641178f1e377c2a68eaa810f377c4df8e0a80bb0214043808500b60434066805b042a062c29a894b0ed6017409c410d936214e4004800d1b3e3c3c1508fc31e1a3ea433582590d3205e2042c05b021a396c4ff8a0f1cfe043c1928b2f028e02144d7410d81ce033402d89b10a6a1d9c4d140fb838a12bc55f40e780b6033472d80e70cda3a4a02ec42500ba34ea073c66d0f9e14d44c682310ed609ec68d40cd80b603260048f2480b7016c1b680c9019a045c54140cd8192016c1b680e701f604347b8835906b62a0c06685850b0237940068eca821b0db411240fb86da046454140e789660db400490430652037c1ad83591506152c22983bb0a0a27fc20c8de51d8e3dc43cd80a30e7e3fa41c38443178103260048eef00b60db406483591ee203542a5835b019a00240b580e71d660a747e18b651c323ecc7a940e780b60db406483591ee20d6c066800901ce3994004816b0cd9039e00480d502d6152c6f08e3315223ada064c15300b6031402d80c900c600240738155001205b2073c00902e200fc2be8dcf1c66002414e86631cd20b1c55a8d1480c70db41ad8359000601bc0318187017a0202064c00916e60324177829d01ce3e0c1bb8cdc8193002402d836d01be0d6c1ac854b0a0a0f8c00981d280b7016c064811b00ea03ec1ef8a770f860d7c22987c10f321e5c7c6817b01e23fdc2bc8585133604340f68141143a0a0c60f82cb184105ee0248ff682f311dc31a411b8192016c07d8a770f8607bc1af84530f821e5c7c6811b01e23fdc2c2833f0752306a08dcff70b0a04c408d8e2e81f703ec06441778d3a05f43644171807e399a0b6ce651e9a28e47594169817a0d72064c05b00123c44078800902d600240198c4480b7032402d8ff7022f161474540c980b6054a03bc45300bd016e08b805b00ee0324002846100ea2d947fb836f086e05a431d40c9822e03240b641698bae0a0c50e86ab0faa0d540fa4077822e032402d80dd02d205c46498ced02ee3fdc03b843682ef33a457d8ca482e300140b640778b0a2874764858500ea3af4130858500063b1c05581ad00ee3fa20b6c1191fed05a60c68cc282ab16042be8f50822f03240048cdb000a002473240e7853a351c7c140c980b606440c280c901ce098c19484b3156e06440c2830104b21cdc2a68d2501ba002408b810f004e071455f8231048e08ac4ee8b4c822f2adc0c881850602096439b815b022e08ac1188abf038a3f9a08bc7550eae2c64542898f0afa282a073c1690193016c0c88a25014f0024759405b822e016c0a980c91fed016e0aa811702da016c7fb80a7000a10da02dc009031e016c0b88581096e0a848388b6507760d7c1c68f9f0f061e1c7c6870b1f4e200c1a080e707363ebc38c866880b700240b885810542016c6478fc319bd016e15084b70b02016a0b8c00905d505b608b816d135e3fda0b6c00902da33842c08009149232820b6c17102da) (ReplayFast.packedGroup 6 0xbc00380271b52032401b8e5b01ee056c39b8ab7032200c402d854d030a0d7c12c80b9136204443b583410eaa1dcc117822b148e0a4c1188417157e128c80d82dd01f900de0138e5b004e001c6d4802f01ee034c018403382560d62017c0271c1200cc00380271b5200dc019802f06f60db4013803b001a26bc0a8403b82ea005a019c02f0672009c00480331362037a009c00901be152c0094033805e001c0138da90066032401d80f70006008402280d50a96013468980a31cbd0136572836d00123f141ac850507c603542a5853708a60dec3198a0f021e0c940fe81c103122dec3968b191a762cd479b404580122fa406f80a30a96310201dc027000e36a4017836d01ee00ea01ec36d0077085c06a4033805e009c019803b0012346c06f80a3029900ee013802f06da0b040098e3080670024751402f804e00cc0038da9005e001407c8c7c8067009c0038da9005e00cc01bc0f9001a00140bb8cd68067009c0038da9005e03e401b402f804e396c0138e09005e009c019851d1a7600cc017803d000e009c6d48033005e15a44ff80511e6d00ce0138f06805f0324013c027018a00cc013802f003f161400f402f806600bc013801f135e00346f24033805e009c1b68007001200fc00d80330b0a03dc07c8b65063e00ec368826119bd00ee00286c919c100ce0178175000e006c004800300420bba017c027018a00bc0198585003e009a019ce37004e002406f836d06b60d642a580131f8a015a017c027018a00bc05380091cca1614004806b1c2500be0538585000e009c017800901ee301c60780df0a960c7c4d6801317d500be0048d732086006a013c02f006601940134029849604da013c0330b0a00bc01385350eea0014014803b0006008407b8602807729ec36f4029805e001c0138033005200ec5fe80050b0a14d407880451342315a022c0f10106000c0ba804701a6017c0498c52807700a4019802f004e001c01d8045003604d41d4858501a21c1404e8425085e00143ab8c8700ce343a022c03b000e009c0198045000a006c0bb80f917bd00a6019802f004e001c01480650012000c5fd802104a100a6004802901ee0014026404581ee006a019c033005e018c022802701ee00140018021195a01745e64033801200bc03180f7008a305c556803280c701140178027000e018c6c68091013a0ea45fb40638012001c6c04045805e009c001804501ee008403180050131018e29a8775000a27845e64045800e02fc0038027005e018c04885350eea01145fb812919f101160038027005e00ec0318fbd1f4e000c0698047008a114c83f87e1084a02d4118824b20523712031c0091b0100ee0138007003603e4002800d190500be01780270006008415f402f800e3682013c027005e018c01d80f7182601961d485850a6a1b7c3ba83bb100e266a031c0271c6d01761d4809c8077009c0038d74806b06fc021402f9c9a009e013802f0076001c39b801b006a017407b87370b0a00cc604405d806a16144fc80070e6e006c07b851d17de00f63e78535046209ec3b54035806a1cdc6f240358a3a00d401e85790b02201402e85d31a5101764ae816e807b00d40038737003603dc019898d17dd00d62b480070e6e006c07b803d006a02c40288aa8806b00d404687ce807b15a407b803d0af220142e98ec6807b00cc60d403b801e00bc00380270e6e006c01e803a80a3283c0698e7f021e045412480ae807b380407b858500d630d201dc065000e1cdc00d8ddd0e6e00ec2bc880500123a7c0988e970ba63a7411c86390aee1f9c5978a0f15b201ec01e403b8e6e00443e780030462034c05a80af084a03ac08f87e0805f0024013802f0e6e001c00d80f70076301c019858500b900ee0178737000e006c028803b13f2002407b8c44807703dc0048033182d00be0038737003600246ff802f0012161474a402f801203dc619806b1d29009e0038027001e35d4726811901ee07b41d484610ef6274473a89d7005d009e013803b000e295c6ba4049885e345a01dc0070076295c00d403b81e2349455b8191006201bc0b48184804f00ec01385851c6e161400380bf01ee07b402483a900c6019400489970bba1d9c22b87e508a60d6c7c58077132e10b42ee844f1d923af41db8639158501de4cb85dd00123b2475e8af904620912031c04900ee018c001407780ee28147f440778e5e1d5c81f8fe880c7019400380bf0092056c0318425201214dc06c89ff0c66043c1248115016d018e07b81ed07521f6c229835d06b60dcc83389fe804f001c0138d7501ee07b40198e4c804f00ec01380f700c6056c2a681910062061406580d304b200240f682c9067a049c4bb8d3680c7009c03180f703da00cc700406381ee018a035c70513221b64136406383da00cc382872f0db209d474c4027800e283c00d8ab70322061418082591a4a03ec013405b80b60d62007cb651012099c007894c807700240b5803a80bb00246f0403b8076001c0048dac80b72adc0c88b9480a300240b5404f892a052201dc0f7029614d2003c05b1dce001c01d836d00b60334004804f14ee014403e89ff00b901461b68a7713fe0dec1b6805d06a2018c1a8842514ee1c143f086d90eae114c0438a2706ae420c75683dd088640a41c4805080c7003421287e1150e114c25a83572106))) (q (q (ReplayFast.packedGroup 6 0xd5c22982c28017002c04a801f0556202c016810706da0e3c015842506961ee41ab84530fc2003c027401f803e013475989af004203e47538ff71b09013600f800b012a26bc026800f06da013c53b9055028a3edc7a4897f188d013e82a86d11f6e0222026c01f135e0254005836d004203e453b804d047a006c7fb8c3c809b41547db804d12fe30fc7fb8bfe809b36d47fb8f2e80430db406982170275007e04a817501ee0db4038806d15c1002e01a81071c4e008401a80f91abe002c01a80f900362d6c7098de51c1238941518f7d086a183c34f8f830e1210ac214801e807b002401e4045801201f2021cdcf0077014c00040378a9a015201acc83000a00046e9402f8f6a2be2013cbaf1bc9008609180b30b06384200bc0331949003e18f8eb28003004c0078001002e37ec63d82ab172e37e40848160802f0004007802f002600d408480210556002400b80271c29005e155801701c2359c028845301a60d741e783a6802f005c6ac8a23006d005e15581e1002e09640c3861b1fea067452740379ab212d406387f31bd500d600982ab0002003c6438e2d02120562010cc790042038a017c001002600541558e22802f160c35e4001800200bc0078017006a32f4658858300121d146594035805a32f40af8bce805f00c40098001002e00bc155815f185a0f34021402f802e0004007802f186200c60168012805f06fc00982ab00863c0200bce8b000300040ab8016803b1bfc6624017803a0004007801719ae0aac67a857f12a21bfc63a80f7051e2f7a00ec02f0002003c00e815705563d7a00ec1650afe00b4336870502120132000c02f00123acc00082ab001e007474d8ed10a3a348c0848103054212d40238ecf10161c0200ec01d1d9615ec29a87cf0ed608c4212900d0a3a348200ecea10af614d458c8f7d0e12263468c87cf046204246be82cd14da033c54b4001805e121c00480d515ca0db42a58359000600041c89051092a0e3c226400f803a37dc00e8cb7003a003c0038ee705563bec01a8062803b00bc1558031001e004400e8ce912a231ba019c57f19d100c60078011005e00c415580091e9a00240278031855600c40198a55003a02944a88e2280670aac7118003004a00cc4a8819f1ab900ce4a88d6880630aac0168031003a00cc6dc8a55005a00dc02c8adb00c900de00e802d0556162c42f851d1a96000c0698a0f008e09940348325032a0184100403392a200ea00ec02d003900c601682ab006200cc2b48c37146a017412c8293053a061c30d8da31fea131c012819d020100ce01682ab1e36315428e81bf1aa2000c01280d3141e00cc08e873906be25c4212818903f500c62bf8a9103c22934016829d1b7600762c584c7139e0094675400f9d16003c008802f1bba162c07082ab002a0114001802d1bc6009406380d3141e00cc6f5826506be00c4034801d006e3fca018cddd001237846f489df0ece073c7d040118012019a007c02f001e348401882ab0012004428e805e8023217c0084031801200c2007c009001e019e0188012806f096401b400f8012004c2c582ab00ce003c0698a0f04ca01a41928ff3032a06ac10040698ba607e4056818704921a4c2dd82d3015d019e59780d3141e112439c4065853a026a02cc29d00b22732031c02d1855017e75a8d1d0fbe263202ecf1b00d230da02dcd210afe352a02bc0151c59014e5dc801280a32a5c1cb879b04b23e0417d8186809b0a3c60040158b1e005201dc7e90085005600480150076004c2c58295009a378463f804f805a0c7c021404d803a38042568cff15e225d43b5404580a62c2c598823f0bf500ee00a801300fe374c018c48706da037c1ad83590a0a34942af9050803b15fc6f24015801200546fd80311ab637cc25a8b971a02004c6ed803b18f6013400e8def15761d0a01dc609002500560098045009600542bd802d14b2342401d8c7f02ca378201dc4b505422eb4601803b179101361b68487005a2b941ac8505009e03fa00ac04500960054643404b820e004a022c0311ac900f600b8e06807712d42bd801d03c21d0c3a0804b16323e9c20b80a10735001e1bf8006806303e4009822902ce00c45b88dc680632ed414f81651f2a31da013cb7d1ac100864a88c62801703e4005401f866a03a200bc37f004d004e0188ee7000f005c06280090062004c00b80070036000c0108a19003e2e3200bc0130062001c0018017007600f407b802100ca030a01ec0130062001c0028065017500ee0018d8f004227ca00bc0310026000c00b80211719005e01880071af5004e01d80c5000e006c01d837b06da00c400480131c7e372406a854b1c8a028c00b8d108027000c01080f706f60db419c80310012037c1ad83590a6e152c2828eef1d1600f47b886330026283c0878325012e07040408189019601142c2806b12f501166028c2f0dee2f9201ec00907c600f40e9403b807600c400380451db6365407b804d00ca3032026c5850e6e016c1af80c103d900ee003801b01f201142c28007003603dc01d8031009a38ec5b48b671912372460681bf043e0ea43bd872d0e86058c81d81b504e607640ef82bb0ec21d6c04e82a4809b03dc026806501ee30aa026c5851bde01ac612404580623a2a01dc1530063009c0038da90062000c0108112806f3ec46aa8fa08063) (ReplayFast.packedGroup 5 0x56c1bf801a80531534014405180a2390202cc059006501460288d74807f06fc01f404f8966013a02ec0f715b9003e155800e80a7000c72d401b80a6006a00cc42d00990006000801880b700047ba40598002042a02bc001027101560008f8280a700047fb405180022b52027c001171101360009056808f00047de404580023df2020c001144d00fe00081b2807300047d4403792da38da019c0010e09007e00f8b34805f000481a40278ed600960008534803f0004540400d800601fa000c0010006007c03f800d004d007e00f89ae8003004c00f8013055600bc01980131a4a00040c8802500722adc0c28ff5041e202401b40398e6e0002019c013177200be71b85851cb60aac71b857f1ce9008601d8dc6801f0ce4010802f0016003c083803300320492019c073027100be0058033005e350c155873d1aa500be019833906da00bc00480db10160aac79580a31e8500ce1b68aa914ee29f2017c003004229dc01a400f8a96003a00cc019002600b402580c280330064001804b006900ae08380348043000c702800b00ad0076005801480331c140df810a801f121c07a836d0031000e0098017005a0074001853700260a5458e4003803a004c03a800f008a0db408380f50012000c5c58005090e32ac6518f9d04c20e24654808f18b100667ce8388801f004c00e800f020e0062007c003003a004c15580090056162c017803310be016c010800e8067041c5c5402f8056007400480130a6a2c64002802f194a162c1e9863d14ba128c26080e51ff21062017c107194100ae001801d0012004c0178109000a041c015402f820e2802015cc9d195a32840208c66803b00ac00982ab0a6e0a5400e81090a6e0a54001815b0e0a1d5c0028c6f18be2554503402b8026042408382ab001e001456a810718dd00860118af2803f0aac40540038012000a00ec0050065000e001801780960482001c0070096007400b8003000a3284665857f05563372001c7050eae00140018ca119be332c0128bb318d5007600b801d000a000c6658025008d00760838f24803300145e6401780ea007400981090556041c001800b008e020c00c82310496007c010800520521d343a887570f6a3e0437f801715f233c2010c00518e62d44679401f965240a4002874d194600bc654401d8026000c0058107055604240238083003208c4079801f20521d5c002801c803f369478e814f198d00660698039061a02d200bcce5137e31b2005c00900160034062807f006a03e400d8027002e3fdc01f401780fe0034704400f800a005a005c0090032007c00582ab10163ef4523836d071e00ac212834b0f72)) (q (ReplayFast.packedGroup 4 0x2001c03b02b6000600180db0026001400380030012002c00a8001001a003c15581330cf1002600480070055002600480070006004401a80431cb603e400d4007818a000e00180071a4a06440188ab715ae018405e80d716a60d741b280128007006400380031c9900660038019000a011c7d380451f02000c029801d003e008c01080408047000c0848d748043153473b842d004d007e0018e408033001c00e80030032007c0128b19009226946ba401f8006345c217804d0fea2b7200cc007003a000c00f80f700ba00640268e77084a00a200fc007003a000c00f8e770a9a00140018050803f001c001804f1ae9007600480031cc9001e003803b1ba5001e0038005000200ac01e40079c0200d40118012800b00c400280070096029c00e80130556022c55b8ad71fce09640128033157e1d9c3ab823104563a3a003c005000638da002c005006a041c0038dde803b0024002801d1bc2031474a401d9d32001406a854f0a96008401a801d1bd2002c6f38cff003e114c3e1401d800a00740104023808e291c01183d3176e0d7c01783a5073a26da002c15b007600b4002804b194900b671b80131c820aac01b802d053e39ec6778e751926078401986d9007e00c460940378012399402f8e5b1c6e39046ba829d005b016c016803680bf) (ReplayFast.packedGroup 1 0x80070006001401987330012015c005815d015200e2005c0010006001c002805702fa089c02a40098006000402c8004800f005c001c003005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29410 : (runProg 6 (evenMask 217) (s29410,get4 s29410 0) p29410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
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
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h99 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29410 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3869,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1203 32),Z5263,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),Z6945,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7526 u54 54) u118 118),Z2991,Z2991⟩⟩,⟨⟨Z357,Z4246,Z357,Z357⟩,⟨(R u96 Z1444 96),Z5684,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z7089,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,Z7632,Z3155,Z3155⟩⟩,⟨⟨(R Z670 u73 73),Z4554,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1603 96),Z6052,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),(R Z7204 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,(R Z7729 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5064,Z967,Z967⟩,⟨Z1873,(R Z6484 u85 85),Z1873,Z1873⟩,⟨(R u49 Z2698 49),(R Z7427 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6980 u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7556,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4322,Z478,Z478⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z7111 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3232,(R Z7651 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R Z721 u110 110),Z4642,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1647 96),Z6156,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7233 u54 54) u85 85) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,Z7767,Z3465,Z3465⟩⟩,⟨⟨(R u68 Z1031 68),Z5104,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z1922 u97 97),Z6615,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2817,(R (R Z7448 u54 54) u118 118),Z2817,Z2817⟩,Z3706⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,⟨Z1333,Z5504,Z1333,Z1333⟩,⟨Z2176,Z7013,Z2176,Z2176⟩,⟨Z3074,(R (R (R Z7583 u54 54) u89 89) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4402,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5788,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2335,Z7130,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7675 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z770,Z4751,Z770,Z770⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6216 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),Z7270,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3522,Z7815,Z3522,Z3522⟩⟩,⟨⟨Z1116,Z5146,Z1116,Z1116⟩,⟨(R Z2002 u35 35),Z6708,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2873,Z7484,Z2873,Z2873⟩,Z3767⟩⟩,⟨⟨⟨Z329,Z4182,Z329,Z329⟩,⟨Z1375,Z5585,Z1375,Z1375⟩,⟨(R u99 Z2223 99),Z7050,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3114,Z7610,Z3114,Z3114⟩⟩,⟨⟨Z622,Z4470,Z622,Z622⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z7157,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z7695 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4916,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1832,Z6392,Z1832,Z1832⟩,⟨(R (R Z2652 u50 50) u51 51),Z7404,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3614,Z7851,Z3614,Z3614⟩⟩,⟨⟨Z1164,Z5197,Z1164,Z1164⟩,⟨Z2023,Z6903,Z2023,Z2023⟩,⟨Z2959,(R Z7505 u85 85),Z2959,Z2959⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3877,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R (R Z6954 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,(R (R Z7541 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z379 u4 4),Z4266,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1451 96),Z5704,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z7096 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3165,(R (R Z7637 u85 85) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z678,Z4570,Z678,Z678⟩,⟨(R u96 Z1607 96),Z6111,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R (R Z7210 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3445,Z7744,Z3445,Z3445⟩⟩,⟨⟨Z989,Z5068,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6520 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2719 113),(R Z7431 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3668⟩⟩,⟨⟨⟨Z247,Z4002,Z247,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5381,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2139,(R Z6986 u89 89),Z2139,Z2139⟩,⟨Z3037,Z7561,Z3037,Z3037⟩⟩,⟨⟨Z498,Z4338,Z498,Z498⟩,⟨Z1502,Z5744,Z1502,Z1502⟩,⟨Z2305,(R Z7115 u85 85),Z2305,Z2305⟩,⟨Z3236,(R Z7663 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z739,Z4666,Z739,Z739⟩,⟨(R u96 Z1651 96),Z6174,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R Z7237 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7801,Z3491,Z3491⟩⟩,⟨⟨Z1044,Z5120,Z1044,Z1044⟩,⟨Z1931,Z6640,Z1931,Z1931⟩,⟨Z2828,(R (R Z7463 u54 54) u118 118),Z2828,Z2828⟩,Z3719⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4094,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1352,Z5524,Z1352,Z1352⟩,⟨(R Z2183 u110 110),Z7020,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3080,Z7590,Z3080,Z3080⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4418,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5810,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u110 110),Z7136,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7680 u54 54) u85 85) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4773,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,Z6228,Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z7280,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,Z7819,Z3540,Z3540⟩⟩,⟨⟨(R Z1142 u85 85),Z5160,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2009 99),Z6887,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R Z2888 u118 118),(R Z7490 u89 89),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3774⟩⟩,⟨⟨⟨Z336,Z4198,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5605,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2228 75),(R Z7071 u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3130 u57 57),Z7615,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4502,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5867,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R (R Z7163 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z7708 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z924,Z5007,Z924,Z924⟩,⟨(R u99 Z1846 99),(R Z6407 u89 89),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2673,Z7408,Z2673,Z2673⟩,Z3618⟩,⟨⟨Z1181,Z5224,Z1181,Z1181⟩,⟨(R u48 Z2035 48),Z6909,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7509 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3881,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5293,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6965,Z2084,Z2084⟩,⟨Z2999,Z7545,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z391 68),Z4282,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1458 96),Z5712,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z7101,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3184 u54 54),(R (R Z7642 u85 85) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z697,Z4586,Z697,Z697⟩,⟨(R u32 Z1631 32),(R Z6122 u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2457 48),(R Z7216 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,(R (R Z7749 u54 54) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z1018 68),Z5072,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1901,(R (R Z6552 u54 54) u118 118),Z1901,Z1901⟩,⟨Z2789,(R Z7436 u89 89),Z2789,Z2789⟩,Z3682⟩⟩,⟨⟨⟨Z267,Z4018,Z267,Z267⟩,⟨Z1307,Z5414,Z1307,Z1307⟩,⟨Z2146,(R Z6991 u89 89),Z2146,Z2146⟩,⟨(R Z3049 u115 115),(R Z7570 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4370,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),Z5749,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,(R Z7120 u89 89),Z2312,Z2312⟩,⟨Z3252,(R Z7667 u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z747 u11 11),Z4694,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1655 96),(R Z6192 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2485 112),(R Z7244 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩,⟨⟨(R Z1064 u17 17),Z5138,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6660,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2836 u115 115),Z7473,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3758⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4134,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1356 u89 89),Z5537,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2188 u110 110),(R (R Z7029 u54 54) u118 118),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3100,Z7594,Z3100,Z3100⟩⟩,⟨⟨(R Z591 u4 4),Z4434,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1547 96),Z5815,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u110 110),Z7148,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3320,(R Z7684 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4825,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6330 u54 54) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2574 u118 118),Z7287,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3557,Z7829,Z3557,Z3557⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5173,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u99 Z2015 99),Z6891,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u113 Z2921 113),Z7495,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3821⟩⟩,⟨⟨⟨Z346,Z4214,Z346,Z346⟩,⟨(R u32 Z1420 32),Z5640,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u99 Z2232 99),Z7078,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3139,Z7620,Z3139,Z3139⟩⟩,⟨⟨Z653,Z4522,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5872,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z7167,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R Z7714 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z933 u66 66),Z5056,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u99 Z1852 99),Z6428,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2677 u115 115),Z7415,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3635⟩,⟨⟨Z1194,Z5242,Z1194,Z1194⟩,⟨(R u48 Z2044 48),Z6913,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2979,(R Z7514 u89 89),Z2979,Z2979⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3885,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1236 96),Z5305,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6976 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3018,Z7550,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1477,Z5724,Z1477,Z1477⟩,⟨(R u112 Z2280 112),Z7106,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R (R (R Z7647 u54 54) u85 85) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z714,Z4618,Z714,Z714⟩,⟨(R u96 Z1643 96),Z6144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),(R Z7228 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,(R (R Z7760 u54 54) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1024,Z5097,Z1024,Z1024⟩,⟨Z1912,Z6608,Z1912,Z1912⟩,⟨Z2797,(R Z7442 u89 89),Z2797,Z2797⟩,Z3699⟩⟩,⟨⟨⟨Z281,Z4046,Z281,Z281⟩,⟨Z1316,Z5459,Z1316,Z1316⟩,⟨Z2166,Z7009,Z2166,Z2166⟩,⟨Z3054,(R Z7577 u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u75 Z544 75),Z4386,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1519,Z5760,Z1519,Z1519⟩,⟨Z2318,(R Z7124 u89 89),Z2318,Z2318⟩,⟨Z3261,(R Z7671 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u75 Z762 75),Z4718,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z7254,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3514,(R (R Z7811 u54 54) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z1095,Z5142,Z1095,Z1095⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z6682 u54 54) u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2864 u54 54),(R (R Z7479 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4154,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1360,Z5565,Z1360,Z1360⟩,⟨(R Z2212 u11 11),(R Z7041 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3105,Z7606,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z605 68),Z4454,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1557 96),Z5849,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z7152,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7691 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4900,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R Z6382 u54 54) u118 118),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2647,(R Z7399 u85 85),Z2647,Z2647⟩,⟨Z3564,Z7838,Z3564,Z3564⟩⟩,⟨⟨Z1151,Z5185,Z1151,Z1151⟩,⟨Z2019,Z6897,Z2019,Z2019⟩,⟨(R u113 Z2933 113),Z7500,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4230,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),Z5658,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R Z7083 u85 85),Z2242,Z2242⟩,⟨Z3150,(R (R Z7625 u54 54) u118 118),Z3150,Z3150⟩⟩,⟨⟨(R Z665 u73 73),Z4538,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R Z7190 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3418,(R Z7722 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u3 Z942 3),Z5060,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u68 Z1857 68),(R Z6468 u85 85),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z7422,Z2681,Z2681⟩,Z3652⟩,⟨⟨(R Z1198 u85 85),Z5259,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2050 48),(R Z6935 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2986,(R Z7518 u89 89),Z2986,Z2986⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3870,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1209 32),Z5264,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z6947 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,Z7528,Z2992,Z2992⟩⟩,⟨⟨(R Z375 u4 4),Z4250,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1445 96),Z5692,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R (R Z7090 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,(R (R Z7633 u85 85) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z671,Z4558,Z671,Z671⟩,⟨(R u96 Z1604 96),Z6080,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),Z7205,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7741,Z3436,Z3436⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5065,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1879,(R Z6512 u89 89),Z1879,Z1879⟩,⟨(R u49 Z2699 49),(R Z7428 u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3990,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5368,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6981 u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3031,(R (R Z7557 u54 54) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4326,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1486,Z5737,Z1486,Z1486⟩,⟨Z2295,(R Z7112 u85 85),Z2295,Z2295⟩,⟨Z3233,(R Z7660 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z723 u110 110),Z4646,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1648 96),Z6159,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z7234 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,Z7797,Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1034 68),Z5110,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1923 u97 97),Z6632,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2821,Z7449,Z2821,Z2821⟩,Z3708⟩⟩,⟨⟨⟨Z289,Z4078,Z289,Z289⟩,⟨Z1347,Z5505,Z1347,Z1347⟩,⟨Z2177,Z7015,Z2177,Z2177⟩,⟨Z3075,(R Z7584 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4406,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5799,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2337,(R (R Z7132 u54 54) u118 118),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7677 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z4757,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6222,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),Z7271,(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨Z3524,Z7816,Z3524,Z3524⟩⟩,⟨⟨(R Z1121 u54 54),Z5147,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u99 Z2004 99),Z6710,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2876,Z7485,Z2876,Z2876⟩,Z3769⟩⟩,⟨⟨⟨Z330,Z4186,Z330,Z330⟩,⟨(R u75 Z1394 75),Z5586,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z7068,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨Z3115,Z7611,Z3115,Z3115⟩⟩,⟨⟨Z628,Z4482,Z628,Z628⟩,⟨Z1572,Z5864,Z1572,Z1572⟩,⟨(R u48 Z2363 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7696 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4926,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6402 u85 85),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨Z2669,Z7405,Z2669,Z2669⟩,Z3615⟩,⟨⟨Z1167,Z5203,Z1167,Z1167⟩,⟨Z2027,(R Z6905 u85 85),Z2027,Z2027⟩,⟨Z2962,(R Z7506 u85 85),Z2962,Z2962⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3878,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1216 32),Z5272,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),Z6956,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,Z7542,Z2996,Z2996⟩⟩,⟨⟨(R u68 Z380 68),Z4270,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1452 96),Z5705,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z7097,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3180 u54 54),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z679,Z4574,Z679,Z679⟩,⟨(R u96 Z1608 96),Z6112,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z7211,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,Z7745,Z3446,Z3446⟩⟩,⟨⟨Z993,Z5069,Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6528 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2724 113),(R Z7432 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3670⟩⟩,⟨⟨⟨Z261,Z4006,Z261,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5389,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2142,(R (R (R Z6987 u54 54) u89 89) u118 118),Z2142,Z2142⟩,⟨Z3044,Z7562,Z3044,Z3044⟩⟩,⟨⟨Z501,Z4354,Z501,Z501⟩,⟨Z1508,Z5745,Z1508,Z1508⟩,⟨Z2308,(R Z7116 u85 85),Z2308,Z2308⟩,⟨Z3248,(R Z7664 u85 85),Z3248,Z3248⟩⟩,⟨⟨Z740,Z4670,Z740,Z740⟩,⟨(R u96 Z1652 96),Z6178,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R Z7238 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z7802,Z3493,Z3493⟩⟩,⟨⟨Z1046,Z5122,Z1046,Z1046⟩,⟨(R Z1950 u54 54),Z6644,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2833,Z7467,Z2833,Z2833⟩,Z3735⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4118,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1353,Z5528,Z1353,Z1353⟩,⟨(R Z2184 u110 110),(R (R Z7022 u54 54) u118 118),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3081,Z7591,Z3081,Z3081⟩⟩,⟨⟨Z565,Z4422,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5812,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2343 u110 110),Z7145,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7681 u54 54) u85 85) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4779,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,(R Z6304 u85 85),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z7283 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3543,Z7821,Z3543,Z3543⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5163,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u99 Z2010 99),Z6888,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z2890 u118 118),Z7491,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3794⟩⟩,⟨⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1413,Z5607,Z1413,Z1413⟩,⟨(R u99 Z2229 99),Z7075,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3131 u57 57),Z7617,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z646,Z4510,Z646,Z646⟩,⟨(R u32 Z1576 32),Z5869,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R Z7709 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z927,Z5028,Z927,Z927⟩,⟨(R u99 Z1847 99),Z6417,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2674,Z7409,Z2674,Z2674⟩,Z3619⟩,⟨⟨Z1184,Z5230,Z1184,Z1184⟩,⟨(R u48 Z2038 48),Z6910,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7510 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3882,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5298,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6966 u54 54) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3005,(R (R Z7547 u54 54) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u68 Z392 68),Z4294,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1466,Z5715,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R (R Z7102 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R Z7644 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z702,Z4594,Z702,Z702⟩,⟨(R u32 Z1636 32),(R Z6124 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z7219,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3454,Z7753,Z3454,Z3454⟩⟩,⟨⟨Z1019,Z5077,Z1019,Z1019⟩,⟨Z1906,Z6558,Z1906,Z1906⟩,⟨Z2791,(R Z7437 u89 89),Z2791,Z2791⟩,Z3684⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,⟨Z1312,Z5417,Z1312,Z1312⟩,⟨Z2156,Z6994,Z2156,Z2156⟩,⟨(R Z3050 u115 115),(R Z7571 u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z4374,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1516 u85 85),Z5750,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2313,(R Z7121 u89 89),Z2313,Z2313⟩,⟨Z3254,(R (R (R Z7668 u54 54) u85 85) u118 118),Z3254,Z3254⟩⟩,⟨⟨Z748,Z4706,Z748,Z748⟩,⟨(R u96 Z1656 96),Z6194,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7247 u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3506,Z7807,Z3506,Z3506⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5139,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1972 u110 110),Z6664,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2838 u115 115),(R (R Z7474 u54 54) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3759⟩⟩,⟨⟨⟨Z308,Z4138,Z308,Z308⟩,⟨(R Z1357 u89 89),Z5540,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2189,(R (R Z7030 u54 54) u118 118),Z2189,Z2189⟩,⟨Z3101,Z7595,Z3101,Z3101⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4438,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1548 96),Z5816,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z7149,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z7686 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4848,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6332 u54 54) u118 118),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2628,Z7289,Z2628,Z2628⟩,⟨Z3559,Z7830,Z3559,Z3559⟩⟩,⟨⟨(R Z1147 u118 118),Z5176,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u99 Z2016 99),Z6893,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2924 113),(R (R Z7496 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4218,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1424 32),Z5649,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z7080,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3141,Z7622,Z3141,Z3141⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5883,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),Z7168,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R Z7717 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z934 u66 66),Z5057,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u99 (R u68 Z1853 68) 99),(R (R Z6432 u54 54) u118 118),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R Z2678 u115 115),Z7416,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3637⟩,⟨⟨(R Z1195 u85 85),Z5247,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2045 48),Z6914,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,(R Z7515 u89 89),Z2982,Z2982⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5306,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R (R (R Z6977 u54 54) u85 85) u118 118),Z2110,Z2110⟩,⟨(R (R Z3020 u51 51) u57 57),Z7551,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4310,Z471,Z471⟩,⟨Z1482,Z5727,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R Z7648 u85 85),Z3222,Z3222⟩⟩,⟨⟨Z718,Z4622,Z718,Z718⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z7230 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7763,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z1025 68),Z5098,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1918 u97 97),(R (R Z6610 u54 54) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2803,(R Z7443 u89 89),Z2803,Z2803⟩,Z3701⟩⟩,⟨⟨⟨Z282,Z4050,Z282,Z282⟩,⟨Z1317,Z5477,Z1317,Z1317⟩,⟨Z2170,Z7010,Z2170,Z2170⟩,⟨Z3066,(R Z7578 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R u75 Z545 75),Z4390,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1520 32),Z5781,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,(R Z7125 u89 89),Z2319,Z2319⟩,⟨Z3262,(R Z7672 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u75 Z763 75),Z4722,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1723,Z6210,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z7267 u54 54) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3515,Z7812,Z3515,Z3515⟩⟩,⟨⟨Z1096,Z5143,Z1096,Z1096⟩,⟨Z1977,(R (R Z6684 u54 54) u118 118),Z1977,Z1977⟩,⟨Z2865,(R (R Z7480 u54 54) u118 118),Z2865,Z2865⟩,Z3763⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4158,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1362,Z5579,Z1362,Z1362⟩,⟨(R (R Z2214 u11 11) u35 35),(R Z7042 u89 89),(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨Z3108,(R (R Z7607 u54 54) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u68 Z606 68),Z4458,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1558 96),Z5852,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z883,Z4903,Z883,Z883⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z6383 u54 54) u118 118),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2648,(R Z7400 u89 89),Z2648,Z2648⟩,⟨Z3589,Z7841,Z3589,Z3589⟩⟩,⟨⟨Z1160,Z5186,Z1160,Z1160⟩,⟨(R u99 Z2020 99),Z6898,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u113 Z2936 113),(R (R Z7501 u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3830⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4234,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),Z5662,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R Z7084 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,(R (R Z7626 u54 54) u118 118),Z3152,Z3152⟩⟩,⟨⟨(R Z666 u73 73),Z4542,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),Z5942,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R (R Z7197 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3420,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u3 Z944 3),Z5061,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1860 68),(R Z6472 u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2692 49),(R (R Z7423 u85 85) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3654⟩,⟨⟨Z1199,Z5260,Z1199,Z1199⟩,⟨(R u112 Z2058 112),Z6939,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R Z7521 u89 89),Z2988,Z2988⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3874,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1210 32),Z5265,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R Z6948 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,Z7530,Z2993,Z2993⟩⟩,⟨⟨Z377,Z4258,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5701,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z7091,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R (R Z7635 u85 85) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z676,Z4562,Z676,Z676⟩,⟨(R u96 Z1605 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),Z7207,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5066,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1892 u33 33),(R (R (R Z6514 u54 54) u89 89) u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2700 49),(R (R (R Z7429 u54 54) u85 85) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),Z5371,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6982 u89 89),Z2136,Z2136⟩,⟨Z3032,(R (R Z7558 u54 54) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4330,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1489,Z5738,Z1489,Z1489⟩,⟨Z2301,(R (R (R Z7113 u54 54) u85 85) u118 118),Z2301,Z2301⟩,⟨Z3234,(R Z7661 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4654,Z724,Z724⟩,⟨(R u96 Z1649 96),Z6160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),(R Z7235 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R (R Z7798 u54 54) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1035 68),Z5114,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1924,(R (R Z6634 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2822,Z7451,Z2822,Z2822⟩,Z3710⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4082,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨Z2178,(R (R Z7017 u54 54) u118 118),Z2178,Z2178⟩,⟨Z3077,(R Z7585 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4410,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5800,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z7133,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7678 u54 54) u85 85) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z4763,Z777,Z777⟩,⟨Z1749,Z6224,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R Z7273 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,Z7817,Z3525,Z3525⟩⟩,⟨⟨Z1133,Z5152,Z1133,Z1133⟩,⟨Z2006,Z6884,Z2006,Z2006⟩,⟨Z2885,Z7486,Z2885,Z2885⟩,Z3771⟩⟩,⟨⟨⟨Z334,Z4190,Z334,Z334⟩,⟨(R u75 Z1403 75),Z5597,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2225 75),Z7069,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,(R (R Z7613 u54 54) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z634,Z4490,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5865,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z7159,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3340,(R Z7705 u89 89),Z3340,Z3340⟩⟩,⟨⟨Z920,Z4932,Z920,Z920⟩,⟨(R Z1844 u4 4),(R Z6404 u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2671,(R (R Z7406 u54 54) u118 118),Z2671,Z2671⟩,Z3616⟩,⟨⟨Z1172,Z5211,Z1172,Z1172⟩,⟨Z2030,(R Z6906 u89 89),Z2030,Z2030⟩,⟨Z2965,(R (R (R Z7507 u54 54) u85 85) u118 118),Z2965,Z2965⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3879,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1218 32),Z5280,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R Z6960 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,Z7543,Z2997,Z2997⟩⟩,⟨⟨(R u68 Z386 68),Z4274,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1456 96),Z5706,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z7099,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R (R Z7639 u85 85) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z694,Z4578,Z694,Z694⟩,⟨(R u32 Z1628 32),Z6115,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z7212,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,Z7746,Z3447,Z3447⟩⟩,⟨⟨(R Z1014 u4 4),Z5070,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6548,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7433 u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3675⟩⟩,⟨⟨⟨Z262,Z4010,Z262,Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5410,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z6988 u89 89),Z2144,Z2144⟩,⟨(R Z3046 u115 115),Z7563,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z504,Z4362,Z504,Z504⟩,⟨(R (R Z1513 u85 85) u89 89),Z5746,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2310,(R Z7117 u85 85),Z2310,Z2310⟩,⟨Z3249,(R Z7665 u85 85),Z3249,Z3249⟩⟩,⟨⟨(R Z745 u11 11),Z4682,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1653 96),Z6180,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2483 112),(R Z7240 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R (R Z7803 u54 54) u118 118),Z3495,Z3495⟩⟩,⟨⟨Z1051,Z5127,Z1051,Z1051⟩,⟨Z1954,Z6648,Z1954,Z1954⟩,⟨(R Z2834 u115 115),(R (R Z7469 u54 54) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3737⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4122,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1354 u89 89),Z5529,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2185 u110 110),(R (R Z7027 u54 54) u118 118),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3094,(R (R Z7592 u54 54) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z588 u11 11),Z4426,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1535 32),Z5813,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u110 110),Z7146,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7682 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4809,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6324,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z7284 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3553,(R (R Z7823 u54 54) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5164,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2013,(R Z6889 u85 85),Z2013,Z2013⟩,⟨Z2891,Z7493,Z2891,Z2891⟩,Z3799⟩⟩,⟨⟨⟨Z341,Z4206,Z341,Z341⟩,⟨(R u32 Z1414 32),Z5624,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7076,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3133,(R (R Z7618 u54 54) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z648,Z4514,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5870,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R Z7711 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z930 u66 66),Z5053,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6418,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R Z2675 u115 115),Z7410,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3620⟩,⟨⟨Z1192,Z5236,Z1192,Z1192⟩,⟨(R u48 Z2039 48),Z6911,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7511 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3883,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1232 96),Z5303,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6974 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7548,Z3006,Z3006⟩⟩,⟨⟨(R u68 Z398 68),Z4298,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1474,Z5716,Z1474,Z1474⟩,⟨(R u112 Z2275 112),Z7103,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7645 u85 85),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z703,Z4610,Z703,Z703⟩,⟨(R u32 Z1638 32),(R Z6127 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),Z7220,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,(R (R Z7754 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z1021 68),Z5083,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1907,Z6602,Z1907,Z1907⟩,⟨Z2795,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2795,Z2795⟩,Z3688⟩⟩,⟨⟨⟨Z276,Z4038,Z276,Z276⟩,⟨Z1314,Z5430,Z1314,Z1314⟩,⟨Z2159,(R (R Z6996 u54 54) u118 118),Z2159,Z2159⟩,⟨(R Z3051 u115 115),(R Z7572 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4378,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5751,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2314,(R Z7122 u89 89),Z2314,Z2314⟩,⟨Z3258,(R Z7669 u85 85),Z3258,Z3258⟩⟩,⟨⟨(R Z749 u11 11),Z4710,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1657 96),Z6196,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7251,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3510,(R (R Z7808 u54 54) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5140,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6676 u54 54) u118 118),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2839 u115 115),Z7475,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3760⟩⟩,⟨⟨⟨Z309,Z4146,Z309,Z309⟩,⟨(R Z1358 u89 89),Z5541,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2192,Z7031,Z2192,Z2192⟩,⟨Z3103,Z7596,Z3103,Z3103⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4442,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1549 96),Z5834,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z7150,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,(R Z7689 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4854,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1796 99),Z6340,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2645,Z7291,Z2645,Z2645⟩,⟨Z3560,(R (R Z7834 u54 54) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z1148,Z5183,Z1148,Z1148⟩,⟨Z2017,Z6894,Z2017,Z2017⟩,⟨(R u113 Z2927 113),Z7497,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3827⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4222,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z5651,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2234 75),Z7081,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3145,(R (R Z7623 u54 54) u118 118),Z3145,Z3145⟩⟩,⟨⟨Z658,Z4530,Z658,Z658⟩,⟨(R u32 Z1581 32),Z5887,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z7169,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z936,Z5058,Z936,Z936⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6440,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R Z2679 u115 115),(R (R Z7418 u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3639⟩,⟨⟨(R Z1196 u85 85),Z5253,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2047 48),Z6932,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R Z7516 u89 89),Z2984,Z2984⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3978,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z5309,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6978 u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7552 u54 54) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z472,Z4314,Z472,Z472⟩,⟨Z1483,Z5728,Z1483,Z1483⟩,⟨(R u112 Z2285 112),(R Z7108 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3223,(R Z7649 u85 85),Z3223,Z3223⟩⟩,⟨⟨(R Z719 u110 110),Z4634,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1645 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z7231 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3463,Z7764,Z3463,Z3463⟩⟩,⟨⟨(R u68 Z1027 68),Z5100,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1919 u97 97),(R (R Z6612 u54 54) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2807,Z7445,Z2807,Z2807⟩,Z3703⟩⟩,⟨⟨⟨Z283,Z4054,Z283,Z283⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨Z2171,(R (R Z7011 u54 54) u118 118),Z2171,Z2171⟩,⟨Z3067,(R Z7580 u89 89),Z3067,Z3067⟩⟩,⟨⟨(R u75 Z548 75),Z4394,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1521 32),Z5782,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,(R Z7127 u89 89),Z2332,Z2332⟩,⟨Z3264,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z767 75),Z4726,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6212,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2515 113),Z7268,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,Z7813,Z3519,Z3519⟩⟩,⟨⟨Z1100,Z5144,Z1100,Z1100⟩,⟨Z1993,(R (R Z6686 u54 54) u118 118),Z1993,Z1993⟩,⟨(R Z2866 u54 54),(R (R Z7481 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3764⟩⟩,⟨⟨⟨Z320,Z4162,Z320,Z320⟩,⟨Z1364,Z5581,Z1364,Z1364⟩,⟨(R u99 Z2217 99),Z7045,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3109,Z7608,Z3109,Z3109⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5858,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z7154,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z7693 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z894,Z4904,Z894,Z894⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R Z6384 u54 54) u118 118),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7401,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3595,(R (R Z7843 u54 54) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z1161,Z5189,Z1161,Z1161⟩,⟨(R u99 Z2021 99),Z6899,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2946,(R Z7502 u85 85),Z2946,Z2946⟩,Z3831⟩⟩,⟨⟨⟨Z353,Z4238,Z353,Z353⟩,⟨(R u32 Z1432 32),Z5671,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z7087,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,Z7627,Z3153,Z3153⟩⟩,⟨⟨(R Z667 u73 73),Z4546,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),Z5951,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z7201,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u3 Z953 3),Z5062,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u68 Z1863 68),(R (R (R Z6474 u54 54) u85 85) u118 118),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2693 49),(R Z7424 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3656⟩,⟨⟨(R Z1200 u85 85),Z5261,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,Z7523,Z2989,Z2989⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35),Z3875,(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35),(R (R (R (R u3 Z113 3) u4 4) u11 11) u35 35)⟩,⟨(R u32 Z1212 32),Z5266,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6952,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,Z7539,Z2994,Z2994⟩⟩,⟨⟨(R Z378 u4 4),Z4262,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1450 96),Z5702,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z7094,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R Z7636 u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z677,Z4566,Z677,Z677⟩,⟨(R u96 Z1606 96),Z6092,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z7208,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,(R (R Z7743 u54 54) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5067,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z6516 u54 54) u89 89) u118 118),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2718 113),(R Z7430 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3666⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3998,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1255,Z5372,Z1255,Z1255⟩,⟨Z2138,(R Z6984 u89 89),Z2138,Z2138⟩,⟨Z3035,(R (R Z7560 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z497,Z4334,Z497,Z497⟩,⟨Z1490,Z5743,Z1490,Z1490⟩,⟨Z2304,(R Z7114 u85 85),Z2304,Z2304⟩,⟨Z3235,(R (R (R Z7662 u54 54) u85 85) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z738,Z4662,Z738,Z738⟩,⟨(R u96 Z1650 96),Z6168,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),(R Z7236 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,Z7799,Z3489,Z3489⟩⟩,⟨⟨Z1037,Z5116,Z1037,Z1037⟩,⟨Z1929,(R (R Z6636 u54 54) u118 118),Z1929,Z1929⟩,⟨Z2823,Z7452,Z2823,Z2823⟩,Z3716⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4086,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1350,Z5521,Z1350,Z1350⟩,⟨Z2182,Z7018,Z2182,Z2182⟩,⟨Z3078,Z7589,Z3078,Z3078⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4414,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1532 32),Z5801,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z7135,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7679 u54 54) u85 85) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4767,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z6226,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z7278 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R (R Z7818 u54 54) u118 118),Z3528,Z3528⟩⟩,⟨⟨Z1138,Z5158,Z1138,Z1138⟩,⟨Z2007,Z6886,Z2007,Z2007⟩,⟨(R Z2887 u118 118),(R Z7489 u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3773⟩⟩,⟨⟨⟨Z335,Z4194,Z335,Z335⟩,⟨(R u75 Z1406 75),Z5603,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u99 Z2226 99),(R Z7070 u85 85),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3125,Z7614,Z3125,Z3125⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4498,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5866,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2401,Z7160,Z2401,Z2401⟩,⟨Z3341,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z922,Z5001,Z922,Z922⟩,⟨(R u99 Z1845 99),(R Z6405 u89 89),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2672,Z7407,Z2672,Z2672⟩,Z3617⟩,⟨⟨Z1173,Z5217,Z1173,Z1173⟩,⟨(R u48 Z2032 48),Z6907,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7508 u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3880,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1219 32),Z5287,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,Z6964,Z2083,Z2083⟩,⟨Z2998,Z7544,Z2998,Z2998⟩⟩,⟨⟨Z389,Z4278,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5707,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z7100,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3182 u54 54),(R (R Z7640 u85 85) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z695,Z4582,Z695,Z695⟩,⟨(R u32 Z1629 32),Z6120,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),Z7214,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,Z7747,Z3451,Z3451⟩⟩,⟨⟨(R Z1015 u4 4),Z5071,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1899,(R (R Z6550 u54 54) u118 118),Z1899,Z1899⟩,⟨Z2787,(R Z7434 u89 89),Z2787,Z2787⟩,Z3677⟩⟩,⟨⟨⟨Z263,Z4014,Z263,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5411,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2145,(R Z6989 u89 89),Z2145,Z2145⟩,⟨(R Z3047 u115 115),(R Z7568 u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4366,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5748,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2311,(R Z7118 u89 89),Z2311,Z2311⟩,⟨Z3251,(R Z7666 u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z746 u11 11),Z4690,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1654 96),(R Z6190 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7243 u54 54) u89 89) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z7804,Z3496,Z3496⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5137,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1957,(R (R Z6656 u54 54) u118 118),Z1957,Z1957⟩,⟨(R Z2835 u115 115),Z7471,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3756⟩⟩,⟨⟨⟨Z300,Z4130,Z300,Z300⟩,⟨(R Z1355 u89 89),Z5531,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2187 u110 110),(R (R Z7028 u54 54) u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3099,Z7593,Z3099,Z3099⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4430,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1546 96),Z5814,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u110 110),(R (R Z7147 u54 54) u118 118),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3318,(R Z7683 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4812,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6328,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7286 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,(R (R Z7824 u54 54) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5167,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u99 Z2014 99),(R Z6890 u89 89),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z2892 u118 118),Z7494,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3820⟩⟩,⟨⟨⟨Z342,Z4210,Z342,Z342⟩,⟨(R u32 Z1419 32),Z5635,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2231 75),(R (R Z7077 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3135,Z7619,Z3135,Z3135⟩⟩,⟨⟨Z652,Z4518,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5871,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z932 u66 66),Z5055,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z6419,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R Z2676 u115 115),(R Z7412 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3632⟩,⟨⟨Z1193,Z5240,Z1193,Z1193⟩,⟨(R u48 Z2041 48),(R (R Z6912 u54 54) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z7512 u89 89),Z2978,Z2978⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3884,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6975 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7549,Z3009,Z3009⟩⟩,⟨⟨Z403,Z4302,Z403,Z403⟩,⟨Z1476,Z5720,Z1476,Z1476⟩,⟨(R u112 Z2279 112),Z7104,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7646 u85 85),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z705,Z4614,Z705,Z705⟩,⟨(R u32 Z1642 32),Z6138,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R (R Z7222 u54 54) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3456,(R (R Z7759 u54 54) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1023 68),Z5091,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1911,Z6606,Z1911,Z1911⟩,⟨Z2796,(R Z7440 u89 89),Z2796,Z2796⟩,Z3697⟩⟩,⟨⟨⟨Z277,Z4042,Z277,Z277⟩,⟨Z1315,Z5453,Z1315,Z1315⟩,⟨Z2162,Z6997,Z2162,Z2162⟩,⟨Z3052,(R (R (R Z7573 u54 54) u85 85) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4382,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5752,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2315,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2315,Z2315⟩,⟨Z3260,(R Z7670 u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z761 75),Z4714,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1658 96),Z6202,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),(R (R Z7252 u54 54) u118 118),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R (R Z7809 u54 54) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5141,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6680 u54 54) u118 118),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2840,Z7478,Z2840,Z2840⟩,Z3761⟩⟩,⟨⟨⟨Z310,Z4150,Z310,Z310⟩,⟨Z1359,Z5563,Z1359,Z1359⟩,⟨Z2201,Z7038,Z2201,Z2201⟩,⟨Z3104,Z7605,Z3104,Z3104⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4450,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1556 96),Z5837,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7151,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z7690 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4875,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6380,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2646,Z7398,Z2646,Z2646⟩,⟨Z3561,Z7837,Z3561,Z3561⟩⟩,⟨⟨Z1149,Z5184,Z1149,Z1149⟩,⟨Z2018,(R (R Z6896 u54 54) u118 118),Z2018,Z2018⟩,⟨(R u113 Z2930 113),Z7499,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3828⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4226,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z5652,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z7082,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨Z3147,(R (R Z7624 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨Z659,Z4534,Z659,Z659⟩,⟨(R u32 Z1582 32),Z5930,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z7188,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3417,(R Z7719 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z941,Z5059,Z941,Z941⟩,⟨Z1856,(R (R Z6452 u85 85) u89 89),Z1856,Z1856⟩,⟨Z2680,Z7419,Z2680,Z2680⟩,Z3641⟩,⟨⟨(R Z1197 u85 85),Z5258,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2048 48),(R Z6934 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R (R Z7517 u54 54) u89 89) u118 118),Z2985,Z2985⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z3982,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5312,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6979 u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7553,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨Z1484,Z5731,Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R Z7110 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3228,(R Z7650 u85 85),Z3228,Z3228⟩⟩,⟨⟨(R Z720 u110 110),Z4638,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1646 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7232 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3464,Z7765,Z3464,Z3464⟩⟩,⟨⟨(R u68 Z1029 68),Z5101,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1920 u97 97),Z6613,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2813 u51 51),Z7446,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3704⟩⟩,⟨⟨⟨Z287,Z4066,Z287,Z287⟩,⟨Z1329,Z5501,Z1329,Z1329⟩,⟨Z2172,Z7012,Z2172,Z2172⟩,⟨Z3073,(R Z7581 u89 89),Z3073,Z3073⟩⟩,⟨⟨(R u75 Z557 75),Z4398,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1522 32),Z5785,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,Z7129,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7674 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z768 75),Z4730,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6214 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2517 113),Z7269,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3521,Z7814,Z3521,Z3521⟩⟩,⟨⟨Z1101,Z5145,Z1101,Z1101⟩,⟨Z2001,(R (R Z6688 u54 54) u118 118),Z2001,Z2001⟩,⟨Z2872,(R (R Z7482 u54 54) u118 118),Z2872,Z2872⟩,Z3765⟩⟩,⟨⟨⟨Z328,Z4170,Z328,Z328⟩,⟨Z1373,Z5583,Z1373,Z1373⟩,⟨(R u75 Z2219 75),(R (R Z7048 u54 54) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3113,Z7609,Z3113,Z3113⟩⟩,⟨⟨Z621,Z4466,Z621,Z621⟩,⟨(R u96 Z1560 96),Z5859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z7156,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z7694 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4910,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),Z7403,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3613,(R (R Z7845 u54 54) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z1162,Z5192,Z1162,Z1162⟩,⟨(R u99 Z2022 99),Z6900,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2958,(R Z7504 u85 85),Z2958,Z2958⟩,Z3832⟩⟩,⟨⟨⟨Z356,Z4242,Z356,Z356⟩,⟨(R u96 Z1440 96),Z5679,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z7088,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,Z7629,Z3154,Z3154⟩⟩,⟨⟨(R Z669 u73 73),Z4550,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1602 96),Z6032,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R Z7203 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5063,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1871,(R (R (R Z6476 u54 54) u85 85) u118 118),Z1871,Z1871⟩,⟨(R u49 Z2694 49),(R Z7426 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3658⟩,⟨⟨Z1201,Z5262,Z1201,Z1201⟩,⟨(R u112 Z2064 112),Z6942,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2990,Z7524,Z2990,Z2990⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29410 ok29410)
