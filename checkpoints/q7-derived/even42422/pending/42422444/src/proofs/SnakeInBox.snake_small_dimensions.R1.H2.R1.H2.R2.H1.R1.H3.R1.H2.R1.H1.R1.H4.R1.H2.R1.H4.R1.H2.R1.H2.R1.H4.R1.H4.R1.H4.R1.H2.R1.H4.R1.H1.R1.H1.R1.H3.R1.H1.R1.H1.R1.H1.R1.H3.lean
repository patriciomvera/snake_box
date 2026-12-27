import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41527 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 1080953531236483100) (lf 1098986069003108402) (lf 1335443)) (node (lf 31339772796951) (lf 9371909859828724056118) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771155) (lf 747672312182259720) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501134042) (lf 13556400148) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 46732801187861) (lf 963877534318641198) (lf 9076870049835984470086) (lf 46732801187861)) (node (lf 8389107741) (lf 10805788812) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 90170289389604) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 1107976775717404694) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 1117004868713644108) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 141300801519654) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 133056612024482) (lf 1099009160358297710) (lf 133056612024482) (lf 133056612024482)) (node (lf 3211591) (lf 115459056353330) (lf 3211591) (lf 3211591))) (node (node (lf 103365905588364) (lf 7896017197248293535772) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 76974940913672) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389599349) (lf 107761669865540) (lf 8389599349) (lf 8389599349)) (node (lf 3473789) (lf 9224263839749136498724) (lf 3473789) (lf 3473789)))) (node (node (node (lf 92369178460297) (lf 954870333990141982) (lf 130849266565170) (lf 92369178460297)) (node (lf 135252682408119) (lf 8855419042361449857082) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426780905495) (lf 909835985507368968) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609606975676) (lf 108858899480596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210772) (lf 963869287243235380) (lf 1126015363751706706) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 91270270795814) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 1098968478428069924) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 1107993268392067094) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 141303753916466) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 107761669537814) (lf 16846282987) (lf 16846282987)) (node (lf 3195219) (lf 1107994370320023622) (lf 3195219) (lf 3195219))) (node (node (lf 1071961176731410574) (lf 7379481348182792060968) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125297806) (lf 738668413341433864) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004367540) (lf 1071972169565454418) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 810737552788455440) (lf 9003083054849314373668) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 113810124972175) (lf 954855490918711336) (lf 945866985576218692) (lf 113810124972175)) (node (lf 12416639145) (lf 9298140911126400680014) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 10335928460) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 1099009158747635732) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073901723) (lf 963870386754863158) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 134149076582420) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9396125746) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 1108000964973576214) (lf 3326247) (lf 3326247))) (node (node (lf 10920724719606218145828) (lf 1135039058432458864) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270277) (lf 108862456561734) (lf 14564270277) (lf 14564270277)) (node (lf 62129856700463) (lf 135250266144886) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490145) (lf 7231871364596804927524) (lf 3490145) (lf 3490145))) (node (node (lf 11879702673) (lf 9150404811357684154414) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1098953083653881864) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 130849265860628) (lf 140204310192311) (lf 140204310192311)) (node (lf 756694357796782104) (lf 909834888008990758) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 114908697059469) (lf 954870334929666092) (lf 9076897070334237114436) (lf 114908697059469)) (node (lf 138001394393243) (lf 9372081032898448162936) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 13557137428) (lf 14564368537) (lf 14564368537)) (node (lf 2105585) (lf 882795691481792534) (lf 2105585) (lf 2105585))) (node (node (lf 1302559) (lf 1135009371618508858) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 141304022384662) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 1098987170125742150) (lf 1827033) (lf 1827033)) (node (lf 3277107) (lf 945846092036718628) (lf 3277107) (lf 3277107))) (node (node (lf 3959808045) (lf 7822131139562495524888) (lf 3959808045) (lf 3959808045)) (node (lf 12249124504285802504260) (lf 1157559258746617938) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1974385) (lf 91268995448870) (lf 1974385) (lf 1974385)) (node (lf 3277175) (lf 1107975676205875236) (lf 3277175) (lf 3277175))) (node (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410819158163) (lf 6125057697579801018376) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114361) (lf 945846087204503572) (lf 16712114361) (lf 16712114361)) (node (lf 1080953530968047640) (lf 1107996570148585510) (lf 1080953530968047640) (lf 1080953530968047640))))) (node (node (node (node (lf 22541666230281) (lf 756694358199435294) (lf 108858899480626) (lf 22541666230281)) (node (lf 30239992635415) (lf 9372080996614564446262) (lf 30239992635415) (lf 30239992635415)) (node (lf 118761551708356) (lf 882780298319118344) (lf 118761551708356) (lf 118761551708356)) (node (lf 9298289549712696230074) (lf 134148203626516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30238650343447) (lf 1080971124630487086) (lf 1071972173591986258) (lf 30238650343447)) (node (lf 16980091067) (lf 13557309580) (lf 16980091067) (lf 16980091067)) (node (lf 1126021967331868874) (lf 115459056828498) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293461) (lf 13556400150) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 954876381639639118) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1157562554328760358) (lf 1630279) (lf 1630279)) (node (lf 958533) (lf 10335928340) (lf 958533) (lf 958533)) (node (lf 3375433) (lf 135250265948210) (lf 3375433) (lf 3375433))) (node (node (lf 3288719399) (lf 9298077833243826683932) (lf 3288719399) (lf 3288719399)) (node (lf 131405532717255) (lf 747674513084563464) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131061) (lf 1126007668512604228) (lf 8121131061) (lf 8121131061)) (node (lf 3383707) (lf 1098989370759610404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900812294652559497) (lf 1080953531370700830) (lf 1099009158747635762) (lf 900812294652559497)) (node (lf 1515577) (lf 9372026955618059157562) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 945866981549686792) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243729007) (lf 13556875284) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 101165808427144) (lf 1116999922052169780) (lf 1099009158747635820) (lf 101165808427144)) (node (lf 4228243487) (lf 13557309582) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 882796795825520678) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 108858899480598) (lf 3490077) (lf 3490077))) (node (node (lf 161631833489447) (lf 981902379597906006) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101460469257547055112) (lf 141300801765444) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8389533805) (lf 9530343446) (lf 8389533805) (lf 8389533805)) (node (lf 3342675) (lf 130855440957550) (lf 3342675) (lf 3342675))) (node (node (lf 3288719405) (lf 9297969755648862617644) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 891790800672309256) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511255) (lf 135249460641900) (lf 69827109511255) (lf 69827109511255)) (node (lf 918823943845543952) (lf 9224471005331995918372) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 113260302041231) (lf 1080956280485314600) (lf 1107996572161851460) (lf 113260302041231)) (node (lf 12416622745) (lf 9372026969911710318676) (lf 12416622745) (lf 12416622745)) (node (lf 5973385289) (lf 107761670127684) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099734106302) (lf 90170288537622) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983818403986) (lf 1116992774085738550) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1056831) (lf 108862456250390) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 137448349712434) (lf 17114587351) (lf 17114587351)) (node (lf 3506473) (lf 135247849947158) (lf 3506473) (lf 3506473))) (node (node (lf 11342766245) (lf 1144050655733727352) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 1157559257941311558) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090831) (lf 882795696448110628) (lf 132507192090831) (lf 132507192090831)) (node (lf 3211631) (lf 747687705345048612) (lf 3211631) (lf 3211631))) (node (node (lf 16174686381) (lf 9297996778346138517550) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 882780298318888968) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 90170288537620) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 878297595049787416) (lf 9002893904764476096550) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 97316510998665) (lf 1116987276527599660) (lf 111063962845254) (lf 97316510998665)) (node (lf 137451571470490) (lf 111059801481224) (lf 137451571470490) (lf 137451571470490)) (node (lf 9150562459341049888920) (lf 90169349013526) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3416479) (lf 90167201529878) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613844549654) (lf 927851485340483656) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105521) (lf 115459526705234) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 13557137516) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 91269800280102) (lf 3424565) (lf 3424565))) (node (node (lf 163831125229612) (lf 6862972505321892069400) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912724033677) (lf 141303216980076) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 1125991175838187558) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3424633) (lf 7748515306650433257508) (lf 3424633) (lf 3424633))) (node (node (lf 93091568025198314593337380) (lf 9298122882434240004148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 909817293809418248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827377979483) (lf 91262820859924) (lf 69827377979483) (lf 69827377979483)) (node (lf 756694358065217564) (lf 9076743931454231822374) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1188972293469110281) (lf 819744752982736926) (lf 13556875314) (lf 1188972293469110281)) (node (lf 65425170161703) (lf 8043708259921224646714) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 1071931485487251464) (lf 1761367) (lf 1761367)) (node (lf 68727732019261) (lf 945863679390810132) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1252030385236410391) (lf 1144009973803499566) (lf 134153975529580) (lf 1252030385236410391)) (node (lf 12684992669) (lf 17248125036) (lf 12684992669) (lf 12684992669)) (node (lf 1126020317460381850) (lf 747687707492532260) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 134148203626518) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 1117005968225271886) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 13557309490) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081577) (lf 13557153812) (lf 16712081577) (lf 16712081577)) (node (lf 3539273) (lf 945863684222763076) (lf 3539273) (lf 3539273))) (node (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 111060070760456) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852433461) (lf 1071965572495687750) (lf 7852433461) (lf 7852433461)) (node (lf 3539327) (lf 8781596025174830497828) (lf 3539327) (lf 3539327)))) (node (node (node (lf 112711552966797) (lf 774711505823563816) (lf 1126035154961088562) (lf 112711552966797)) (node (lf 8120639543) (lf 9372081006510169096264) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 945830695786921992) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711701987074490430) (lf 115455969345556) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972878685320454280) (lf 1144021519816441908) (lf 1126035154961088620) (lf 972878685320454280)) (node (lf 12819325103) (lf 134151224279156) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 91268861231142) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 1126008766681628694) (lf 3473695) (lf 3473695))) (node (node (lf 100066833784994) (lf 1117010368419266646) (lf 100066833784994) (lf 100066833784994)) (node (lf 119310502125765) (lf 1157555959272161348) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 91269801033766) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 115459056566354) (lf 3359067) (lf 3359067))) (node (node (lf 3288703017) (lf 9297996777246626889772) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1098956383531728904) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923154006) (lf 1126030758256787566) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 963877532305375248) (lf 111061814886438) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 1187857) (lf 810742501865848876) (lf 9076743947946906239044) (lf 1187857)) (node (lf 16711622809) (lf 9372026971011221946454) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 130851414311022) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 13557252118) (lf 2105473) (lf 2105473))) (node (node (lf 1279072873855819796) (lf 918836589504331834) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1564857) (lf 10805411862) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 107761535647812) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 1126030756914511894) (lf 3309867) (lf 3309867))) (node (node (lf 97318121808009) (lf 6420151563962208682000) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314784459) (lf 17248632940) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773485263) (lf 90169483821092) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408241) (lf 9224119724561060380708) (lf 3408241) (lf 3408241))) (node (node (lf 32439284441139) (lf 9298140893534214635566) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855378520966094717072) (lf 1071931485487022088) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 113643749955258445950812216) (lf 13557252116) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 878304192119652376) (lf 7748524314949199642662) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 7674638256168252850316) (lf 819750800632234030) (lf 1126010970805583942) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 1157559253780561928) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185298) (lf 108861046964246) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3547567) (lf 91262820859926) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 1117002669690388552) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 90170758889508) (lf 1630403) (lf 1630403)) (node (lf 1712289) (lf 1071972169431236690) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 91269800755238) (lf 3350935) (lf 3350935))) (node (node (lf 4094009381) (lf 7896026202248525037592) (lf 4094009381) (lf 4094009381)) (node (lf 114362968211596) (lf 141304022384748) (lf 114362968211596) (lf 114362968211596)) (node (lf 1153054011731607728) (lf 115458251046962) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3539321) (lf 9076680879959936892964) (lf 3539321) (lf 3539321))) (node (node (lf 103366442524836) (lf 9297996782744185028662) (lf 103366442524836) (lf 103366442524836)) (node (lf 51132995624981) (lf 9002749773083725561864) (lf 51132995624981) (lf 51132995624981)) (node (lf 1702429936701104186) (lf 945847186716147732) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 810737553593761820) (lf 9076897053841562697766) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 92919001391241) (lf 900827138461597726) (lf 115455969345586) (lf 92919001391241)) (node (lf 135802102669479) (lf 9371900854828492554298) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 909834885995724808) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 1107993268392067092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1253401) (lf 918833290969448500) (lf 1108019662308687988) (lf 1253401)) (node (lf 1564735) (lf 10805690390) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 111061681405988) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 945863679390810134) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661167575234) (lf 141303216980018) (lf 117661167575234) (lf 117661167575234)) (node (lf 16644964520) (lf 10335928342) (lf 16644964520) (lf 16644964520)) (node (lf 3408207) (lf 1107993270808395844) (lf 3408207) (lf 3408207))) (node (node (lf 131404458745999) (lf 9371864810638310735902) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 1107962483274858504) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905641074869) (lf 130855440859246) (lf 136905641074869) (lf 136905641074869)) (node (lf 756694357259911184) (lf 1071946878650515492) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 918828892453732493) (lf 837761900606865448) (lf 8781541999571487998020) (lf 918828892453732493)) (node (lf 3825541145) (lf 9372062994310682837068) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 9003083039456151584776) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578824415) (lf 130849266565140) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 102814874558611) (lf 927841589735833654) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 107760797122580) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 107761535320114) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 135253487173654) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 1117012565295038554) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270279) (lf 1157560357318737988) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314162220) (lf 115459056844882) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3375457) (lf 137449289236588) (lf 3375457) (lf 3375457))) (node (node (lf 7583703081) (lf 9371927868729675431980) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 74770146295816) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 107756703105044) (lf 140204444672183) (lf 140204444672183)) (node (lf 1134996725959720976) (lf 1098969576328544294) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 10035389090458612408328) (lf 900814494413422636) (lf 1126007667170312260) (lf 10035389090458612408328)) (node (lf 4228341811) (lf 9372026973210245202010) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 90169349013524) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 135250265948182) (lf 1056881) (lf 1056881))) (node (node (lf 87971467575436) (lf 963872585778118714) (lf 87971467575436) (lf 87971467575436)) (node (lf 1548473) (lf 141303619682326) (lf 1548473) (lf 1548473)) (node (lf 1056861) (lf 1126007668378386500) (lf 1056861) (lf 1056861)) (node (lf 3457327) (lf 90170288652324) (lf 3457327) (lf 3457327))) (node (node (lf 11342749833) (lf 9371765723749927010320) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173263995074) (lf 115459526328402) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1144046262788374702) (lf 882796795959738406) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3506545) (lf 945846087204618276) (lf 3506545) (lf 3506545))) (node (node (lf 1482805) (lf 9372080992216517935150) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 738675010411200520) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554777) (lf 747687700647411732) (lf 136905775554777) (lf 136905775554777)) (node (lf 954852741401444376) (lf 9224263840848648126502) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 14094123155) (lf 927837191689322542) (lf 1098987168515063878) (lf 14094123155)) (node (lf 4094074909) (lf 9396297748) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 130851279847446) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 945847186716147734) (lf 3293449) (lf 3293449))) (node (node (lf 999903581619609742) (lf 954875284275494988) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412161093) (lf 1157560355171254308) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 130851279847532) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 1125991176643493926) (lf 3473729) (lf 3473729))) (node (node (lf 103915460010125) (lf 8043744270026546003992) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407095878) (lf 1157560360539963508) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16846348531) (lf 135249460641842) (lf 16846348531) (lf 16846348531)) (node (lf 3277179) (lf 891802893421166628) (lf 3277179) (lf 3277179))) (node (node (lf 134153036538020) (lf 9371873831031705026614) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327135043605) (lf 7231871349203642138632) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204713140443) (lf 1107976775717404692) (lf 140204713140443) (lf 140204713140443)) (node (lf 918823944650850332) (lf 111063828299826) (lf 918823944650850332) (lf 918823944650850332)))))) (node (node (node (node (node (lf 1597587) (lf 1116982328255512604) (lf 1107993268392067122) (lf 1597587)) (node (lf 31339772698647) (lf 9372026953419035902006) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 9002758780282980319240) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501134010) (lf 115454224252948) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1243039678521868309) (lf 981880387217866798) (lf 9076897071433748742214) (lf 1243039678521868309)) (node (lf 12685107381) (lf 10805674034) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 10335911986) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490065) (lf 1125991174495322134) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 1135019267223158860) (lf 1319071) (lf 1319071)) (node (lf 112163609419970) (lf 141298385125414) (lf 112163609419970) (lf 112163609419970)) (node (lf 958573) (lf 1108016359613055086) (lf 958573) (lf 958573)) (node (lf 3260743) (lf 10335649842) (lf 3260743) (lf 3260743))) (node (node (lf 103365704188044) (lf 7896026204447548293148) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858267791) (lf 76974940930056) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 1071964472984059972) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506557) (lf 945866983428735012) (lf 3506557) (lf 3506557)))) (node (node (node (lf 109961364504713) (lf 963859941058854942) (lf 134148204101682) (lf 109961364504713)) (node (lf 135252279746726) (lf 9298140900131284402234) (lf 135252279746726) (lf 135252279746726)) (node (lf 103366625961301253300994070) (lf 891787500258377736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754468946108) (lf 1098987168514752532) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 84628054252200188107210760) (lf 981891933230809140) (lf 9076870056433054236754) (lf 84628054252200188107210760)) (node (lf 4228309039) (lf 107762945212484) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1107975677682827300) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1126007667169984534) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 1135023667417153620) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 141304022384690) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 108861181181974) (lf 16040943819) (lf 16040943819)) (node (lf 3227987) (lf 1126008768829538374) (lf 3227987) (lf 3227987))) (node (node (lf 8781505959783715618958) (lf 9371765736944066543656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 747675612596191240) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513849524) (lf 1108000966584483922) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 819744752043212816) (lf 9076870031144286797860) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 113811198713999) (lf 954870334661230632) (lf 111063828627524) (lf 113811198713999)) (node (lf 12416639129) (lf 9371927887421373104206) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 90169484083236) (lf 5973401673) (lf 5973401673)) (node (lf 140204310257855) (lf 1108016358136594452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 837756402579759250) (lf 963877534855512118) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371806279240076607646) (lf 141303619682324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 130851279847474) (lf 17114587355) (lf 17114587355)) (node (lf 3375401) (lf 1126015363751493654) (lf 3375401) (lf 3375401))) (node (node (lf 10920724719606218145800) (lf 1144046257687216240) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502109321) (lf 141300532609094) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438094895) (lf 137449289400442) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 16174686383) (lf 7600896323561772761134) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 738665108095549448) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371822294) (lf 134148203397140) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 774708756306296856) (lf 7748515307749944885286) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 97316511015049) (lf 963864889196724268) (lf 9224471022924181962820) (lf 97316511015049)) (node (lf 138001528610971) (lf 76974941806600) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 9396125716) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 891802890870751254) (lf 3219847) (lf 3219847))) (node (node (lf 1288063580436160534) (lf 1144016570873266234) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 1515681) (lf 107762945310788) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 1107994369380499526) (lf 1827025) (lf 1827025)) (node (lf 3309875) (lf 90170289127460) (lf 3309875) (lf 3309875))) (node (node (lf 385069) (lf 6420223625954293252120) (lf 385069) (lf 385069)) (node (lf 114912724082885) (lf 1157560358258262098) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161132323242032) (lf 1071947980309643302) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3309943) (lf 1125990074983792676) (lf 3309943) (lf 3309943))) (node (node (lf 64324987412517) (lf 9371864822732938641460) (lf 64324987412517) (lf 64324987412517)) (node (lf 133604958691475) (lf 738665109035188232) (lf 133604958691475) (lf 133604958691475)) (node (lf 16711884985) (lf 90167201529876) (lf 16711884985) (lf 16711884985)) (node (lf 1116982327987077144) (lf 945847188461338662) (lf 1116982327987077144) (lf 1116982327987077144))))) (node (node (node (node (lf 40133852274697) (lf 774708756708950046) (lf 1098987168514752562) (lf 40133852274697)) (node (lf 65424633258023) (lf 8855355991966666555450) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848402) (lf 891787497708077064) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372076526007534436538) (lf 135247849472020) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 47830836387863) (lf 1116988376039227438) (lf 1098993771356258386) (lf 47830836387863)) (node (lf 12685058221) (lf 115459526590546) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 10335912044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326229) (lf 115454224252950) (lf 3326229) (lf 3326229))) (node (node (lf 1351843) (lf 963883580894396494) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 107756703334433) (lf 47834058006599) (lf 47834058006599)) (node (lf 958501) (lf 90169483231252) (lf 958501) (lf 958501)) (node (lf 3408201) (lf 137449289236530) (lf 3408201) (lf 3408201))) (node (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 113813078204559) (lf 76974941159432) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528305913909) (lf 111063963123782) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441023) (lf 1107996570014367780) (lf 3441023) (lf 3441023)))) (node (node (node (lf 95118293082253) (lf 1116982328389730334) (lf 1108016358136594482) (lf 95118293082253)) (node (lf 3825655861) (lf 9298276008120105762874) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 111059802095624) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243728991) (lf 130855440597012) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118757994471560) (lf 1135006073083625524) (lf 1108016358136594540) (lf 118757994471560)) (node (lf 8523341871) (lf 115459526606930) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 891803995080278054) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 1071965570347876374) (lf 3359007) (lf 3359007))) (node (node (lf 161631833538599) (lf 1080981569252753494) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039095304) (lf 945863679390810145) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194637) (lf 130851414065174) (lf 7584194637) (lf 7584194637)) (node (lf 3375445) (lf 134153975840884) (lf 3375445) (lf 3375445))) (node (node (lf 3288719401) (lf 9371765739143089799212) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 111060204978184) (lf 5436465225) (lf 5436465225)) (node (lf 69827109511223) (lf 137448483930220) (lf 69827109511223) (lf 69827109511223)) (node (lf 927831143100301328) (lf 9224480012531250675748) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 113261375783055) (lf 1116985077504344104) (lf 1126010970671366212) (lf 113261375783055)) (node (lf 16711622837) (lf 9372081013107238862932) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 108861181755462) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 91269800181782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983952621714) (lf 1135007172595253302) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499761) (lf 141300532297750) (lf 499761) (lf 499761)) (node (lf 14967038111) (lf 891820487754694724) (lf 14967038111) (lf 14967038111)) (node (lf 3522857) (lf 137447141638166) (lf 3522857) (lf 3522857))) (node (node (lf 11879653543) (lf 1144052854756982908) (lf 11879653543) (lf 11879653543)) (node (lf 7969930299079227113608) (lf 1157562556476244038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735759) (lf 891802895702868004) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260783) (lf 8781397866791225835556) (lf 3260783) (lf 3260783))) (node (node (lf 11879653521) (lf 9371783754641110941742) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 891787497707847688) (lf 16174948553) (lf 16174948553)) (node (lf 1144050111280234678) (lf 91269800181780) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 810737553325326360) (lf 9076680881059448520742) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 114908697043081) (lf 1135001675037114412) (lf 1071967775277039686) (lf 114908697043081)) (node (lf 137451705688218) (lf 1157540562082611208) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 91268860657686) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1071946878649925654) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031887) (lf 954873083104755784) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105505) (lf 10805788780) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 134153975726196) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 882796796765044774) (lf 3359031) (lf 3359031))) (node (node (lf 1417261) (lf 6715425574329711493144) (lf 1417261) (lf 1417261)) (node (lf 114362968260804) (lf 134151224066156) (lf 114362968260804) (lf 114362968260804)) (node (lf 16175194321) (lf 107761669537842) (lf 16175194321) (lf 16175194321)) (node (lf 3449251) (lf 882795694166409252) (lf 3449251) (lf 3449251))) (node (node (lf 93091568025198314593222676) (lf 9372026952319524274228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206032956583854226) (lf 7748371176069194350600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979451) (lf 882796790993436692) (lf 69827377979451) (lf 69827377979451)) (node (lf 774708756574732316) (lf 1098969576329019430) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1188989885655154697) (lf 837759151492251678) (lf 130855440597042) (lf 1188989885655154697)) (node (lf 65424633159703) (lf 8855364999165921312826) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 1098953083654127624) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 107759387836436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047977422454807) (lf 819754099167117364) (lf 135253487173740) (lf 1252047977422454807)) (node (lf 16980091053) (lf 134151224262772) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 90169349128228) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 135247849472022) (lf 3293463) (lf 3293463))) (node (node (lf 3557105701) (lf 1135020366734786638) (lf 3557105701) (lf 3557105701)) (node (lf 118211393167559) (lf 17248632882) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174882985) (lf 9530343444) (lf 16174882985) (lf 16174882985)) (node (lf 3391821) (lf 107762475171908) (lf 3391821) (lf 3391821))) (node (node (lf 131403519221903) (lf 6715425577628246376478) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 945832896689225736) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905641320629) (lf 1107994369514717254) (lf 136905641320629) (lf 136905641320629)) (node (lf 734170311808974864) (lf 9002956954059747770404) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 94568470151309) (lf 783718705078321192) (lf 909835989533900868) (lf 94568470151309)) (node (lf 3825639465) (lf 9298113888429124780108) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 1071931485487726600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889967) (lf 1071972167417741332) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 87421711769747) (lf 837769597188259894) (lf 9224480056511715786868) (lf 87421711769747)) (node (lf 12819325087) (lf 135250735906934) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 1098969577939697702) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 115462277578774) (lf 3490079) (lf 3490079))) (node (node (lf 100067236438178) (lf 1135024764781297750) (lf 100067236438178) (lf 100067236438178)) (node (lf 13490512069) (lf 1098986069003108385) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 10335928370) (lf 8389501005) (lf 8389501005)) (node (lf 3391835) (lf 1126015365899305042) (lf 3391835) (lf 3391835))) (node (node (lf 3288702993) (lf 9371783753541599313964) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 74768267247624) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 90162369576980) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 981874338628845584) (lf 945847186716246054) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1225005489071464456) (lf 819749701120606252) (lf 1071964470836559940) (lf 1225005489071464456)) (node (lf 9150418326558640242840) (lf 9298276023513268551766) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901657) (lf 134149949194356) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 10335649814) (lf 1056895) (lf 1056895))) (node (node (lf 1279072875734892573) (lf 927843788759089210) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564849) (lf 17247862806) (lf 1564849) (lf 1564849)) (node (lf 9371950412022486253726) (lf 1071964472849842244) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326251) (lf 1108019656671526934) (lf 3326251) (lf 3326251))) (node (node (lf 11879653541) (lf 6862873421732043227152) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 141303217733742) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 1071946880798015524) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441009) (lf 882795691481907236) (lf 3441009) (lf 3441009))) (node (node (lf 168228903354419) (lf 9298239972726016966702) (lf 168228903354419) (lf 168228903354419)) (node (lf 1728595) (lf 1098953083653898248) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 130852219371540) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 900809545872900120) (lf 891803992932794406) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 7674638256168252850312) (lf 837765199141748782) (lf 945864780647383110) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 1125988426656464904) (lf 4094124061) (lf 4094124061)) (node (lf 1558312547588472923) (lf 13557137430) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3383707) (lf 882796790993436694) (lf 3383707) (lf 3383707))) (node (node (lf 999887088878043278) (lf 1135017068199903304) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1663171) (lf 141298250907684) (lf 1663171) (lf 1663171)) (node (lf 1153043564894748832) (lf 1098993767195508818) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3375425) (lf 1071947981114949670) (lf 3375425) (lf 3375425))) (node (node (lf 7315234853) (lf 9371765728147973521432) (lf 7315234853) (lf 7315234853)) (node (lf 1695823) (lf 1157559260625666158) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9530343474) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 9224254832549881741348) (lf 3187075) (lf 3187075))) (node (node (lf 1098981675520925860) (lf 9371864823832450269238) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 9076536749378697986056) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936633724986) (lf 91266713174036) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 819744752848519196) (lf 9224471006431507546150) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 110511187435657) (lf 918823944785068062) (lf 1071972167417741362) (lf 110511187435657)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 882780301003620360) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245757) (lf 1126007667169984532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 927840490224205876) (lf 1071972167417954386) (lf 13745439023113)) (node (lf 4228341815) (lf 17248141334) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 945846091097194532) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 107759387836438) (lf 3424537) (lf 3424537))) (node (node (lf 94569275629730) (lf 1080980471888609364) (lf 94569275629730) (lf 94569275629730)) (node (lf 117661570228418) (lf 134151224066098) (lf 117661570228418) (lf 117661570228418)) (node (lf 16107765928) (lf 90169483231254) (lf 16107765928) (lf 16107765928)) (node (lf 3457359) (lf 1126007669317910596) (lf 3457359) (lf 3457359))) (node (node (lf 855780697969049742) (lf 8043744273325080887326) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125297862) (lf 1125976881784373256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664330421) (lf 134153975742580) (lf 139104664330421) (lf 139104664330421)) (node (lf 774708755769425936) (lf 1098968476817391652) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 112161730035853) (lf 900812295390167080) (lf 9002902928456405270596) (lf 112161730035853)) (node (lf 8120639529) (lf 9372081008709192351820) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101254) (lf 9224470989938833129480) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578824383) (lf 134148204101652) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 120407060603027) (lf 927848737836482614) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 115454224113684) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 108861046964274) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 115455969345558) (lf 3211559) (lf 3211559))) (node (node (lf 26940786663433) (lf 1135026963804553306) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 1157562556342026308) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 10335928428) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 1108016360552579182) (lf 3408225) (lf 3408225))) (node (node (lf 7583703057) (lf 9372026947921477763116) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 882780298318872584) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 108856348950548) (lf 136905775308983) (lf 136905775308983)) (node (lf 1144003925214478352) (lf 1107976775717503014) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 10035389090458612408328) (lf 918828892922937388) (lf 9003083072441500418116) (lf 10035389090458612408328)) (node (lf 67624193450035) (lf 9372081016405773746266) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 91268860657684) (lf 14564384921) (lf 14564384921)) (node (lf 2105599) (lf 137449289236502) (lf 2105599) (lf 2105599))) (node (node (lf 103364831715482) (lf 981886984287633466) (lf 103364831715482) (lf 103364831715482)) (node (lf 1548465) (lf 135247849332758) (lf 1548465) (lf 1548465)) (node (lf 761889) (lf 111063963107398) (lf 761889) (lf 761889)) (node (lf 3162419) (lf 882795697253416996) (lf 3162419) (lf 3162419))) (node (node (lf 11879653513) (lf 9371864802941729341456) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173398212802) (lf 141301337915474) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080995317913600174) (lf 891803995214495782) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539313) (lf 90167201644580) (lf 3539313) (lf 3539313))) (node (node (lf 33538661834789) (lf 7896026217641687826484) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823505596499) (lf 111061010284552) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712130777) (lf 882795691481792532) (lf 16712130777) (lf 16712130777)) (node (lf 963859940656201752) (lf 945866983562952742) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 29139004497941) (lf 954858789453594670) (lf 1107994367904022598) (lf 29139004497941)) (node (lf 8389107765) (lf 17248124948) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 134149814779926) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 91266713174038) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 963882481382768716) (lf 270367) (lf 270367)) (node (lf 5167980613) (lf 1125990077601628196) (lf 5167980613) (lf 5167980613)) (node (lf 1990851) (lf 134149814780012) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 107762474844210) (lf 3506497) (lf 3506497))) (node (node (lf 846773498580074636) (lf 9372026936926361485336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 1157562559563251828) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 891820487888912452) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 8781541981979301953572) (lf 3375485) (lf 3375485))) (node (node (lf 1098981675520925860) (lf 9371900852629469298742) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726248130400632852) (lf 7305658325498614562824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140411) (lf 1125991174495322132) (lf 140204713140411) (lf 140204713140411)) (node (lf 927831143905607708) (lf 945863679390810162) (lf 927831143905607708) (lf 927831143905607708)))))) (node (node (node (node (node (lf 13020446866) (lf 1134996726765027356) (lf 1126007667169984562) (lf 13020446866)) (node (lf 65424767508519) (lf 9298276005921082507318) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 9076545756577952743432) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501002938) (lf 7248166932) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1243039680132481045) (lf 981891932828155950) (lf 9224471024023693590598) (lf 1243039680132481045)) (node (lf 12685107373) (lf 107762945196100) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 107762475434052) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 107756703334422) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 1144026466477916236) (lf 1319069) (lf 1319069)) (node (lf 116561655931074) (lf 1157555957258895398) (lf 116561655931074) (lf 116561655931074)) (node (lf 892997) (lf 1108019658147938420) (lf 892997) (lf 892997)) (node (lf 3293511) (lf 130852219371570) (lf 3293511) (lf 3293511))) (node (node (lf 846773498580074636) (lf 9371765730346996776988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 84671791693832) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867061) (lf 1098986070748332100) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539325) (lf 111061681143844) (lf 3539325) (lf 3539325)))) (node (node (node (lf 109962438246537) (lf 963877533244899358) (lf 135247849947186) (lf 109962438246537)) (node (lf 1107989974287311014) (lf 9150666026733141884986) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 9076689871766028861448) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468896956) (lf 1107994367903711252) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 84628054252200188107194376) (lf 1080962877555081268) (lf 9076897078030818508882) (lf 84628054252200188107194376)) (node (lf 4228309023) (lf 141300398669892) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1125990076192342052) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 111063962533910) (lf 3440925) (lf 3440925))) (node (node (lf 1324087980348211239) (lf 1144030864524427348) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964745) (lf 891820489163980868) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 13557153814) (lf 16846250187) (lf 16846250187)) (node (lf 3277139) (lf 115462278168658) (lf 3277139) (lf 3277139))) (node (node (lf 1071961176664227982) (lf 9372080988917983051816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 78074452787208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982617780) (lf 130851414065260) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 837759150552727568) (lf 9224443983734231646244) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 113811198828687) (lf 963862690173468712) (lf 1071967775142821956) (lf 113811198828687)) (node (lf 16711622839) (lf 9372062995410194464846) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 91268995711014) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 1108019656671526932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981871590655615122) (lf 981884785264377910) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516157) (lf 141298384551958) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 134149814779954) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 130849266565142) (lf 3424553) (lf 3424553))) (node (node (lf 10920724719606218129416) (lf 1144046259834699888) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 1157555959406379078) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740299874350) (lf 747687707626749988) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539297) (lf 909818395200110628) (lf 3539297) (lf 3539297))) (node (node (lf 11879686313) (lf 8043618181331607306286) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 747672307484508168) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822262) (lf 135247849242644) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 878296495538143256) (lf 882796793678037030) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 114908697059465) (lf 981879287706239020) (lf 9224480030123436720196) (lf 114908697059465)) (node (lf 104466222637210) (lf 141296371138568) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564270233) (lf 134149814779924) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 111061680554006) (lf 3285391) (lf 3285391))) (node (node (lf 10551960982613844549654) (lf 918844286085726280) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105529) (lf 13557309594) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1126008767890014278) (lf 2105567) (lf 2105567)) (node (lf 3326259) (lf 1098968479367594020) (lf 3326259) (lf 3326259))) (node (node (lf 483373) (lf 6420241640352802766872) (lf 483373) (lf 483373)) (node (lf 114912724082829) (lf 1157562557281550418) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991998988336) (lf 1098969578073915430) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3375481) (lf 7305793448880598712356) (lf 3375481) (lf 3375481))) (node (node (lf 64324987412501) (lf 8043744285419708792884) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056162730178) (lf 7231862342004387381256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445854497302812229816) (lf 1098968476816801812) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 1134996726496591896) (lf 8781596026274342125606) (lf 1134996726496591896) (lf 1134996726496591896))))) (node (node (node (node (lf 40134926016521) (lf 783715955963707422) (lf 1107994367903711282) (lf 40134926016521)) (node (lf 65424633258007) (lf 9298077849736501100602) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154714497220) (lf 111059801620488) (lf 134154714497220) (lf 134154714497220)) (node (lf 2072701) (lf 891820483057057812) (lf 2072701) (lf 2072701))) (node (node (lf 47832447000599) (lf 1135002774548742190) (lf 1108000970611015762) (lf 47832447000599)) (node (lf 12685058205) (lf 141301338177618) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331868826) (lf 135250266128502) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 7248166934) (lf 3162391) (lf 3162391))) (node (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 179225630408775) (lf 107762944606258) (lf 179225630408775) (lf 179225630408775)) (node (lf 565285) (lf 91268994875412) (lf 565285) (lf 565285)) (node (lf 3424585) (lf 891820488694218820) (lf 3424585) (lf 3424585))) (node (node (lf 7449468967) (lf 9298113862040845713436) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491851) (lf 882782501905924104) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389566517) (lf 945864782929084486) (lf 8389566517) (lf 8389566517)) (node (lf 3473791) (lf 1126010968523882532) (lf 3473791) (lf 3473791)))) (node (node (node (lf 112710479126669) (lf 1134996726899245086) (lf 1108019656671526962) (lf 112710479126669)) (node (lf 3825655849) (lf 9372062984415078187066) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 1098989368880562184) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186634616894) (lf 134153975529492) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118759605141657) (lf 1135014320561684532) (lf 1108019656671527020) (lf 118759605141657)) (node (lf 8523341855) (lf 17248141420) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 111061815623718) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 1098987168514752534) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 1080981571400237142) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039078920) (lf 945863684692525124) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930637) (lf 135249460641814) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391829) (lf 135253487468662) (lf 3391829) (lf 3391829))) (node (node (lf 3288719377) (lf 7527109346167288709164) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 78074453262344) (lf 7583965263) (lf 7583965263)) (node (lf 66528440148023) (lf 1099009160492515438) (lf 66528440148023) (lf 66528440148023)) (node (lf 954852740864573456) (lf 882796790993535014) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 927837191354318991) (lf 1144006675268616232) (lf 945863681135755332) (lf 927837191354318991)) (node (lf 12416524441) (lf 9298140915524447191126) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 115458251522130) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099197104318) (lf 10335174678) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286173) (lf 1144014371850010678) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 13557309462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 111063828889668) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 1099009158747635734) (lf 3195179) (lf 3195179))) (node (node (lf 12416524455) (lf 1144052856904466556) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 115462278226002) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735727) (lf 111061681422372) (lf 140203907735727) (lf 140203907735727)) (node (lf 3285391) (lf 9002758795676143108132) (lf 3285391) (lf 3285391))) (node (node (lf 16174686377) (lf 9150548926545760272430) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 111059801391112) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 10335174676) (lf 2039929) (lf 2039929)) (node (lf 819744752580083736) (lf 9224254833649393369126) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 114910844559497) (lf 1144008874291871788) (lf 1098989373041311814) (lf 114910844559497)) (node (lf 1548349) (lf 141296371859464) (lf 1548349) (lf 1548349)) (node (lf 67626206978131) (lf 9395650582) (lf 67626206978131) (lf 67626206978131)) (node (lf 3482023) (lf 1098968476816801814) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076303) (lf 963880282359513160) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 17248239724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 135253487353974) (lf 1777825) (lf 1777825)) (node (lf 3424567) (lf 891803996019802150) (lf 3424567) (lf 3424567))) (node (node (lf 3288703013) (lf 7822230218754297856024) (lf 3288703013) (lf 3288703013)) (node (lf 936861435992506508) (lf 141303619682412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194289) (lf 108861181182002) (lf 16175194289) (lf 16175194289)) (node (lf 3473785) (lf 8781532974780047196196) (lf 3473785) (lf 3473785))) (node (node (lf 134702591025317) (lf 9372080995515052818484) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929206034056095482002) (lf 738665112927502344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727731871803) (lf 891803990382395412) (lf 68727731871803) (lf 68727731871803)) (node (lf 783715955829489692) (lf 1107976775717978150) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1188989886728896521) (lf 878304192522305566) (lf 134153975529522) (lf 1188989886728896521)) (node (lf 93696104730989123407855654) (lf 9298086856935755857978) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106587159) (lf 1107960283043086344) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658288700) (lf 1071964470836232212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033067543) (lf 837768497676632116) (lf 137452510462060) (lf 1252047979033067543)) (node (lf 16980091037) (lf 10805690388) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 882795696313892900) (lf 6241869901) (lf 6241869901)) (node (lf 3326231) (lf 891820483057057814) (lf 3326231) (lf 3326231))) (node (node (lf 3557138469) (lf 1144027565989544014) (lf 3557138469) (lf 3557138469)) (node (lf 963883583378350274) (lf 10805411890) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16711753897) (lf 130851414065172) (lf 16711753897) (lf 16711753897)) (node (lf 3457357) (lf 1071964473789366340) (lf 3457357) (lf 3457357))) (node (node (lf 105015105872015) (lf 7896017198347805163550) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 76974941634568) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028053) (lf 1126008768024232006) (lf 139104933028053) (lf 139104933028053)) (node (lf 734172510832263184) (lf 9076743930354720194596) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 112160656195725) (lf 810740302842593320) (lf 7748524331441874059332) (lf 112160656195725)) (node (lf 3825639449) (lf 9371927886321861476428) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176198) (lf 1098953083654602760) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578889951) (lf 1098993765584617492) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 102815008792731) (lf 900819991971561526) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 90168610816020) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 1107976777194455078) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 13556875286) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1157559257807093828) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 108861987078214) (lf 8389500973) (lf 8389500973)) (node (lf 3178845) (lf 134150754304108) (lf 3178845) (lf 3178845))) (node (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 738665108095533064) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 91262015422484) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 1080953530431176720) (lf 91266713272358) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 1225023081257508872) (lf 878301994438541356) (lf 1098986069003436100) (lf 1225023081257508872)) (node (lf 1531963) (lf 9372081014206750490710) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 135249460822134) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 130852219371542) (lf 1056893) (lf 1056893))) (node (node (lf 10478164998020239958036) (lf 954865386523361338) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564833) (lf 141303216979990) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1098986070614114372) (lf 778333) (lf 778333)) (node (lf 3391789) (lf 1126034055449444374) (lf 3391789) (lf 3391789))) (node (node (lf 101716168319113) (lf 6420223621556246741008) (lf 101716168319113) (lf 101716168319113)) (node (lf 981897982156300482) (lf 141303620386932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 140203773255855) (lf 1098968478562287652) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457393) (lf 891802890870865956) (lf 3457393) (lf 3457393))) (node (node (lf 168229171789875) (lf 9372026949020989390894) (lf 168229171789875) (lf 168229171789875)) (node (lf 50033618231379) (lf 1107960283042856968) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125068344) (lf 134150754304020) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 918823944382414872) (lf 9002902911963730853926) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 7674638256168252833928) (lf 900815593925050414) (lf 8781596043866528170054) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 10805690508) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 115458116829206) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 891803990382395414) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 1144024267454660680) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1728707) (lf 1157555957124677668) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1108000966450266194) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1098969578879221798) (lf 3408193) (lf 3408193))) (node (node (lf 11068532865974057410596) (lf 9371864807339775852568) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 61029271330887) (lf 1157560360137310318) (lf 61029271330887) (lf 61029271330887)) (node (lf 16846332147) (lf 130851414065202) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 909835987386417188) (lf 3219847) (lf 3219847))) (node (node (lf 134153036562613) (lf 7896134305132256542774) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 9224110701968642834440) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204713140467) (lf 1071947978161569812) (lf 140204713140467) (lf 140204713140467)) (node (lf 837759151358033948) (lf 9224480013630762303526) (lf 837759151358033948) (lf 837759151358033948))))) (node (node (node (node (lf 110512261177481) (lf 927831144039825438) (lf 1098993765584617522) (lf 110512261177481)) (node (lf 104465954168998) (lf 9298122885732774887482) (lf 104465954168998) (lf 104465954168998)) (node (lf 65426781003799) (lf 8781532959386884407304) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754468946164) (lf 111063962533908) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 31337759301653) (lf 954862087988478004) (lf 1098993765584830546) (lf 31337759301653)) (node (lf 4228341807) (lf 10335928449) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 90169349603364) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 1071964470836232214) (lf 3490073) (lf 3490073))) (node (node (lf 98967322140834) (lf 1117009266760155220) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646665) (lf 141303619682354) (lf 1646665) (lf 1646665)) (node (lf 16644636840) (lf 91268994875414) (lf 16644636840) (lf 16644636840)) (node (lf 3539279) (lf 111063963222086) (lf 3539279) (lf 3539279))) (node (node (lf 1071961176731410598) (lf 9372026940224896368670) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8191291231262545068174) (lf 78074452557832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 135253487370358) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 783715955024183312) (lf 1107975676206350372) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 918828892453732493) (lf 918826693899681832) (lf 9076689904751377694788) (lf 918828892453732493)) (node (lf 8120639513) (lf 9150548944137946316878) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951430) (lf 9224479997138087886856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204578693311) (lf 135247849947156) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 120409073885339) (lf 954863187500105782) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 17247862804) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 13557137458) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 1071972167417741334) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174537) (lf 1144034163059310682) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512009) (lf 111063963279430) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574799) (lf 130852219633774) (lf 69826572574799) (lf 69826572574799)) (node (lf 3440993) (lf 1126030759062093934) (lf 3440993) (lf 3440993))) (node (node (lf 11879702701) (lf 9372080991117006307372) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 74774038609928) (lf 14027448525) (lf 14027448525)) (node (lf 140204310421719) (lf 115454224023572) (lf 140204310421719) (lf 140204310421719)) (node (lf 734172511369134104) (lf 1125991174495420454) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 79724190736521) (lf 927836092177694764) (lf 9076870048736472842308) (lf 79724190736521)) (node (lf 8254873651) (lf 9372063014101892137072) (lf 8254873651) (lf 8254873651)) (node (lf 14564368585) (lf 9395650580) (lf 14564368585) (lf 14564368585)) (node (lf 2105597) (lf 747687700647411734) (lf 2105597) (lf 2105597))) (node (node (lf 846764701413228684) (lf 1080966176089964602) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548449) (lf 135248588226582) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 108861047275590) (lf 729169) (lf 729169)) (node (lf 3195187) (lf 891802896508174372) (lf 3195187) (lf 3195187))) (node (node (lf 12416524425) (lf 9372080975723843518480) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 1157555960211685458) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 111061815640102) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3211639) (lf 1071946878650040356) (lf 3211639) (lf 3211639))) (node (node (lf 33538661834773) (lf 9150422829054728552500) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953392339) (lf 1071941382837223432) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130745) (lf 891802890870751252) (lf 16712130745) (lf 16712130745)) (node (lf 963877532842246168) (lf 111061815361574) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 46731190542357) (lf 954870335063883822) (lf 1126008766681940038) (lf 46731190542357)) (node (lf 4094009373) (lf 10805674006) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 135249326424086) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408145) (lf 1071947978161569814) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 981896879892283468) (lf 270365) (lf 270365)) (node (lf 5704851525) (lf 1157562554194542628) (lf 5704851525) (lf 5704851525)) (node (lf 1990819) (lf 135249326424172) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 108861986488370) (lf 3522881) (lf 3522881))) (node (node (lf 103365905588388) (lf 9372062965723380514840) (lf 103365905588388) (lf 103365905588388)) (node (lf 131405666967755) (lf 1157562559697469558) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 111063828906052) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 9002902910864219226148) (lf 3391869) (lf 3391869))) (node (node (lf 1499191) (lf 8855401025763917086774) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 909818393321062408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067032763) (lf 107756703334420) (lf 139105067032763) (lf 139105067032763)) (node (lf 954852741669879836) (lf 107759387836466) (lf 954852741669879836) (lf 954852741669879836)))))) (node (node (node (node (node (lf 1122313) (lf 1144003926019784732) (lf 111063962533938) (lf 1122313)) (node (lf 34638307680295) (lf 9372062982216054931510) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 9224119709167897591816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034554964132026) (lf 130849266090004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1243039680132513813) (lf 1080959579020197934) (lf 115462277791826) (lf 1243039680132513813)) (node (lf 12685107357) (lf 108862456823878) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 13557252236) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178773) (lf 108856349179926) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 1144026468625399884) (lf 1319065) (lf 1319065)) (node (lf 116561924366530) (lf 1157559255793827878) (lf 116561924366530) (lf 116561924366530)) (node (lf 892965) (lf 1126034056657453172) (lf 892965) (lf 892965)) (node (lf 3342663) (lf 134150754304050) (lf 3342663) (lf 3342663))) (node (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 738667313829806088) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131093) (lf 1107993270003089476) (lf 8121131093) (lf 8121131093)) (node (lf 3359103) (lf 1071967772995338276) (lf 3359103) (lf 3359103)))) (node (node (node (lf 109962438312073) (lf 981874339568369694) (lf 137447141638194) (lf 109962438312073)) (node (lf 135252682399910) (lf 9298239979323086733370) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804250415315) (lf 9224263824355973709832) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089087) (lf 115462277578772) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007049) (lf 1116991674574110772) (lf 9224480037820018114642) (lf 119309428007049)) (node (lf 8523341879) (lf 108862456840262) (lf 8523341879) (lf 8523341879)) (node (lf 105181121517887267174711324) (lf 91268860756006) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3473693) (lf 945864778902454294) (lf 3473693) (lf 3473693))) (node (node (lf 161631296618535) (lf 981902377450422358) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 111063829061700) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 137454927306954) (lf 115458251046934) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293523) (lf 13557252204) (lf 3293523) (lf 3293523))) (node (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 882783601417551880) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 134149948997740) (lf 2023543) (lf 2023543)) (node (lf 900809545336029200) (lf 9076897052742051069988) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 95668115996815) (lf 981877088682983464) (lf 1098989372907094084) (lf 95668115996815)) (node (lf 12416622761) (lf 9372081009808703979598) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 9530605618) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106334) (lf 1126034055449444372) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 981886983952629915) (lf 1080963977066709046) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 107762944606230) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 135249326424114) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 134148204101654) (lf 3457321) (lf 3457321))) (node (node (lf 92919941079177) (lf 1135043456478969976) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 1098987171535028294) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735787) (lf 90169483345956) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244397) (lf 7748380198661611896868) (lf 3244397) (lf 3244397))) (node (node (lf 11879686289) (lf 8855274920576303972398) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 74770146312200) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516011702) (lf 137447140933652) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 783715955561054232) (lf 8781532975879558823974) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 114910844559503) (lf 1080958479508570156) (lf 945866985710436422) (lf 114910844559503)) (node (lf 137451705696443) (lf 74775448141832) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 135249326424084) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 945846087204503574) (lf 3350935) (lf 3350935))) (node (node (lf 1288081174635479071) (lf 918844288233209928) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1450145) (lf 17248632986) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 115462278053970) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 1125990077131866148) (lf 3391797) (lf 3391797))) (node (node (lf 483375) (lf 7895981166252251250712) (lf 483375) (lf 483375)) (node (lf 112713566560397) (lf 130849266565153) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323012656) (lf 1107976777328672806) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3408249) (lf 909834887874773028) (lf 3408249) (lf 3408249))) (node (node (lf 64324987297813) (lf 9150548929844295155764) (lf 64324987297813) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 7305649318299359805448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056315) (lf 1107975676205760532) (lf 2056315) (lf 2056315)) (node (lf 1144003925751349272) (lf 9002956955159259398182) (lf 1144003925751349272) (lf 1144003925751349272))))) (node (node (node (node (lf 40134926082057) (lf 810737553727979550) (lf 115462277578802) (lf 40134926082057)) (node (lf 34638307581975) (lf 9371864826031473524794) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915848388) (lf 74774038855688) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732084845) (lf 111063828299796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447049751) (lf 1135014320159031342) (lf 130855440597100) (lf 47832447049751)) (node (lf 16980091061) (lf 10805674092) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331803290) (lf 137449289384058) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 130849266090006) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1080977171206242382) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 107760797122610) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712081609) (lf 9529868308) (lf 16712081609) (lf 16712081609)) (node (lf 3457353) (lf 111063829004356) (lf 3457353) (lf 3457353))) (node (node (lf 11142328850567662002214) (lf 9372026939125384740892) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609439694991) (lf 891789701160681480) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 108861181493318) (lf 68727329169461) (lf 68727329169461)) (node (lf 3506559) (lf 945846088949710884) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112711552868493) (lf 1144003926154002462) (lf 1126034055449444402) (lf 112711552868493)) (node (lf 3825655833) (lf 9372080998813587701818) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1107996568135319560) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186097745982) (lf 135253487173652) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454280) (lf 1144013272338382900) (lf 1126034055449444460) (lf 972878685320454280)) (node (lf 12819325111) (lf 141303217242222) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 945847190608822310) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 1107994367903711254) (lf 3440927) (lf 3440927))) (node (node (lf 95668787273890) (lf 1117010366271782998) (lf 95668787273890) (lf 95668787273890)) (node (lf 114912455614661) (lf 141300398391364) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 90170289405988) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 137452510724218) (lf 3424599) (lf 3424599))) (node (node (lf 7583703087) (lf 8855274919476792344620) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1071934785767456776) (lf 5436465169) (lf 5436465169)) (node (lf 69826975031351) (lf 1108016359747272814) (lf 69826975031351) (lf 69826975031351)) (node (lf 963859940119330832) (lf 891803990382493734) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 113261375897743) (lf 783720904101576748) (lf 9002956971651933814852) (lf 113261375897743)) (node (lf 16711622825) (lf 9371927891819419615318) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9530605676) (lf 8120901705) (lf 8120901705)) (node (lf 9445881518900173848766) (lf 107762474844182) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1279055281669775380) (lf 900822190994817082) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1564861) (lf 17248632854) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 945863683283238980) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 1108016358136594454) (lf 3244331) (lf 3244331))) (node (node (lf 11342766217) (lf 6346364587667236257808) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 141301338685522) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507191861423) (lf 945846091231412260) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375473) (lf 9076545771971115532324) (lf 3375473) (lf 3375473))) (node (node (lf 16174686353) (lf 9371909855430677545006) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 74774038626312) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259515448) (lf 107762474844180) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 837759151089598488) (lf 909835987520634918) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 7674566190327676371080) (lf 810743601377476654) (lf 1107996572296069190) (lf 7674566190327676371080)) (node (lf 4094124085) (lf 1098966828892192776) (lf 4094124085) (lf 4094124085)) (node (lf 67626341195859) (lf 107761535320086) (lf 67626341195859) (lf 67626341195859)) (node (lf 3514795) (lf 1107975676205760534) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592731) (lf 1080973872671359048) (lf 122608365592731) (lf 122608365592731)) (node (lf 1614019) (lf 141300801503268) (lf 1614019) (lf 1614019)) (node (lf 2105553) (lf 115458117042258) (lf 2105553) (lf 2105553)) (node (lf 3391803) (lf 111061815738406) (lf 3391803) (lf 3391803))) (node (node (lf 7315267629) (lf 7896017195049270280216) (lf 7315267629) (lf 7315267629)) (node (lf 114362968260748) (lf 141303753916524) (lf 114362968260748) (lf 114362968260748)) (node (lf 16174948529) (lf 13557153842) (lf 16174948529) (lf 16174948529)) (node (lf 3506553) (lf 9002893903664964468772) (lf 3506553) (lf 3506553))) (node (node (lf 134702859460773) (lf 7822257256844736544822) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8781388844198808289288) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 111061814788116) (lf 69827243499579) (lf 69827243499579)) (node (lf 878297595318222876) (lf 9003083055948826001446) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1188989886728962057) (lf 900809546275553310) (lf 135253487173682) (lf 1188989886728962057)) (node (lf 93696104730989123407757334) (lf 9371873833230728282170) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470535) (lf 1125974681821003784) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672121417788) (lf 1098986069003108372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033116695) (lf 900818892459933748) (lf 1108016363773804654) (lf 1252047979033116695)) (node (lf 9298010295745849426076) (lf 17248141332) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369947) (lf 891802895568650276) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 111063828299798) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681447624741) (lf 963886879429279828) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113263121064130) (lf 17247862834) (lf 113263121064130) (lf 113263121064130)) (node (lf 16644964552) (lf 134149948997652) (lf 16644964552) (lf 16644964552)) (node (lf 3359055) (lf 1098986071553638468) (lf 3359055) (lf 3359055))) (node (node (lf 131403384938639) (lf 7896026205547059920926) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1071933686255829000) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028021) (lf 13557153900) (lf 139104933028021) (lf 139104933028021)) (node (lf 734173610343907344) (lf 9224317882944665042980) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 112161729937549) (lf 819747502097350696) (lf 891820485607211076) (lf 112161729937549)) (node (lf 8120639541) (lf 9372026965513663807564) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 1125974681821478920) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578889919) (lf 1126015363751493652) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120407194837147) (lf 918834390481076278) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 107756703195156) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 1125991175703969830) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 134153975529494) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 1144031966183538774) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399367) (lf 1107993268392067105) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 13557252238) (lf 68726792233005) (lf 68726792233005)) (node (lf 3318163) (lf 135250265948268) (lf 3318163) (lf 3318163))) (node (node (lf 3288670225) (lf 9371909854331165917228) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 747672307484491784) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 3355623444) (lf 140204444672215) (lf 140204444672215)) (node (lf 1116982327450206224) (lf 1071947978161668134) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 1225023082331373585) (lf 837764099630121004) (lf 1107993268392394820) (lf 1225023082331373585)) (node (lf 8254890043) (lf 9298239996915272777818) (lf 8254890043) (lf 8254890043)) (node (lf 14564384969) (lf 9395421204) (lf 14564384969) (lf 14564384969)) (node (lf 1056889) (lf 134150754304022) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186381) (lf 954870335869190202) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 134151224066070) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 1107993269868871748) (lf 761937) (lf 761937)) (node (lf 3359023) (lf 1126035154961088534) (lf 3359023) (lf 3359023))) (node (node (lf 12416524453) (lf 7896026197850478526480) (lf 12416524453) (lf 12416524453)) (node (lf 1053955576194228418) (lf 141303754604662) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1144046262788374734) (lf 91268994973734) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3482023) (lf 111061680668708) (lf 3482023) (lf 3482023))) (node (node (lf 168229171806259) (lf 9372062977818008420398) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 1125974681820774408) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712130805) (lf 137449289236500) (lf 16712130805) (lf 16712130805)) (node (lf 927831143637172248) (lf 9076689888258703278118) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 14161240211) (lf 918829992434565166) (lf 9076743949046417866822) (lf 14161240211)) (node (lf 4094074925) (lf 10805674004) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 9396125718) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 111061814788118) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104910) (lf 954875282128011340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 1157559255659610148) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1126015364959780946) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 1107976778133979174) (lf 3440961) (lf 3440961))) (node (node (lf 97318390243469) (lf 9371900836136794882072) (lf 97318390243469) (lf 97318390243469)) (node (lf 1504262754990161999) (lf 1157562559160598638) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 16443662547) (lf 134149948997682) (lf 16443662547) (lf 16443662547)) (node (lf 3244411) (lf 7748524313849688014884) (lf 3244411) (lf 3244411))) (node (node (lf 134152768102564) (lf 9150512902146787754038) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327135158293) (lf 747672308289945608) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140459) (lf 1098969576328445972) (lf 140204713140459) (lf 140204713140459)) (node (lf 900809546141335580) (lf 891820483057057842) (lf 900809546141335580) (lf 900809546141335580))))) (node (node (node (node (lf 110512261243017) (lf 954852741804097566) (lf 1108000964973576242) (lf 110512261243017)) (node (lf 1107989974287311014) (lf 9371909862027747311674) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907527) (lf 9224254817156718952456) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153060609606975676) (lf 945864778902454292) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84626873552489231146975240) (lf 954870335466537012) (lf 1108000964973789266) (lf 84626873552489231146975240)) (node (lf 4228341791) (lf 141298251186212) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 1071946880663797796) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 1098986069003108374) (lf 3522841) (lf 3522841))) (node (node (lf 98967590576290) (lf 1117009268907638868) (lf 98967590576290) (lf 98967590576290)) (node (lf 48933166964805) (lf 135247849472033) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355549610152) (lf 9529868310) (lf 136355549610152) (lf 136355549610152)) (node (lf 3162451) (lf 108861986799686) (lf 3162451) (lf 3162451))) (node (node (lf 1071953480082833550) (lf 9372080983420424912926) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781587041621250719886) (lf 84671925911560) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135043461982863540) (lf 115458251259986) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 878297594512916496) (lf 1125990074984267812) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 96217938927759) (lf 927833893154439208) (lf 9224263857341322543172) (lf 96217938927759)) (node (lf 12416639157) (lf 9371909873022863589454) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 9530605588) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 137447141638164) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194820755) (lf 954870335600754742) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325167) (lf 134148203487252) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 115458116829234) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 1098993765584617494) (lf 3309863) (lf 3309863))) (node (node (lf 26940786647049) (lf 1117024659922944112) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 141300801781830) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574767) (lf 134150754517108) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 747687701452734500) (lf 3473761) (lf 3473761))) (node (node (lf 11879702697) (lf 7896026214343152943150) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1071931485487005704) (lf 14027448521) (lf 14027448521)) (node (lf 135805995245751) (lf 7247937556) (lf 135805995245751) (lf 135805995245751)) (node (lf 734173610880778264) (lf 7305793449980110340134) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 97316511015053) (lf 954857689941966892) (lf 9224444001326417690692) (lf 97316511015053)) (node (lf 11585104751533025091634) (lf 9372081028500401651824) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 108861046964244) (lf 16711885013) (lf 16711885013)) (node (lf 2105593) (lf 90163309215766) (lf 2105593) (lf 2105593))) (node (node (lf 103364831715468) (lf 1116994973108994106) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105533) (lf 141303753916438) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1071965572361470022) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 111061681520676) (lf 3227955) (lf 3227955))) (node (node (lf 6789194545579406164104) (lf 6641539518842936737816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1495245659191222340) (lf 1098993765584617505) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1144045712696787118) (lf 945847190743040038) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3252619) (lf 1098968476816916516) (lf 3252619) (lf 3252619))) (node (node (lf 64325524299827) (lf 9297996781644673400884) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211795902611) (lf 1125984578365767688) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114393) (lf 111061680554004) (lf 16712114393) (lf 16712114393)) (node (lf 981874339165716504) (lf 1098989370893828134) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 46732801155093) (lf 963865988708352046) (lf 9003083073541012045894) (lf 46732801155093)) (node (lf 8389107757) (lf 9396297750) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356763) (lf 137448349712406) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440913) (lf 1098969576328445974) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 1080976071694614604) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 111061815795750) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 137448349712492) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 13557252146) (lf 3547567) (lf 3547567))) (node (node (lf 96768634421388) (lf 9372080980121890029592) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300559) (lf 78074721927176) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 945863683417456708) (lf 2007157) (lf 2007157)) (node (lf 3416479) (lf 9076689887159191650340) (lf 3416479) (lf 3416479))) (node (node (lf 31339772796967) (lf 9298122883533751631926) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 7748380183268449107976) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204578660539) (lf 108856349179924) (lf 140204578660539) (lf 140204578660539)) (node (lf 963859940924637212) (lf 1071964470836232242) (lf 963859940924637212) (lf 963859940924637212)))))))
set_option maxRecDepth 524288 in
private def p41527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1984501865d141213bc275852f233a26ac8c889590ac60dc40188985134627ec50389f90e59281e0c280070cb6197c50384eb05d60b9422991928e5b197432d8a0905021294080865f140e194439649a38cba196c5048281094a040432f8a070ca2160c225872d8baa468c3b345638cb61984501865d141214bc4d5919d030a001c32f8a070ca213ac17582e505be0bdc17f89fb0b06112c24e85d50ece19a439683fd016225cc03e9198830b196c3308a030cba282427785630a5e14b44d589f3233a06148d08371005e00c44ac8985020206ec2528281134619f48d1c6690d46034a8cec65b0cbe281c27582eb05ca08f48d39192830b196c32f8a0713f6112c32e8a090b06198450185630a5a27cc29789ab0ca20ba416f85d50ed219ac33f919d232229c44ac81bb0b4a268c8c58184a33b196c32f8a0713f6112c32e8a090b0619442ea87690cd619fc3308a030ac614b44f9852f135613bc8d189a3068a0dc24d1c02f12b204048ce45638cb6197c503866114061974504865114da0cf41a291a30ac61d4c3358769234e268c4fd8583089617524d1c65b0cbe281c53691a7067a0d143308a032346158c3a9866b0d8a2cbc8d2845312e6007c4d1850d0289469e11d823d1346007c4b951a594da0cf41a2865b0cc2280c8d185630ea619ac3b4865f140e194427585d513f315fc20745638cb61984501865109de13942b4856307660eb41dd853b13e627e44ac837100ba0e8a8d1c1b90376268c00e8958a343196c3308a030cba282417f89f30a5a0d14536519f837646761dd805aa33706ec1dd8568a333261401880dea32f1d9c8cac77f0ef9464e0588972a32313bc17582e9005e01d28c7c583089612742ea83fb0e821d9a8c6c6710d3d462e08c8518a3132dec12e8b1ca30f441c3b3518585d60b7c06f518396d20634581518184ba439a8bfc267019519d63b98674a1f317145b746c18d8243e4187517d80ee00128bdc65b099a13ca8bcc2a304560b328a8d14d22a145de0e2811902bd45d6222865704620a8c2d69138a2e744dc37b431b85e20c6a8afc3c522bd45c689a80d4817302e4002516f820a036a899c4df22660ff28b5c653092617bc26f916b0c5945b626f910b22d744a439c516985ea10d289cc2cd22721bda3c3c7870f121dea8b3c105050e0abc176516587ce122a85ac2e105a242d28b1c5750a0145860de8180a2bf0bfc1a5515d8e020c3a8a2c45d08150c1e17783bf09824514279834d08ba0c1a8adc20d0426329a8acc4e509ce0bb28abc34d0739455637a82cca28b0efc8a284f287cf0f9c1f4857d091d454e1a6836ea2a304cc0af514f85de0c12895d12b05994536085810d02bd452e1778306a29308344b851478ae617128a2c3310739450e1788004a28308246fc513f8af2170a4bec6530cae25f289ec25d03ad44ee3388744a1c704b410e468fa1c61a3a89cc5d3226f19ac3b4513589be1a8c3bf873aa23b447406751338e761d063bf872c8cdf19bc3a084dea2633dfc20d8f94a25f13841ce512d845616bc166910b22571bcc894c7890f0d449e1a6848aa24b1dd434751238efe1b9a57ec1eb059a1b9c3bf86f495f72bec57e82ec8dd303540f586a50ed61ba2890c5790a01447e16782d302f902a608380a8a23b1aa4166866f0df5446e1578264a2333ea488bc5031f3d44562818f84815f041c23280aea227041c057511185de1402887c5031981432620d90c9061d18c632984b50c610c561788314a21b194c25c8630a217194c3185109859a035437a91078efe1a8a882c6590ace440e16687550eae1be23bbc75f0eed44063a787178f121c5a87fc6bd0d231d3434850f585d20b5c291819ca1c315ec8704705a1ea0c32369c7370e091ae635b86b88ccf199c36950fd8cce1b0287dc6c1062243e633387068cc7198c09550dd8416437486250f78cc2197c28b8519063a04d4186812721eb1c1439b86bea1e72d5418850f18a4243be330865b0aad43b620c90e9862243261ed8b558e021dd439046658cba196c5aa86652192181a862c20b03ad19963328b5521d215d486250eb85e60d9c18350c5963a140c58b46878ee61a1a5a4c20b0832439a573c5850b061c9e0ea90e507b11c9639b87268dc31d34392466595ce43ac2ba8579217a43b43328b6d02420b5c172821f16f2198432f865d09d613942828b350a2e0ccc2198b49083227f429489fe8ccb43b409082d705ca087c23586610cbe1b8433286bd2189281609a81288dc3197c32e86e10e4a074c50283d8a1db082c5bc850316dd43ae5aa90e98cba196c16f82d704ca180a873c3db03ae439639387370dc52b9e2408ae6a1c71dd436e50e18cbe196c17282d7043a1712502c58b0b1e281235dc1290cc71aec33186dd03ad437e03f8ac2a1bb04ac86dd0b90db943660e986dd0cc61aec09450d78a0e2bda35bc7730d6d43562858b6ca1a707c42cf50d183b20752867c74d0dc1433602e804a93af16bc4eb4a458b5a29125aac65d0cb613d429290c916aa1812865c50516612d56272848b09ea2d4432f865d0a062d542ce84031653141459450c985ae0b7c13250bfa17e2dca863c17315e9431609490c3826a1462860c7750e011b3e3af86cea17f140c5b450bd96c2140c5ad50bb8d9a42e63ba86ba95ab063456a50b7831a04aa85ac10d0335) (ReplayFast.packedGroup 6 0x159c2bb89070a82140451d89d921ea0daa4bac65b0cba0bac17284eb016225fc32f8974933b158c32e865b05d60b9427580b112fe13bc1a58a49133926ae32f865b0b85267627584e5086a197c32d89758dea15cc2e146f58cba196c17282d70442282432e865b12ea1bd452a498f8ae6278c1f7859c92f703fc11e845301422a442ea47838f061aa63a186a8928b15cc28046f5811a2b7a373d1950de91ad617885008ce319c435a46a3a20615a2339c2f106660c12335c44b01fa08f403e89f88cd30a042528615232e1742112c65d0cb6198452f865f14ba46444bd80ff08a608f411289eb0cd226ac334865b0cc21b9c4ce919112f603fc4a1894505d60b7c06d80b90cd60014514877b01760a7c3398a590d5612c4072466b8cba196c3308a5f0cbe297411289eb0b0a09ec4a189450ca202e40028a290176296424b85ed0c2919a632e865b0cc2297c32f8a5d044a27ac2c286e7133a46444bd823d08a6250c4a2865105ca0b5c045808914a2061411085a70b7e17443b386690d4628e44c78ad5000a01dc2cf866a947303fc252807b14712b5617582df01b51b1e3ab86c6959703fc4fc4225844a2b1617282df140607c254dc65f0cb6451a524c65f0cba100c2bb859c8def0b3405186f70d371dac34d46e785ca0b5c37382210cb619844a18945000a196c33082d709ca0bac07a85a70cbe29748c8897b047a114c07f865d14be19443088077131e19ac25282810afe034c8c385d08dcf196c330919112f6197c37385c50ae615ec335c65d0cb6198452f865f14ba13ac17282df03ea102c33546e7830a196c3308943128a1b9c00249ab931e129403d8a39135602824d1c6f705991b9e32d865f0cc2297427584e505d60b5c37385ad14a210dc03b80f48dcf196c330919112f613ac27286e700ee2b7c21b8a488dcf139417582d701e9184617582df0166036a112c65b0cc246444bd8943128a0b9416f8611000a1b9c0fa86610cbe197432d84eb09ca0b9416b8225043a16740c2808d14a20f7c4d184368dcf198432f865d0cb627ac54d865d0cb6198452f865f14ba16143734a9b8b3e0896330865b09d6139417282d70ae615dc1128437232529260468a508efb0b9416f81fa8cd729243be89ea8c23184456286610cb62a6c33589d515aa0e5c2ae466b9536196c33082e905ae06741cb866a8c23184416b82e9033a061c5628acb0cc2196c87b83730cd7155c87a8ace8c232b1432d865f0cc229748c8897b047a114c07f865d14be19444ea8ad5031606242ac852115a62b8430786110cd545ce8b982cca33b03fc052805b23331a6c3b5867ea327294404681848dd71e24375519185d60b9427580aca26b03f425890dfa26a034a581c23d0ba20294548c76f14db1d0c34e4a3985020352373cb1d160e0b9416b8ad9043a1b9a51bc4df00ae19b439f4739941e1ce2340c69b0ed61cf2336c66d0d0128d63a78a0f8f121aaa2c3c65d0cb62db432f8a610b0e292a4fcc0a5135603524f9c5b50dba1d763ba875c93c7197c32e865b0ae6170c2e2859f082207f40ec89bb87ae43940e949b595a62c5c17282d704422dbc10681849347197c32d85c49333056408e495b96862d6c20c8b6e920f198432e865b120e256c52f498b962e2dbc17282d713e50476085811c92eb197c32e865b14c216b452a495b8a6226f2483c6610cb614b429b89ba8efb161486f41758cc2196c51b865d147614a458b817515e6196c3be89e303c22af23bec2e505be07c2396c34506051b9e10481848dab19c43424175940e197c33081750a2d07a632f865d09d6167c2d28577081105d6087865b0cba28ec3308a370dce001c00e895b020206ec1dd805b0cfa19a436a81e913c604644da852f04fe05d20f4c65b0dce007c4ba801d12b6197c51c865d147616140f446e78cb6197c51c865d14760b9416f86e70afe16140fa89e28dcf268c087865f0cb628e432e8a3b09d60bac17286e712b61cb44c5803b094a0a0408c89e3046e1ba403d89f88dd303f4374472d85d6268c32d865d1476198451b84eb05ca00ac4da852f14da02c455e872d12e91b9e4d180510dce046401b46e78cb613ac17582e513c627e40f4c65f0cb628e411b865d147609ec3308a3703760404087865105d60b7c2298a9100f6262c06d8b030cd21b9c3be81e9120e19ae16686f70cd61da42ea49078cb6197451d8651120e266405a80b7141e28d412d84970c29241e32d8907120a0a7c05c8a0e9607197c32d8a39046e19443b385d49523197c32d8a39046e197451d827b0cc228dc1dd81bb0202043c0f586e70cd219f402b49a38cb60bac16f8a071346037c4c54a078cc2197c28c49f9816225d24d1c65b13f2278c32e8a3b0cc228dc27782eb05d204640ac89b500ea268a501c6610cbe052428c49f98cbe196c51c865d1476198417282d703b216144fc8b6d0b3e2c5c2b9851916de05244f9c9f3160527e632d865d147619842948a3693e7087c105818493571a8c3bf86988eab19b43aa49a3819a05ac297803d15212616330865f0a32007c28b49738eda1c3e3ab870e92b31c343b587528d9719c43654185830a158e330865f0a2d06160c2800709d6196c3308a030cba28242b189f30a5a25622b1c563030a001c32d84eb12b30bac1728abd016225cc396c09b15a5158e0c280070cb6)) (q (ReplayFast.packedGroup 6 0x282658c820b16e9281e32e865b090e15e430049f9a1821b724fbc4350b9127d62c78a5293db095433141858cbe196c4f68a45030927b62d485af13ed27ae241835a8e031c043ba86dd2189278e32e865b090218023b0c3110b661c0c3a6c74d0ec11de63a687788ccb121c33249ab935628fa4ebc9d716e927665a58b7d08322d924ebcb4508322d724e9c6610cba089452b85eb14411c16382812a929b197432d894d0efa287c2f48a1c939f18a44e6c03d138314a4112494d8cba196c4a68a1a937b140c5b049ab93ea16ac51e49a58b56439a4cfc69f0cc2196c509853f142d26763ba915c9323271c2f589d2930b18a42a2469d8cbe196c34e89850b5616a44df49858cb6197c34e81850b5a273a3a4c7750e9125fe87d812a92bb2de45b18a491671253652685eb149d1df62f785ed00791ce63888a430bd62902388c65d0cb6284450b85e914291a7e2a185410449161e052832b0b0e1a7a37ac00b03664672373c1c700e11b26261864e8d571324219469d9382275c4e64685841609740958683a17605a2340c3cf039e01ca328c2950c4518861de91568597039c35587890cf61a8402b82cb01a518661e284f28acf19642b34611879a01c22b1c59b0c41037e08280de89b7071c0c044d58502185a072c4db09aa022c0f480e509bb283c34b43e388ae131c1df84f286c3143c2888024864f0be41d8836085d7137c39c80e8817709ec32a81a90a6e45e437380ba8477112417c832683d3111c04580a081b703f413e80d48177195424e858f0c3102e60f181e71bfd02c626f86810141016e22d80ac807b0f8c01e865d0cb6252c4a6822505d60b7c02d800700ba00144ae823b020206ec1dd8059132219ec06d80b90c2202ec3c48a2f133e296c355829f0962039a02dc1e905ca0b7c32d865d09d6016c2078a4b0cbe2984328865b0cba0bac17284eb016225fc0f48a711586026c56c43e38cba196c8c2823b13210f7e2bc86028477016c0f4865d0cb613ac17282df081e292c11d808109b908ee32e865b03d213ac02d840f1496197c53082e505be1944561405b8cba196c4a5894d00b600120fdc6c10251016e0fd81e90cba196c32f8a6105d613ac17282df0ac62b0c1a280b112fe016c34141fb8cba196c17584eb05ca158c1a280b112fe016c525807d0476264202dc1e909d6102c1f183df13561bd201ec05b007a158c19e833303d2197432d82eb09d60b9416f81fb0162267420789ed12fe2b0c03f8a4a89df0ccc2b141a38af626aa02dc03d0cba196c32f866105d613bc174805b12ba01cc19e851680b700f402d833d00b601440ac802480b700f40f4865d0cb6197c53084eb05ca0b7c02d8a3103462b0c199840f0d07292c328c58b09b9068e32e865b00b628c417582e509d602c44bf803d03d208ec4c8807d14960ccc207405b8cb6197417582e509d602c44bf81e90cbe2984112800b00b629c44ec8a64807b07a432e865b05d613ac17282df034600f405880df12fe264453d807b09bb07d44f643b386ce00d201ec65d0cb60ecc4c884ef05d20bac0d1807312ba197c530822509d60b94058897f09ba0bdc02d8a310ca200244d2803d152d19460d1865b0cba13bc17482eb00e625741d9899109ba13ac112865f14c20b94058897f05ee016c518866114ca00f428c405b88a60eec0dd81010016016c19686850b0f1bfc38844dd8cb6197417582e509d602c44bf81e909de0d2c2078a311496002c03e8a648767197432d894b129a001432e865b076628c427782e905d6068c039895d03d2197432d82eb09d6139417282df0162036c4bf80770176002c205843514b629ac52583d514a90ece0d18a97047707a432e865b1296253417584eb05ca0b7c05880db12fe001403b914503ea292c03f89ec807b07a432e865b05ca0b7c4c8807d00f6292c4f682ff03f6046401e41a38ac6278c1a283b30cb6197426e895d0202001c0d187430d0601620d1c65b0cba158c1a283b313c6001c32f8a61044a194436487590ace14ec0d18121029e269411d814289bb158c1a289e3000e07a432e865b0cbe298417584ef05d201c400e801b134a25fc11d80ff08a613744c28a4b0b0e26f4015899100fa135c05282790d3a27b43a1877d0d92043c0a245878cb6197451d81e9044a14c42c3498583d213ac20744dd8cba196c32f8a6108a607a4275802f005a26f44c8827d130a135e03e849f15950ece00381e90cba196c32f8a61044a0bac27784eb05d2137426b83bb0766257451d8071003a006c017802d134a25fc4de8991047609f4565807d1309278e112865d0cb606e40dd89a5003a25724ecc1e90cba196c27582f707f226120d1c4ef09ca0ba416b81a2933b07a432e865b0cbe298427582e505be07ec20789ed0b16292a4c2c40f1495068e1d181a30cba196c523822513b2150432d86610aba2aba4bac759120f1d0c341476983760eec02b41e983d2197432d8769130a25fa3b4c1e9000e15fc32e865b0cbe2984112865101fe08f422985d50ed21dac33f8907233e2572483c65f03d2158c330801d0a3107a62b1865d0cb6197c530857f05d60b9427580b112fe08f432884530baa1da43b58753133a0ccc50389750626291c11283ad03d2197432d894b129a194427784eb09ca0b9416f82d703e2052408c821d137a2a6c0da84370ad2) (q (ReplayFast.packedGroup 6 0x196c0fe820d21f1481624183589387267c4e1520386ce0d5a5bbc5310a5e28324ebc17d0065253627284eb0866275c4a68b76a403104418751ff81be030a8fec62916e5437e07e827d21bd47ee33884de8b6318a42d851f9841625fa8fbc147023546ae09a91aaa3eb198432d82e905ae06740cd83910aad281e0b5816887bf0b7c16b83df140e09924f1c57d13c547ce330865b0712155a4e8c8910a7a221a4c8c6610cba26424e2c65d13a614fc4e889c4a3e3465437d4a1f943e25d43b449d18a7e274257bca0315ed47be1f7914a93a317ac4e851ed89de2cea5becb0916fa082c59149c7869a12224e1c9c30cc2196c4e389caa3d717a43344b6396c618a45b249c78a7a271a3c6c7550f1947a612a8604a3cf155432751e588b2145a8f1c1c30ae1478615e80f6a3bf117422a8314954b2a8c55284f2a3bb15f4242807707d5476e121821ea3b3013c02491d7838201d28eac5cd0b6527e64fc81d2a3a705248cd8131023a08fc15b8220a3a313341cd51cf81d6065402750f583fa43d28e6c1fd0261472e1598264a393148428051c7890a01dc88e51c5841a075a8e1c2131a3d29460b58a50a3830a0c132517d85ea45f28dfc4850c1546f607a804e951b0a2c0de82ec95172a3454582eca20344042b351bb9ad62c340cc82eca373082c0e951b786d600d28dac50319a946ce1f98df6a36309248d7c461015946b60e48570a357076408e51a98e9a1af28d3cd6b06422e928d2c41d0426025a8d1c419061d4686281904ea33f0f0418b519b829204ba895d12b0c5d465e2ad81cf0095055e0ab81ed83da04728c9c3c90dcd46461a2914ea31f182c3009187851218928c2c2450bc9457e8af8034a2f30e048bbc337062d45c62828f68844f0f9420889ab229d088e11382d1044545ae2818e6ca2bf0a440be515d8806453a8abc20b178d451e28d8517049e1792387c32d0e1e1cea89dc31d060511de23b84f2a26b0004280512d8806452a88ec57d07d9440e02f8032a1ef053409750f583b2074a871c3c70ae142ee28b8dff878215c25a2c5031aa92c162908a129607140c7be4ae1829604ba56fc0c5020a13ca56cc3f707ad2b562828f6c958707040ce4335866a453a37ec23d0df92abe19783168c0f0ccc18b46058c0e13d43024a97842604aa53dc6b3059929c62828d48842344dc3c542058422081437e4a6b8e361cea532c333063129862818f4c94bf453c22a84f294bb11642f24a5b8a0a3d0252cc3d714af0c7452ac3ef229d294e02e802494a304d408d4a4f84c628fa526c30322960c741f78a4b861e291e5aa83d6948b0fbc1eb4a43826604bc0758a4184820882131c26104c528fe2ba85210c16182431d861b05d928f60e9807f07ad28ee1e4807284c7098c1764a39852a037a518c767232a1852517c419083a398a514c197025d25ee14986248f130fdc0f289ba8eff148417887728eeb19bc3c747738216458a347c68f01290b2e07e82ca8ed70a9c896458788a2161a3afc0fd22e11d5e07e911c8e8f0a848b546f587721bd2334c6550cd11d1632b8b028e87126489a43e785ea0f9a26bc44d09ad19ae24f866a8e7f19548c747378cae25ea11dc3b1047507a607f81e8864f126c19344d58caa1352378c24121c5175632b85d48ba7195c2e945cf8cae173a069c0fd01a5033e07e80ce81a303f406840d581fa0352316c6530c5918be329862e80a704040294055820201522e8c6570ba1184e32a861280af040402b45698cb215a2052c0ff0149028607f80a0813f03fc04f40a381fe028a30ac6550c29185e32a86168acb19642b246b38e861aca372c6f10dc91a5637886948d171bc434546938e6e1a4a344c7370d1119e639b86788e371d5c38d47158eae1c5236cc7570db11cbe3b5872e8e1b1dac38646ed8ed61bb2399c77f0e651c4e3bf87128ddf1dfc37747318f121cc239ec75f0e8d19de3ba8676894f1dcc25344df8e8a137a39dc73f09bd1cd639e84de8df71cec26f44a78e6a129a166c6fb05991be637c82cc94430bbc00240e781f6039a071c0fb01c50166080805881d303ec0744a078a4a281a310c4c10c411b2632d86c88ac719742b146518cba1942373c1090dcd1846084861080b7041c02d476982021da250fc6592335287622e915e9437091c8bb4075821201d2037c10900dd01ce084807286070bbc1814071821201c206cc10501b1037608280dc86af0bcc1ab40f9820603e207ac10301e915c6330857087d30bd41f443e585ea0f92180c2ef06010c661788318862f0bc418b43eb85ea0faa1f6c2f507d90d6e179835a8157041c05540ad820e02b2097c10d025d0d56179835486b30bcc1ac46258cba1892098c10d026104ce08681328c9f196c32745e58cbe179208dc10b0235047e085811e81e7040c07940f7820603da326c65b0c99192e32d864a8c93196c32446478cb6191a311c65d0c45187e32e861e8c3b197430e468182121a02396c2ef0e591b163b586c48dfb0b3426f913b0df91bfe28390868de71bcc166469f859a1bfc37e43a5872e0c6a1cfc05d006d06961d284e3073d067e0cf82d3034906160c2869f0d39285e2bb85009413282458246d78f121b5a509c2ef22c52846096851893570c7418747398afa14020c2c1850cbe196c4d543df8cba196c1ef47118e221df432e865b0e71) (ReplayFast.packedGroup 6 0x6142b989b48a6b0bcc00242e985be0b5c13382e88a6711ac1b9835a85d3061401e822505d214a45b642e993b2061401e853305d2183c12e8b168a6726e45b442e9830a00f4112865b05d20b7c16b853316da14bc4d9817d14060674583818d139514ce32f865b030a28b42c0803c830b27640b786610cba0ba416f82d7030a15cc133878d0a662c5c5b6825d0a6a289c29f89c90a162cd40ce45358a6627640b78185162e097438e857316da0b7c16b82670cbe0b942f48ae70b1a07d44ee453382de061416f82d704ce15cc4ec895d129a17ac0d1866105d20b7c59485350a6626bc505898b86ce06024aec529129b05bc0c2894d0ae6140c8c4494d8f1a0b7c16b818504ce1c741e981a30cc2197c32e82e9144e14fc29e89c9142a06740d0838b1422197c32d84eb09ca27da3c6c16f030a15cc85f4185830a2dd44ae85ab0b52262c5b4871d07a6276416f82d704ce1e34873846b0a0a25342778b3092bb262c4ae818516d2197c32e82df05ae099c2948a2a931727640c2898a92bb06144ec895d1317097458c495d830a2dd438e89d90cc2197c16f82d712ba17a4133878d144a16a44d2495d8cc2197416f82d712b906164ec81a30cc20b7c16b862916de099c3c6825d030a17a429489d31316267c1a685331415262e4ec81850c522dbc29a82e905ae27643148b6f0f1a09740c2852905be099c4c8819d0cc22b3c4d7418593b218a43c6825d05be0b5c1338b6f0cc219741748a270a7e06140ce89c88e3b05bc4ec898b0e3a15dc2bd89b1131e2da43148b6e936347f45bc498f931605bc38e857b13b21e3412e860f131d1e363c68b18931f0b7c16b816f0e3a099c2bd898b0cc2197417482e5144e263c501819d043e27244f8853f1411263e16f82d702de1c74133898b0af6276432e82e902fa26c40b9920d0c522bd238ec98b02de2d6c4c7871c931705bc4ec803d131615cc2bd8b610c1e2d6a4c5c03d044a262c2948b5a931700f40b789d90cbe196c17282df05ae15dc13389cd162e2db44c5825d140628b40f9858513c126e63078b72931f15cc4de478d8c522c8238ecb6316b905be0d182f30cc2196c0b785230ab2140408691f482df05bc38e89b915da2c5c03b8ad3136a2d6c55e90f9131e481c3c649b982de27645b4871d162e197c32d862916de170c2e2841103fa2bb403b8b5b157a263c3c6c78916d91df652881688e3b1c740b78b6913b20ba416f82d7162e099c12e89c3033a05bc4ec8b1704ba0b7c16b82670cbe197432d877d0b8a2dbc314803d145a16045248b6c8efb198432f8a108e3b05bc4ec81a305e60b7c16b8b1704ce097438e810d00091c765b481a305e6197432d82e905ae06748c189cb10e627242f4850106a62712295c37702eb039c338871c82df05d44ec81a305e6197432d82e905be0b5c133816f0a561404085817d10ae21b42f5886a8a5727640ba82df05ae099c0b781a30cc2197c32e82e90a462c6412e852b0c1e2dcc2cf877d135e462c0be477d8a5214ae0ba81a30a46276458c825d05be0b5c133816f0cba0ba44d881810cba276412e8661144e14ac0d1852306ce432a388c78d0acd05be0d186610cba1df42918b1904ba05bc4dc8a2716ee0d3c1a88711144612b432e8661144e0eb488083769373068c330852f0a6e089450585e906a2274a3bec1a305e6198432d8501021604348fa8559218d05d64ec81a305e6198432e82e905be0b5c0ba877d13721404085817d04ce215c46e852f11c126e64ec8175137217a44e046678cce05a24dcc03d13b205d43be81a30cc2197416f82d704ce289c29e8a15069e14ae2958a0c830b276401e8629140606124aec267144d06162838af882eb140c4ec865f0cba196c54d85c3139e16742cf83ef03b205d4590825d0e4e14144ae41758cb6197c2e1853b03460bcc17482e505ae18a4112803d02ea14bc4dc821f033a06141a7834d127a14024dcc1a305e6196c17482df021a14041a88acf13712a6e54d8505139a276427584e50c52257459c83d309de10ca4e7c9d9139e2de254dc41113b2197c32d85c503fa2a6c58e918116c24384562c50715ed2a6e32f865b0b8a0b5c1728a9b043926464c882249537197c32e8a49958a167a4eccb71169e47b45a58b710cc2197c17482e505be0b5c28b831d0a0a141c59d8afb14922a6c5b28b230d7e263c36989d9061d2c261b3872c9537197c3308519026a280c584812903fa2a6c5be521587160d6a8f6cb710a0a47b2909c2ad0c5d2ca62828b28a41301dc24280c496f72ddc5054b5787ba122a5a9c4f909fa1804060860296a301740114b4f8a062dea59fc0d30ed21a9e33686a6966b280c5794175a41205d2594c50316691db611e84530ba6159c3aa876c931f197c32e898e9627159c4ba8058960310440fe81fa95df108410981fa959f280c0be41a38346280c577850716a1068e5948acf030e2c04330865f03452b3e58086610cbe196c5678b29167e063428c851716a604d418e85590aba13d41b9830d0e0e43f409481fd0b8a2d5c1058b12959f2c04330865f1652068e59f85190a2e04d418e81270d7e1b4c1878acf0822106c2108b4f03462d5a594cb5109de2ca2908c1fd0b89483e89b8734a41b2dbc0b98af8a41703840c3804ea4130894296803ca40f197c32d8411083a170c5b750f98cbe)))) (q (q (ReplayFast.packedGroup 6 0x19b437c50cb811208bc53d80e8a18f0d9c9018359153609a418150bf829e04c4013851d048613ca85ec17903f137366e68de507ea3dba6e6c3f307ee376a5bec4bf08692de607f80fb0836024a5bbc46122252dd605b80dc96e7132c07a4b71804e01ca5b7c03101bd2db60e3807496d710140fc4b6986320efc18d4b65851607c25b1c359077a0d6a5b0c17f10b52d76268864a96b7453c1e2830496af13d41f64b4f86ce0d525a6c525231d2d06198914e931f0ef42be911d131e0faa58dc3ff229d2a9e1fa83d89533148c1ad49af89820d624abc46b135e255c54c8a89154e2a92559c3330a352a9e16e82e7020a0424019817d159a040c024804706e62a9c4d98b3c954f13c417382d5072e15c40ce83330292146a552c4f106d62a5254cc95715512a1e0ce8046936b042408289b492af255c1a68a95150e255c1b989af08d643a420d8a7c950f2a645438a74951f14145474a8795d22a1a54cc957069a2a560848105006927fe2828ae293af18cc2ab495792ae04240828351165e26d601a8a7492af255c54c810b132f042408282dd05ce275a4abc2f3152a2a9455984ed09ce26bc1e9843708d604240828a9907662a9c16a91630c962c6c4ab831b164a14145a04957883a0f6c39486e50e42430416e86230212040c08290e9061e0eac4da820d238a255c4cb8983140227fc15084bb094a0b2a58dcac70a0a2b42559c2e305aa0882558c2dd05aa099a553cb2f15652a9654c8109020604141d9804915492a5617989450212041454c83b3152a2ba4552caa10a1214145b54aa189da139c2788aa4952b26bc084810515320ecc5508a8b15292a8658d850916192a56084810505c60b74173803303ea05f408e8149154e2a545504a998212040c0248a74952b2ac454c8a951697106c10487889687106c10490e696770c7459cc1350a392cbe084810300912ba6084810307160122545c1090206041459c8034935f26bc084810515160ecc59d8b2f15d12cee2418ae30a0a2baa545c2e305ba0b9c16a8a8b09062a0259cc34d009126be5728103020a0b7416a8b4d00ee48244d74b3583c20752598c5d70b3d2cbe17182dd05ce0b542418a8b021204141d98b2d165314145ac4b2381aa03a4590ca0f0d412c7634d89a2963312f415680e6962f0a0430a4b0781a61a9c02b4afb8bae147257cc37300912bde09a813095eb090c0984af3848e08fc0984aef86422bba576c4bf16ad2b9e19e83168307164c0fa417f82fe0b6c0c14adf804e008422b83cd03f12b4e0dd83bb0acd2b3e27d859d0b420a3c12381f6958b0af4268854d0c9d10f611e84530146466402c4439887a138421c4abd85e20bcc1df839c8e6b0ed424d8734955b08f42e84a9f89a203e20bcc45d08aa0c620bbc17702f207da2e0c2bb099217043274563851e158a54dc38b06ad157618d855b0aba148430c4a8d8a460e441ab4a5f88360f5a528c3cd0a35051e0a3919b023a47dc01ec131056e08fc01e4a4f8582134407b4a498b0a3a4251fc4c30bfe192a4fac2bf13e928b615d864a944f289c1ab4305897e07e422b8455060928ae22a81f8944f452c1ac830308ba13041df81f8944b0c5c18d89d3897e274a511c4cb23c128560cb81329423046c145811c941b05240984a0b8506047a504c3bd0741280e00c911293ef133432649f5899a479a00bc09b002d27c626084c707d927b6261864a93c7120488e49e1829e04ba4eec3cf13b3073c2b849d388ae0b5a4e7c287017a45ba4e6c33103f1272e15c89c9899603e24e2c4cf09a2157a4e1c1c5050a07da4e0c3130b8526f60a4851c8d171a2c39449b98212041c0a38020936b2c342828b149367106c87449b185ba0b9c0be49af84ce030a4d2c4cb01e5267e04b831113231a54383498f88aa257626381f892b718cc2e1494d8566131406080f48f1b0a448b7471d8aae010c2ac46e18a4a0d6234ec5bb2309196e297865a8ccb14848b1466180f6111c050465f853608ac8aa465d894a14dc06987830c2d196e0da85648c33132415d85c10c95181614986228b03119c12891128a53073c03a44f388ce02b2277c3410a3913ae240835889cb00ec01a81c700e511de0a6821902610f8e74583f31d0900f601e8a8c87bf00f48dd4307807a293a176c03d147d0ba601e8a5e85cb00f456f42df807a11da131c03d04c50b5e01e861884d700f41f14269807a0c1a112c03d22cd07e601e84f283ef00f417641a384ba37320c2c269059e09aa0b7c1f905b207da01ec03d02de15d411282d721ae00f40b7857505ae2c740d1852507be2de40c28b730cba196c5018b070cca063410589ed0c090b5e2818225830a00f40b78575034614941ef89e309d6139417282d716de2db41128af30a122cbc50184ef230647d410f84330d39089601e816f0aea43520c2c03d21e20dcc27281a30a4a278c27583df23e610cc112816f0aea197432d82df16862c5c4ad8b6d062243a4381846b23d2061216fc1a3007a1494330865b0ab247d40b785750a062b12112c03d02de15d40d1852513c642f20c2c65f0cba433c37081d507ae162c4fa416f834600f4292865d0cb60b7c16b86010c06121c132403d830a068c0b784f50cc2196c01e855923ea43bc1c8850714062a7a0c2c16f09ea00f40d190ef07222ab201ec185007a0894294816f05d2) (q (ReplayFast.packedGroup 6 0x3ad451285091d8e38dc18b831b066e10c40fc53238002000c98093218a0a3ad298fc5051de14c762828e7aa4c3071c930531ba2e6174298cc003000238dc57353178992193277bc20d1ded4c56104820d1fd14c4620492249c6f4c444a24dd79c6e01dc6eb53139c6601dc6e9531189ea4c3c2eb831325934b242e1530f8bae459c28e81cd1bfd46ae390872921721b9409491ab23714c3612e8bf4932f148c4cb530b8a4a0d6a984c41d24b24712983cf4f0ae63d32982c57324494c0e88580e90ce319c43c845bd8712148c512831b0a020b5417384e709da2ba40cd84370b7a157a980c525224148962eb85a095372ba41c5922515354bfe04d81d90109270609491ab03a515260018001128a15242a8857322ce175c4e052fd8bae170a97dc33d029e04bc28d8025079e478a931c159067a4bcc931522b8dba026c91552f98bae047c302859ea5ef10242d052f5867a42fa979c4f30a394bc60a4803d0262047408d8a1105aa13c417181f5235a45541104ef984ba3be201ed19b0292047401e811aa5df084c0944af382922bca963c5c70b864b1c18d4a07823e061c503455d872e065c2ae8a14a5db07bc08f4af3823a046c5088131025e2bcc0de8181056e2a940bb52658a4a4992512c52314493bde72c82091ded1ce62928738a5d707947be52e9857e15544fb52e79caa01dc75e52e58426382a971c03306e14b860f281d292e7174c4b9832aa5bf0cf494052dd8136021296dc2d901594b66512838925af255c1ad52d5872a0e0c0fc52d388620e5418d521ba43600921c9c43107260c6a968c48706b149b602e8034a4cb499423d926ca59f19342e2526586b649941ac433b88520cec18c52cd856e066a95fcae9257d4b2e0c68662932f0e24512835709e2265c1b852c98b8e4b1e15d89f6a58b08348c452c386724b062148318a57f2a6c1c58317244a0c6a95ec48b0c154aee15980f4a573403c03b8efea56f399c03b8e48a56b189430152b39f0601dc76f46d78dae063a958c7411522028a957c0771bc1394e75d80771ca54ab67c780771dc54aae89b8740a553133c07a52a783ce408a5aad27716aa297a952c6870db5485e0e59216a5470fd41f98e3aa31b46343c252a183c2319294fc3f714bd4a7622e846116a14a6e243835aa53309f406950e5a1ca0f6a94bc05d00414a5602e8032a5271c1c394853289af09cc26b529181320212947d0c123454a36190830c93e708344f951cd829e4732945c1e501094a2609d86f2a5030174940528787f24272942c2cf05a64a0e0be9270a5032d4490cd219004949fe93a8020a4fb106c18850f3883643cc52f527b81c2012293cc2bd01e949de20d830ea4eb02a40568465004949ce22a8408a4e345bc019526f8982123a936d24d03f20dec1ab526b877a0daa934c1c9039e00da933c35b097e1232932c387249928ee0198a3b0075498e19e8026a4c30a2c0be525f820a0424019525d88aa103a92dc28303e5496687283d6a4af01ac01b5255868e0092929c2bf0b8949461b5803aa49f0abc0fb524d86ca07e2215c38708560c6a925c321061d29060998a41025d276e0a78130932b1e3401b4993850e45ba4aec35b16c625724b7c2bd0abd25ae4ed8993011625aa4afc95f132a02244b7495f811e02344af5249806a0a4401b5247881e0fa24b6c0ab12d9491615e80f8a48707040395237a46e345c0f08d76a483109491fc339063148f615f864ca4772c6491cc6710ee148de0f181e71a1d48d631985c4a467053c0134a2587120d6c5128356a463130c2ab4533862214cc1ed522f890213ac4c7835aa45b0cf418c522ba24a0252914c1391759489e2ed85c2a44b274c1ad52238386066a37ec0ff0df9432e07f90ca8ed7194c3b546f781fe1bda351c1010d4543c607f90f0a4430abc11050df8946437a2c3c0ff0b0d1d1e2578746a3e70a6c8f94217845a085a39ac1010e692d6e1778b5a8cbf09bc32f430585de0c124e6c32f13990bb64ff82ec8deb114437a474581fe1d12909c3bd2425481e0dd9206a3db06bc8f64b6182162d8290fc5212241198611a86608cbb09fc32e474188a61d022b2c3bb0ac92c5e2528b1693af14844eb4b1b86822c6a556c453155913ae29284ea92b715e44ad49eb85ea27aa26ac4a509a91bc615b86f0a3d30ad48f4521d85722dca5b7c29116dd2d761608b5c953f0b0454f41479372051a34ec4590d3914a61e7852889e709442794a3f856a28fa90dc023243309340565217878601c2909c3bf0605483616982e10439481e1dd805712ea15928fec421061d47e622785d2a3ef06f40cd51f5849207d28f9c26f04561be28f6c5410acd1bae17082db03e1085e1558447011a16bc09180a3042e1bac34b51e98bfe479e261864c8e8308f42e943fd814a0ff43a08698a3771a6c05146f788a608f437b46a383760eec3515199883229322fac5f52221463e1c88a98a31716ac4bf45658376159237ec4530df9462631485b48d0b0634342518589e22bae17982ef06d527fe0818105018e27fc57246a78d4e01624ffc103020a031c5758a81021204141d989fea307056408d51678bae145a8aac5d70a3144e611a84d6948f291c1885101883247e287cc187008d43c611e8453227143be31286088e231c4431750e1897a484a518ca310ba9435e2bf85d4a1ab) (ReplayFast.packedGroup 6 0x6240c5912521721a24392877714a604a4553936d026a11bc7bc811d03b20214043809d0136051436186c722521be488582810be1294e07d80ff0121164e0ac8a5284b729bc36883f50a1a096c00180010b2614142848b5520460c741908945168e2de68e98fb4968f2f8c85f8f3e8b2729bc36883f514be1c8486090b9224a106c286825b0006000418790f3063a0c841b985050a12408c4a28b47000600046078159023a14742c98500968f3d848d28a972416351a537c25b094f16f4804425b8da20fd428685050a124da420d8a5f26c643cc5aa87210e3e1b8c3b183ab063a0bec18f8321224a2de412d825d03ae075410481d914de2d1c5f9425b841a4c242da81d3012a025c12d86530c5617bc2f5807b01ce129c8fd4b47a3a62d1a537c003000225145378feaa6d3142428686d107ea16f4001800126d20974984936b1efe474c7eb536b928a281a9b4c5090a0a1b441fa85bd2696000c0009079128a41ea5f9cf4f133230125a3d0bf17e529be5a3814714dd2d1e85f8bf0940f3f547be8b4700791b462828dbf0a0a38149a793630dc61b4428485050a1a09748e281d703aa07f410481d926ca281c9b58df302664da40c3816902d6047c2eb8de4940f000c0009371128a04cc5038de4a6e3000c00089451bed4dbe1e3935ca6db194c32a85f0a6d7148c6f78af31bbd4da627a9367826617142e384c924794d969b28df8938308244e05365a3a6379a9b1c6d30e4a49dc17e8a5ea6c304d428d52258bae4894988845d09d2459c9afc51d26bb07342b8534f8b7a4d3a9adc5bd0a0a41f29acc52312894d5e2828f5a966315cc59853558a0a3faa9a9c5730bae1672804c50520114d462828ea8a69f141471045bd87a616f2810c5052041427e2868f5ea04314248114b1583b24b7a347d0270a4a40422dec68f213e0cec28685bd269925de0e580728b7b0fd419d850505ee2c5481090110b7a001c04d8d7307164afc18b831b0a4a0ce419b9027015607e421884c9081240943148976a69b141470253338ae6175c963468f8a0a0cec347509f867628962828e8c8d1f2c5451290108b7b14147ad9263181d0cee347833b0a0a16f484f909b210e367c96592bf0a4a4282347c5bd0a0a1a3a84fc5bd1c7314147294b598a0a427a347cb59144a421a19dc50d067614142de8fe2867716f419d850523a63e3a345c1d9026a43622dec68b07ea38e42de833b0d1e4ccc9a5c209083a0f5c3908729224a42e43ae86e5234a025454b81290b6a46e48e280fb053e02740d586531632077453d534984ba43729a3c241043d4d16160864ea68714247a653418a0a35427cfc5051f3d4ce62848e6c9c7316f419d8e3926721a2a99fc20d083a26ea99cd33f0a1a0fd4999820d083a0f5c3908729224a1b948e2825d26724bd46198bf4a6731434106841d0f1214147cd8505000600042ba85010a4a3e1299bc00300021992999c50d263314147ce52ff8a123e9a8d5c50d1e9d42ae2828de29c7316f43474d138a0a39a2347c5050a1a39a2345c5bd0a0a14346f145bd8d1e0cec001800123561a2c09085bd1a2538de095816703ad344e68983f51c6e141485592cb1b524bec8584d138a0a38e49658e3f25f6344a345c68b23554bee29292be9fdb474c7f651ab8d1e46ac97d932d07ea4bfa502ca0502394bfe28292ff1a511dce2928772a5ff4afc1c58525063610441eb87290dca431412e8ecaa5f70cec2828ec8a3574c742828ad100791a3e990833b0a0a1a3c99b83f5212638de20e83d7041246aa347d3210d171a2c19d85050d1e0fd47f6820d083a0f5c3909263224a3004619c09b01291a3e345868e95e314147ee496d831a3b12347c5051be51a2e8e9833b8d1e1a2c19d8e370a0a4bec0008003260242847f192cb21351a3e345850526721a2c19d92f10a0a2d64512468b8d160004001833b26021414347896d0a1a14245f693191f35265e7cf92cb1f311a3e2828a250a1a2bc2345d333132e38dc19d92fb0002000c98085050d1e026c34585091fd642bc96590a88d1f498c282868f18664b2c61b52fb800600042de49978a1a0004001833b2602141417b92ff132e4bec4b68beca5ff4bc496cc52325b14b7e2b9931086770cec282908686770cec286908f8a0a3e124b6d2c326660fd471b850505ee026c345840d02de25b40f081e51f3525b6003809b12d91a2e961933307ea0bdc2b985d726224b1c0ec8411010a1a2c1eb4a6f94de00f2347c50524c6300219dd3331c6e4bfc579833b0a0a423c7ee92cb21290cee347809b0a0a30ac19d92de8d1f14147ee90951b2e082412e83a503ae104434752ff8a0a4bfc9a052df9b2e4b7c67453418a1a3e1299fc5050a1a3d2299ec09b03a64cee9528084a5ff38dc99980030002487c2bc8af307ea141417b908f1fba08240c6850902564b0c93190910d7e4c44615868925fd4ce62868f8ea66b093488953338002000c99985010ae64c9e2829326a667143499952cb84124b2a522c41114894cce28293331bc638dc28293351be6082499b85231c724b2e12e92caa66f1414714533595e6148c97853339c7e4cc60018001260238a2579c2f715e54cbe2828e3ea65b14146df532b8a124272994c5091b4d4c962829324a64f142471d53258a123cd2991c5050a123b1a71bd3230a0a000c0008ad12586))) (q (ReplayFast.packedGroup 6 0x5843e347c58f8a05843e447d18f9e1f44002537d87920db25afc243235d2cce0e3817a9043208440f80049033205c40c8004902b0b3c8b748139026205400246e780561b9a595c02d01b92afe1e4802d06dd2aee1e7937c956f2adc5958abb07f22d7a55bcabf156e0fdc5994abf87e60fd455f539582223b7a9c9c02d06e14e4614681f0a71f0a440fb81c5038e00829c6c41d07ad295652a8a5ea713090c9c4538b8552039a927c23f249d4cee0c68126930b0fdc0f2933b25c117ce4c286290be54e2622d911292d7257c4b55387898607e2517ca2f08363dfa9c2d1311cdd42f685e83a28ef30f042a791e28e970d3424745f38be61de43a551b3a3663f0c7e483f71bd546ce9c291b31be14e161fc83f51fcd4e0e21c843708ae0c5a954c0472552012a9c0c5ad1cdd08ce11986f2a6ff133c02080f2a6fb073c038537b8aee0faa9bcc1d30dba43048fe5377856e070c0fb53758aee100c1f4537388aa25729b8c455097e07e29a6d34d0b394c06980914ea6d70efc9b4c3c10a2d4d964818b610a5e23fa9b1c3c7078a145a9adc51d269f145c0e6914ca69b0a3c0f8534b8572087a99ccb6322f60d6a998c18504ce0acc062532f850607c2996c5990a394c86264860aa603452c4e983eaa5e709040af52d1848e4a6e125851ca4eb225c44d830b1141467e19b919f0a2d496606184c5019148ee1b38302a45f221c427852f1119489612e8bdea3f7141466e499787162a9a2dec5bd010a042c29a45bd8b7a14348fd85250a4614144cb51fb8a1a1a3c95f9340a3db137407351cd864204e40fd50cb854a432a3b5c4b50ed51a8e32c86a2a34b04348905123821a251239cc2f30e7142fe292922e96b72d6c8a54afd875a47b209ec13d02762bf27f6c24903e538de23e835a97eb09747ec468b823e1a2c08d4bf38a0a2fb25bcc5051b1d2d1e1799300967b042c4a24af3838a0a4c0c04ad7850a09921c4c38906352b4628290789593042c0024a07879646b2502c2f3021a14948b146f995ce0cf498746c7898e172a12dc10d0a6902761c5831a810b021404e9320810b021404e8a24810b1be404285250006000412d912123a5096e12d86f90d8e0fd404e8505140a1b4473d4a058002000c0428525013a14148908ec884b7027412d46f9810a149404e8003000214348b193388d8f0274996468f8a0a3de22d9c7030e0e433c253d0fd063f46e436390c483d70dcc879409d813a02142f385050d1e07ac1fa84a7010a027452f8721063e16cc282850d0a1243cc3ae90b90df228145bc8f3e940b106c0018001202e405454b82130cca16d42a190128b6702142f38003000214143479120863f129c0f583f5010a0f4c8798373154e01e20f5d34d013b129c20d808507a6281428481eb07ea01e48798b5514be0dcc18f87210e5202742868aa7224a1d743728ac9041a16d42d981d3012e08dc91d85d483d7129c20d8509140a281c286936326ca1b8c3b1820d238a16cc0e9823704de07ac89187670baa113c2258b5495933e2c8e98fe094e714949684a05894e02141e9850914e60fd403c90f316aa0dcc18e8321013a14342828aa70b4e28145798fdc954f149494d4a73810a14149984a07894e16f610493630d7e1b8c71b44a7894e16f42829068894f16f4804850d010a14942de83d3269e0fd403c84870a0a1424253907b083a4d2c106930907ae0954390875d0b6a189c3058575140d28167c58f451f122fa42eb896d829e147237cc0030002458c8e98f5e894f000c0009120810b021425385051d951b4620c86f907ae1c8439490b90dca1b1c8dc44a7810a129c2829026894f129c4b683f516aa0c8418e809d010a1434368496d810a4cba3bec5b3063a173428e46d18da21df485f8bf48efb051c539803c8da33d44603815925e6009a253d35b010b02145128085094e097428685050da23ad23a4c18d0d9d1b462918e6915a200f473d896d0d9d151607e85448d8f07640e88a048a8b03fc04144a78da2021412e85450a1214141fa86c70e92000c000877d128a474c740841907ae1c8439490c10dca492c0ea84a717891df656b803d1cfd1d2612e86f90006000476389451d911be620c925921891b3e37c81d903aa1b7436f90b90d9e1df409346f9823a047c09a816b0d06049a363c5090a1a000c0008e6d128a39bc20c83d70e421ca486086e5249643140eb8bc3239a39722a2c0850b7a3a9404286d10a1216f412e850d1cc6000c0008ac91d5a251401e8eaf1cea431469186dd0dc61d243928aa708d60d6c1b983911d5618a40c68544894f07644cc425b8b7a4d42042c6d107ea021412d85051ae633045aa831d064214347ad8593181d096e253808584b61b441fa83d305ee021452f87230e521b3c372809d0a1a097498481d703aa07f40ec81e50d8e047c0b58169030e04cc28286f894df11542e346f99fd63f7427a8523244a3fb2363c3d305ee14147c284f50a463e749128f9a813b0fd452f87290dca1c8485c91252182106c104830f025604a404a81d3012e43cc18e8321030e04d404c81d903c203841b98027023a013c5d0408584b61434042850501391b0e10d8195026511be93a9296813b16f404e846f0a464bc47e9446f9f9e2cf401e409d8b7a3de2042c50d0da20fd42de934b0412141412e92cb03ae198c36e86e30dbe) (q (ReplayFast.packedGroup 6 0x4e749c3538f9b9a3da47c983f91bc14e1e0858ee6a6ef152c4fb537383ce3172953c85f01021faa951ce2d03c24052943d373254e4a8c9435373a09a41541fb8e12a6e3452c01d8cd119f60fe4631533182160714998533982164cc6142817aa603093401d8035038a00648a652d785264b5608581c902f94a9e70992a31c61381670281e1254d381670281e31c754996085828516b600d40e3817ca4c30004998525f87520dda927c8ab01022482926c10d037a0672919c2850191474e2868faca38314346f54a5b94b63d223c1c783162d466e00082832661323e647825d1905461608590c782e6326285fc8d1120a17ac86390bea2f7042c9c850f98b0628c2863c10b02e6329285fccff04ba330285ec10b1e7205cc7734f3391c2237c2c188d496f71ff417c87f896db05cc6454b6b803e45325afc50519152d6e085817e965f001c0514b2d84ce1f4237dc4ad07521bea4d8c10d13612ca6085803524c200ea593c95702dd2c9628690428dd7042c3754b11900a14dc3fc4b0d8566470257fc10d1b8637dc1048e0895d306ec02c4ae585b60b840fa4ae386362da426081f895bf03141438266959f04ac87f8096959b0c6c18c81330262145450692e90b9128f636e87211479296620c86dd0dc643043928a58958f0a548b74ab195622f8c5f881e517692ac65588c1303ce2ee2558c1e303c22f02555c33f06052aa62638303077a0ba2552c50d1547141c7894aa1a4de0fb254ac5771527100c01c4a8f86062a2e1b482e895133c9c2838ede950b14147c74a839e66097478049ad96f626b245dc8b911760012540c32116a900e601c83e894fb43ec09348e7877e0f2c4eb48e591ca239c280403980724c02515c039145529de01c937694eb00e49b94a2780724ce24aec03912b927fe01c938693a700e49b849cd8072493a4e1c039217926f601c938e807b00e401e49b580724b524d1c03924c9263e01c90be931700e4926495780722daa370c039218d05de01c81768d9b00e4567467380722b7a333c03913a5152601c8b5a89e300e44c744ed8072270a182c0390609139e01c89cc89bb00e4513430780720c1a174c03905d10b7e01c82de84c700e413142d780720b5a135c03904d509a601c8268876700e48bd41f9807207e20fbc03903ed0b9e1b1835685c70d8c18142dd80720c549b8835a85ab276c5af923282d3194c15389a2821300bc5b6410781da4762082c37324f9040e17791228073199c081810505ba0b544ab80c700722a5454486e104cd00e608280390212041c01983b302d1041e53a803909ce199c081810512ae031403b84ed09e210d400080c705de29f4171810905ba0b9c16a81070092011c26e836707220d3c133819d224228141108a9303ea25ac53b81e5150513c6081810909e201241c584dc89e3152427889b48a93199c081810512ae031403b803909da139c53286730c0e10dc2a4840a89e300e427384f10d9a26f401c82dd05ce262a4dec105021200cc53a44dd8212041426e8a88933717ac3344667807204240828ae507662a022a3c57d07c9060e1f0914a82930fbc5aa40398072060c278814906e1060e2a3846b13fe095453e81090206041416e82d503062b8c4de8b2d1542099c57480470a4a2a1459281870066106c0b586672525060e0c180388a8f00e40c18547165a26f4571497984121a2a2a3c4f100720dac551895713fe09541e98a7d09da139c081810715d22c9421a841b12f2266c04490e7161900e601c8aa300722a2c2a38a7d15d22cbc37084eb164a0dcc23589b316592a2e59380398a8e00e40a48a73150100e6084810502d200e4547454785ba0b54133854694fb2a2c53e4a5994b2468a545cacd021204141d98149158d26f603b8483137913760b4803281c713740714a0d8af2171a4d0c5710a2d1b06360812a92c70314132495593422554005896282930424082925f029200d24dec103020a03124dcc139024d26c62a7819c8d9b0e8430345bf83fa10444dd454792ae27fa217c5c50a8e145a0b4c169085e4ea4554442f8d9a26c421785bf063126c60b486cd1362042c17889b9243e4bc2366c16913620b8c16a8221141905a65548109020643e457f8acd02d21b3485c812b04122c420b4c16b12ae27fc12a81689373139c16e82d504ce12244ff45bf85ba0b9c1998aa5030106860af851a830713c41b541499362052417b8aa527564614081810505ba0b540c1895713fe0684904826483432ac44ff41838216060c00280851555060e17b8aa503060e4496b41838212040c17382d5150d052617b8aa5021a052412d8a8b010a27fc59482dd05aa45f413241499362466c17b8aa505ce0b540d09185275626e408684ed09e20524280818306960e2409885bf23a5060e0a4811d021a140417182dd030626f28cdd19b13614eae16e82d506a2149413389fea753139c084810309e2011c024819707354e9e126805aa74b4e7c05653a393220c3a9d0c45f07d14e7e22d846107d12c760e58074813f03ec044822f163a027a9cec25d1db14e6e16882cf03e14e66147861e92a7171c3254951849202b23e4c5fb16b91e1e25a85eb0c5a1e1c30a47338606102237dc4950df611ce399847286570c2c195437986160de23e2c7d10f8a1f24002494f92a2253c0b08952a72f043410e47c98f86) (ReplayFast.packedGroup 6 0x1b148948a0f0282443410980e8a777043427c80ed098a00fc1ad93e91ddd20662ee82e11626001c03993ab0d8e1784127824501fe003c9dd850f27f62064046808911da132c40b4819a85e23d41538653062e12a427e8001021a206402788750996131409188ed07da4faa40cc001021608a416c82e1007e2064312817d01d223cc42c8a0f04f606c4379542f821a0b8416884d1009e50862a6819ca77713f4000810d0216231c5e9831b12560234a0a85af1286130c1f693eb0272082c72f53ab800e2c4c363824b048a094417087cb2776003c3d0889700e6118c0fc93ab0a1e22929d5c4a911361f2c449810d09f20b84168856103720eb45e988a1011a4eac437855b0246150473e53ab821a067401f853b101e159c15292ff946a03a25e9c10d09f20b8416884c90996155c0ce804e96271b1c125825116264bfc3e593bb001e1e841e688969627093c5898bd3079e146a5e9c2510496093c9d58bd31626091444986c7021a0b84168941928620672589c2510496093c9d58bd3048a224c1d386c7079a0f2c3d088a5036e2c4ca0cc10d10de012c0918ba29627043417082d1033a14ec58953ab80420f3401352ff8d8e1784127824504a20b641689421285e42d4a0c83cd078a01242ee833f286604e408593ab04164bfc7b853aba7563d7aa19c10d021650cc0e881131e7d50cea198009286950ce27c835700020434a1987d0a86b13e41ab810d0f4a50ce13280b5006a32b2a0cd419049e50c62b5851aa85f3044a0c542d8f8e00243ce542b9a8a142c6b2541984a2093c36382e105a204340ce82452842506427c942d079a0f14a15542d821a13e428d83cf078e50ae025942986ae3572a10c7cd27f600241e687a2a8334fa4091800f001221d41e6879ca81306344384c1189f215ac2ad4bef97ee300c0f18be097a717840858ab08e9f13e42b585568d8f1784086810b049e092c122825105c20b4441a94090bba2f4c363883f2852138c3a794210ce606743278833109a150c5f79419182150a612786c70bba17845e9940904a21f041258835048a20dc27c810b03f250a4287942b108a4fdca0a85af109a130c1ad9422a857212441f87c1106e043427c810b0992132c4268557101214f40448e8f1cfa082ca0a54298216009c55846c797a6092c12788350bc2091412894270d8d2f4ea04824b049e20d42f0824504a21164231802717a5509e1df94258782146aa11ceb71cca078c744541983c630e2a09c0210f8220dc404804901122e725e9c7c102164fdc5e1cbc3178e078c5e954098bba093c12887c12832504c41f84e30bc6092c41a8245106e178408682e105a250840ce864f106621342a194230a3620ec1e79408a847043427c83cd078a012c1ab8d6f1ac6082c6d754218e9e138c8bc843a8e9f20fc27183a70f8220dc08582d1108a4fdc25994150b5e2134327853b0ad621248a383cd0f322b4c3a7941f8e2e0ddaa0cc5e30496093c41a82510f82091441b85e109fa0004086810b03f21b1c2ee9419063621149fb94150b5e213426183ed27d65076105941b9d0e106474554198bc617842ee824f04a2091412588350d8e20fc0fc84a90f8220dc08684f905c20b4426584c91012213404482a5283220ec28788490aae14f47678e8f041639f2a0cc809107e001c086831d00160eac28d87990d02013c074819d0d6214ec38d83768d8f07e427e83b30d8e1f0441b810b03f20ecc26784c7109a4fcc42294178b5e50567498e6f03c63b4aa09c3c3077e50463cc940f801620eaa06c20d04123012a05c00d0fa542fe42d90bf120550260058798a80f20fc41d830b10895016004800f0f4d500e2648600a61b113422888ea89af20d444b87f1113a003c26b4c07821a09746034be382164c345f154019066044442753ff86163c729fec209041637129fdc837001e22d29fcc4cb08654fde41b808d10894fd642e830b10c54fce9f988c10112208a9f9c08b011a20425d9c13917651fee3fb87ff06161fea9f8c07f00f61ff2591c0010f9a1f2c3ea87d90fb61efc3e887bd09364edc152808f04e62c8a9f7c8cb11561f9449d882d11c2201424c82a5011209cc03d8b22a7db010c85a5395821620dc9ca93e6a7d739d474084191cf14fa63e081230f8d135e3e584d711294f9e429802b0fe54e763f587f10fd204449ce467184e609f413c89a684b3096425e8670a7a3043412093d0a7cb116c9f1c56b03f14d1e08693468ce3097407486710c594f8632c81b90de54f7e25b84bd12694f762c582370ba14f6e08581f0a147106c85153d9800206141588adea7af082443853d5a77a39ba9e9c67122154f1e27e8001278d43660f090d8a7371bac086810b273606729e8c2bb043d4f3e0b79274a79b11548ee80f4a797230418588b4a79306fc0cd53c788ba115c1f453c586320c5c263838103f14f0e08593c19cde141c76453bf89fa00041f484bf07d54ef62868ea0a777002c00488970a2a20d233ec3b50942015c30b91950cf94ee61de8036a76f020403f87bca54f4a9c42853b5928e24842c588aaa69b13f4085816f04924d329c0c10b123a245c3ec88bd011a4e029d9c1c522992446488830b11e14ec61448266a75f238c2a18872a75b0b0407a539d8002042c9ce53ab8a123d4a9c3c10b270d4ea60f28f5aa73b3b7c93080c8a70f))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7a981c4bd0a864c0aa24c24d02bd154e15f855303394bfe57e82a925fd511e25782a70b56084631682110ba55116252828101a5510e15284bb01d1510626083a0828b4ff40a28db4a87f0afc3254a35963228d4569543d8a0e3c7aa1dc5071e4d3cd62838f349917141c64554398272082c86c542f88ae07e2a13c2f505e6508e2618488a33b0ee4228800b046a01ec8ce497580f62e0248fcad312ea2ba2454c8a9113e161448f48a98b1e160c45451f181fa12948f884d4a833112417c9132a82f0a5459545d58682453a11bc2370ba950362ed81f8a07f097481f540b8bbe07e29f7c29f01cd4fb62d4862ca7d316542f24b6d96da32029f3c1ad00b14f76044822f01454efe22593dca73b12ec17545a583b217341f7858b0b4a0be40408e1684771cd4386823aa2af0acc07c4b0789a203d2162c2c7058a2c1a084c3c90211454e1cf82910069450623382510bc944ae2d7862c86f312cc1bc4bef8b6e29725e1c659054214f42f584b922552ba61dd8ae8974b325c0b98cdc9647116c0fc4b13877a454a4f9c08b01451eee2bd842d07d91d6e14182b103ed1d4e87589d3169d1d0e29186cb86ce1372363c213084202522f1c3c31639085e4f991c48283093c125824504a2000427e85e10d8e05042f184e309c2130426784cd098e0fb410b87430f9a4fec28786ca8e8713f42e5874327e61efc04787da8e87042c3a1875300121f2c3f394170fb51d4e08587bb0f5e505c3d04743800e042c17093ed00e626d43a18139024639bc44885af10fd1d0e086810b27d639747388e7f03c62282365c00709fa172c08684f902160b843e688cd1182231c9f980090f464fb4039871d10e226d429f93eb027239aa10bc5e309c217841228141099a13f426385cb000213041f68251099e1b1c27c824f04961b2c0108027068a4fb428784070ab2085c3e688c5119a230443888c7117a4fcc29f83d51d79085e27e85cb0216085c0918bd310de224443f93f3282d1b2e086810b0d96159c5f7896b17891b2e08587cd11264fcc5e146c588c60efc0fc46a9a84a07e22f1c141049e178ca1381f88ad35014a058792828b08348a0414389f218fc2ab414182821784085824f0496091412885dd0286051428780270ace0cf65588892828b050c12882451626178c5d285dd02821b1c2f0824f0496051419e8567a7d2455c5ea433d85c22c4c5d28251048a092c12785e10d8e05042f185dd02860514039807503f208a416c87cd112622e4463833d007e1d0a0a2d14703f212a427e800109f2042c11482d905c20b441a281450a76156c2ab90b50992130c268863900ba0fb41ad861f04ce05ec203836d019645bc9ce8b2327de19c49f986550ad2159ca1188928ad306e40d888668acf50bc8658828828b0434085819d17a64eec19e8123110e06e41d68567028a1b143a985690c4a05f49174567824621bc085817d28010cf60858893118e21c40dc8afd0eb21d6c35486cb028a0444429817b005e4f9c45b827900f6128c06a414382821b1c2f0810d0216093c125824504a208a417082d1067a224c45c8bef004e143c46381b9075a050c36287530ace2bf429d819d10e10cf658985e303f217740a086c70bc2093c12882d905c20b44a068027068a0cf428794190872103c9df543590f2243c29f8914a83307e4a0c8001021a13e4a1a819d0aae130c31c835b04ce50de0658eeea86b07e4a0c84fd000250d42619247042d1f1600087c4842f043410b5435809e043427c835b1ab9506627e8001021a13e426584d1098a155c1f6819d042f101c8d987d9124a21ec10b8916a81b04349ff8bf6974b17740a085e1021a042c127824b048a09440108ba517ee2fbc44993ffa81a2f125d2c251049e008458985e303f217740a084f9048a2e940249433099603b4262850f06360d6c5e693e9117222d49ff88c0a7d30434a06821318292e9612286c7216a0944127802102821784085824b27d2224c5d88ba103c62e929f4c10b156250629ddc8b9024621e25e9d3e90f99050658986c7049e091412885e303f205045e987cd0fae1e4c00687d30a1e1f84a1990b527d24eeaa19c10d09f20b84168804b009206742688556a777043427c90b50ab650b49d5c5411ac52f4e58985e303f205049d586c70bc2043427c824504a20024a0287a30f56177428787b5277613242658bd30aae1eec3cb90b50a7a0224a1681231cf94eee00487a309fa0004086810b06361ebc04694150b5e1eec26184d107da01249f590b5024650b2596c431063505061708b13000e01cc9d586c70002043427c824f048a094411482d905a205042b094330f9a1f5c1d693bb009e1efc0ce80fb0a76155ca1a8639165950d60dc829b04de4412a19c2e11626001c03981410d8e01d49d5810d09f2042c3a180ed098a0d6c9caceef02723b7a3a1c56117a61b1c0dc865909521784000810d09f2093c122822905b20b84168804f033a14ec2ab86390986187c133835b01962064a1788b9118220444629395075a111c3a1542f81fe196400090cb103a204c1d6829b22092066137827b11c105a63c786b31631050625482e11626001c03993ab0d8e1784086810b049e0914128822905b20b4440c87cd0fae1f84a1787e70ca60a9c9dd804f0f7e067407d853b0c4a05f43f287c304f604440d881690de6) (q (ReplayFast.packedGroup 6 0x2044115810b15b63a0473781db0d3e06240b68137101a202c404824d134553fe411810d044620442d7810b04123d3ca24c1e1028944ae411810d044620442d780011d264fcc3df84612256403420d94ff13c6405a895cb69063607e41c39016963f208c2f3882f29de04341118811054e1a9c3c885af0142207c32984fd000213e40858603102644ac9f987bf2362203c137822b03a22c7c7dd8f610d3e069c0b681371016202496b9449003220a40dd8796a2570004409810d044620440858e9303a2203c2cd816e814320bc41194ef09fa000408683ef07d244ac050882707aa088ca7fc823021a20442d7901f1fd20824760512b905e208ca7784fd09f2180c41694ff0282537440885af225615fc2c7925b101d44ae1f784fd021644ac99785a2a9bb0434a6e54ff905a0fbc41184fd0b3a20ac2c185a9225740b40868ff104463b4c10488108143000427e83ef07d2208c220882f29de04342f385fd10260a84a7f882b0b5244ac3c591370d364efc40795030f7e088c9f98aad047a3b041fb80a0aa070fbc9a654ff905e208ca77810d29fe16bc1118810a9ff042c125880f000217f440984fd07de0fa441194ef29fe20440e88e93203e4fcc20d87bf201a54069168580a9ff53bca7ec10d044553ee086837d06fe067aa77d13f028213f42e594ef29f30b3c9cb54eb888253ac47654f1893e126c3fc54efa27e53c4a7754f7806205faa7ac1391ac553ce14a94f18bae1892a77d13f028213f42e584f90c0653b61579396a9cb02f4a7245378a6214dc4a053a9821638146f193a91f3550d61e1802493a350d44e885430a82250aa74c56b29d1496e085925aa9d711242218916a9d30434a2889d703361304a73c38503f12b5e56b80bd24c953961438264a9c712842518804a9c3196432b893e935f13e41d189af034936d615f82b10c0536ce26282b3018203da4eac2a3054e27525d9cdb5176636ca9d5c1232755537e085802f16655376157821ea9b70b0402754d981c210449f9808f0f99535e25e8714a9ab12fc0fc54d3883a084c46054d18a1a3a5274cce670a1a3a62893c4c1224d533e72d86331ca92a463a084531522028210dc21b043207daa66d0c703ca078c62c54cb8b7228b22fac5f70be953262bd83eca63b4c7473994c78e5a46441a29183133205640178029a36200a2a62c2ef29874c7473954c180ba4aa2a5fc10d05e20cec0024a0d8bae4bf45068637043952f623e8b4ea977082c094549586665252a5cd353260a49e614786229b7b14146604dbb809249e402549c9857a27226dccf9303ca3d624f7cdbb13de3712519ca331b863a7c1fa8ebe9467277c6de83f91d3128667368e5f03ca36ca4efc3f707e636e2318c5af0c6126a602080f8934f269c4d4827113bd269e13f827b04ea269a4e3c4e1138d27ee1858d928dd308d413c807b0dd127be20c8dbc931b263414d82a113f5263650c82a713dd262625a916c930f26344c3849d093e26224c3c98d130e1294519498d89361284251898c92c303ec07f8ab712c125d60058974a96f098430154b585e20bcc020839c944700fc51154b38b2a101aa3fc1e103ce3a428b6c65322d9092e147824aa83303ec38a530390de0aa49815413a29e0434085800f28fe23aaa08c07b00fa227261cc0992822504a4aad3fd1b6d253e086822311ea23ac44b88b50fa623b403f808d0b5e371238ac3b109365062193c49b08921cec38a8326801b2554007800d129d2efe60e8bbf07f230e2950ce031c120fcc6fe4de19bc238d40f18e028c630a9c31850c799424a846624597a18e33a2125c24b0b2e07caa58c2ad0c591e0e3c19444a95f0d5c23d86c49517199c25f8a8aa95b115c1e2842d03f152ae27184e9086952a61b181f8a8db1494901923b21d60efca3654a78982131402754a58bae459c28e81cd02bd528e201937a85cf0dec17354a18b8e171415a931681b706cc06d549f932a00d2a4ec4f50b410ff622683fca9370efc1e68048a933453c8b383c712ad525e1bf8356a92b0c645548316a92711e43dd5491a4ee295618e8a54a91f148c901548d82724362a45c38b0c0d490e1e19242a91310641eb54878cea1a323b0c4190ec20c44523858b13f12fc6282850918692fb65f6850317e147262be82f5239144be28490a8955f13a4897475386362abc3a95485837a05f28f0c4c523c1520e18d8b69098205e40fc548183c240741fa90008cbf09bc0e8865f0dde097aa3fd1b302724e3aa3ec1b104ee0b32a20c22f011a02824d1c2b109d91b2698b86c90746510421489a2939b0a0c4e6547b898251e61de81f8a8ef118c2f25475898e0ba2a39d22d23222b9c22a84c7242607e2a38c5d70ae64b24189930e94df117c537546f8aea149489a546d8a4a255c17f847b06b14a9695292dc85ab0d1416a9190a8d70b3c16d819aa8d3047c08d81d9026a4b7452b8016a8cf15ec1f4842703f1519606580c5050e037aa31c179229d490e0219242a8c306fc0af82d10335517e01391af229d517675f85031d75516e1a38022a8b303148ab80c8a8af0b6c17081f2a8ab29d41f5545386362da41d953ed89821222583c2c1160d44ae25a93ec8d4f12d489540db8d4e036aa28c6330a4215629f3c3b927cd513e00d80ae86f30eac1bc40b181fe127c03e80b0a89b162c11b544b8082) (ReplayFast.packedGroup 6 0x2864a3f8bb28ef70434085872b0ef64e3c8d9818d177e04e4404808b0f811dee40f808b0fb11cae406808b0f8d198605082bb272d17f628e83cb0a3109ee08685fd1aad01b6086806d0339097e41180a109fa198413d8637272e23042e3872b04bd1cc603280468bfb06346ba406d80da04340cf81bf2936009212fc661014209ec31b9397118218cc411825f11b20a7c086810b0bfa397c7388e8f031a21fc0ce924d037e07040e18863108a1ebc495817302e208b435145fd84be236408584fd04f619840508637272e171c46081d11142092c27c86090c66000408685e70bfa45ec06194cf031a4e6c43f45fd9c96121c73b427b8cc2097c46c8001021a042c11188c10bfa24bc398827b03a222843b89391018509ee12f85fd125e09ec3988e4d090e3a22398c10d04461cc2395c0890e5509ee086822311820004065827b1dee1e122fec10d04462304330825f014200043bd85fd0bf2032c77b827a8bfb173408682231182236427e8933149222842cf81d10b0a17f2524c9331046043411188c101121f6c2e684fd000246c48bd89170b3a030c2c18ef71e0d1dee330825f014200043c285f914921dec8bd80c31c991dee49985cd09fa1dec4504a49821a088c46088d900020744450917b01861dc23c2c10d0446230400080cb04f61dc6725820b1cb11986411825f11b20a7c07d80a105a20b841148141125e19843ed87851142091c4228a490ee209c413a886312663ba696b8518949304340d581b910fe5084495477188a6195c085869f0ee2435c0b747858cc21f6c0a0892f0cae0b84168882304be236414f80a1021a09bc3c282230482169c3198845033a21fc0d590f08f0b076433087db028224bc12f88d9014213f446093f30b8e074413d85f912661dee2cf8a488cc30504497825f11b2028427e810d0486092446085c71142074413d85f91266167c2c28e910bfb3ee4109902c84f7000408680cb1e1239341098ee884bf02842fd893304be09ec33093f30fb61dec0a082490bf91dee12f80a10bf624cc13d866127e61f6c2bf925b1142163c30ad1af122d09ee41180a1056a17fc49384b10bf624cc24b85e704f624bc0a0939711820a943bd828327b509ee12f8823014217fc49384b10bf624cc24b85e70f0a23049f982a50fb6439430a826d04f64f6c45050e584921dee450827b0c2b18543bd880b941e039a3c2c5fb1266195415a80fb021a088c906821d0482169c31989cd033a08a41218845114221fc3ed827b055206ac8b98aac8e634fcc395c4f30fb519860868223241a16e44e685fd925e1614450425f904602842ff89270bf624cc2fe88c1054a12c424b85e704bd17f62ff89270bf624cc24b82b501f613f408685e70446483410e85b90c6627340ce8229125e22842cf887f0b0a09ec1548e7f0caa043430a8ecd0f0a063434f887f034e067212fc0e908e61ab2050c4fd0002043427c810b29de202c12f80a1126a088c460820b041a16ac49781410bfa228412586030c02095492d846b0b320fa473c90e503a917f608682231182083408585a984165122238c5071cf5110644885a911150fee47185a911bd028612f880b01424f7ca77810d0446540ca7f95012a0a16bca8391410afe19842fe8595118a22f422083d5092611c439583fb00fe13cc3e644718bce1cc42384661821a088ca8194ff2a0a16bca8381d9228215fc0a084fd09f2179c30085a31196117c05689cf29b21f343f98b17231a1982a83c5af2a0653fc0a0810b265e224aa82c10d0446540ca7f814109fa000427c810b119a082c1069505115e496c12585990c020fa457193eaaa0b042c0869449a8923972a80c80b29de0434111950329fe097c27e84f90216180c1259501119a238c0e888aeaa03202ca77810d0446540ca7f84f909fa182c571810b0c06092c05080010b5e45042ca83e909e651de0868223117a224ca6c87cd00fe27ba8a0c141021a088c27e800122821794a3b94d908be453c1f48a3311794bae97581e103c6388a975d2eb1bb952c60858de11b72042c0f08de0944b22bc2d488a684bf53bc405825f2962106421084fd000204341118e8b2a060fa4a7f845f028217949ba8a251d0952c612f880b014253bc086822329620c6418d950329fe1b14a80838729b23a22a81c5a90b5a2332a7fc9490b5e2322a58c10d04463a1ca5894d9119a16a427988c8a963043474382131f5d2b8e18c846315c5470e742850d1cbd097e40594ef021a097c11188c1225704348e18d568ddf453c1b5425f814224d4156880b27be53bc27e810d09f2042c2f38b190d5a1ac435986ef0cda1e3c317853b2256088c46085ab125e52c40ce82b11b6a2364125825f04de2282a58c1c103861ebca20c769125544ae0508935055a4f7c2f38b190d661e3c317853b009e011c43f853f1256073c6ff5051848e496a56dc3cf0aad202e05094ef10164f7c56d480b81424f7c2f394ef2786023c40589349c7b141c71e4b1f8a1a414256dc10d0bce088c466880b82d252c209bcf4f03c237e2050d4ef021a042c2f38823105e028440f822310220a9c2d786a70f161a6c58f912b026e1efc9f98447045e51040518e811cde04e40f08809101e091c9974137a9de20bc050881f163e44ac41185e7021a088c40882a70d4e1e442d786532362203ca7f810d0446))) (q (ReplayFast.packedGroup 6 0x67c1ab83610e621e5c5e68009285a1eac2a087b48f2f04345e98d1c8e6304340858e7d1cd604e45e84361821a067c424883f10661504695432b89f20f041e383cf07960d5c19585810a220d842b48bcc86c330e43e0432b879e0d82036c0a113f616e4319863707c62da412f877b0b02001c03687310656007c00c851112b2203440b879710522bf440e85410616364257ec1ad074e000427c85e7077a069440d8b630bf217fc4168813094214b413a86170f0219b402c4959874e13e407d84b7011e21c446388b50f46196422193e70cf619b438b873b12b222e41de81a5116e2d8c25085f9119525662a0837886571cc400383a725fe349c86b808f10e2231c8dd8025116a0f0c22188b90656256457e51bb879a0efc3d188b90a82247a86bc10d09f2204440681230a360efc1e294289a4f0f3c1e5802493f70f8c05084fd21ae46ec8e8842307c62da4274825f021a088c3bd85fd049a444c003801f1a4e023c45a8517078227ec45c4d279a4e204441588170462145c1d383c1103a0c2c4b951bb87c6138c8dd80a0a5ff20dc0478808a3a30f8c27180a123a246eea4d90f9057e46ec2a68516a3a3108c69683e3014213f486bc63721ad46ee27e810d0c9e067490685c6a1f3011c1e1804ea1af171c9cb82410bf93a9e24c84950ff1349e222844311e11cbe1df85168cc31954453889d101e225c2c194188c73127425088f688470f8c5b4825f0142000431c83d3238e278c88e85ff0846108478e44238b4e04342118e7704163a22211c10d044622cc21188b913ea0f0c0238d188847204414f8d19102212dca4d80e9116a1abc221830b0e5e108a31cc5a7021a088c1f18b6904be028408589390c7a18e433084191a4e348c0248061174a05fc4294d8d8382066a693c9f50786011c6914661821a088c7538661116a0c2c45c89f50786011c6934661a936349a31cc3e316d2097c08594d308423ddc28690350c720c0ca4d8d8c8c730d8c83343e384be028427e8001021a042c33083e321ae0c6431c8467273e11842e3914f12723f444f794d308423fa67bb850d206927be27e8001273e043449c863d08c2453c233810b28363fa4733851d13de41de09a90d89fd322f427e841907aa3a5446283f30bf216747564fd189fa119c2e3810d00024e7c18c893908c2453c0858fd11d2639bc7608ea113de4d341fa81e111393f46230914f09fa00049cf8fd120ee40f480685bd20dd3f46230914f09fa00049cf810b08362c7e58f8f9497674d342d04939a7d62ecc7eb841b1fd118e686b83190002097c05084fd021a13e40fc863509860fb4513863927d624e45d9c41d08423f4249cc10d1766423231cc0a103f213e42618a27000213f41f6863521ae0c6412f86391d72423420d906e8c73000427e80a103f2130c1f683b321ae0c64330825f0c7a18e445c463d8416084ca0d463981420ecc0fc863d0c72439402784f90986289c00084fd07da435c18c866104be35bc10588b512720c2ca698d8ca1af0f8c330825f0142043427c84651492514c0fc83b30c6a130c31e8639144e439402790d71aba24e46ce94d30842363286bc10d122235bc104820d262a2ece20d8fd6922304349f5941d27850f8e05083e306320ce4a2943e3a1ae02843308bbf04be1dec1f1851d0a2e073487c8911088a2eca488d0f921ae0f8c28b80a10cc22efc12f877b000204348e891bb27d6244473a51d1a1ae0f8c28b80a10cc22efc12f877b00023a4c743941b122324444f1854b23a146ee1058eaf122227d42a5888b22e706347674bb3821a042c2d682311d263a0473785d3040e1d945078bb30f7e12dc0744bb38ba61dbc5368765021a042c54880a303c2001c5d9815f048e203a87cd0d704be19843bd8001014213f408587cd119243e488e83e90bf20b7c465840102de224c50c858528fe1cda87cc6610f9a435c464823d04be111c40884b707c622d428e8517039a02845df877b021a042c9f5893909c211a487c88b913ea152c438864f05520b448a880e9000e46ec35750f982160c2c731850b1d5a1014a68493983f20ecc8b943e3a1ae02843308bbf04be1dec2f38a49127217e42ff84c303f210fc22e85d507c61f3446488bd119622cc11e8275093a43e21f1c4fd0b3a04349f5918d270250341f183f304163a828c6ce9104163b4a49cc25f0cc21dec08680a1177e29249f590d709f2042c97f8a2708ba17548c6940d27020f5449c85ad27a94e0648e93810b5a4ef28c6c10b231a231297fc10d27d6042c9e1941b0416204446292ff076627d426691d10a960e7422e83490a32011ca3b824703964542a06cec104163a2a97fc10d27d6042c8b981f908ba17548c6c8bd07aa3a628b9c63d0c724394438804f2283063469550e5821a450286bc0a10cc22efc12f877b000213f408684f921ae514c0fc83b30952130c31e863907da289c9f58eb92836082c40888b921ca22d428788c725fe21c48a0c19d033e070402450e586163a9286bc4fd0002042c231845f0baa177c18c83e913de05bc519889d28fe28625dfc4fd0c6a50342e34bb3896e283c0744a49800244749e382de8ef753649f987be8cc3097c050810d057619841708141048208fc12182230c6a18cc0fc819d0ef61e169e3851c8ef713f4086810b09de147422e83490b421dec519889d1082) (q (ReplayFast.packedGroup 6 0x1d463a8803701b11d4608683bd0096067430bc2db22dd1356036878d084713f427c80b709a9097e309810b04be04d4211861702fe294401a46178c26097c09a8617077e146a29bc5370f711cee086810b1962327432ec1391729185e309825f084600ec27c810b06ae185c1e68a0d09f20d5c01d810b128213e41ab885b0bce197427c835710b600ec2f3873b0f35185e309936104bd108e09a827f878a146a12fc25f0bfe13f41b085c70c2618cc03682c116d2179c13f83bd078a0f243a884228acb071428d4413821605fc30b891284ff000427e83ed16d20e9c0859265007609fc47f88fb12061fe447e8b610cb214bc2558ba519de104c8f8427f828200ec3fd84f916c62da42b28ad3034a01145ba87eb100a06cc29b827f0cf92dd65ba886710d606ec29682810cf92dd608681b30a6e09f467c8cb10cfa06344464ad3828200ec3fd84f916c6042c1e885150b2e20c23fdc3cd07861fea2b2c10b0b2e1e6a12fc4fd06c2171c309863300da0b0408684f90bce182412f83cd078a52bc01a885b0e761e644ac85648e77042c0bf873b141b165c3f5473b821605fc39d89418b2e21aa42dc10b006a165c5b0473b821605fca718281141a06cc29b867c8acb042c0bf879d0f4a05843cd425f80da1cec5b483610c6613f427c860910b6011408583c3077a00d40bf85c70c26179c2b2851b04be2502506c867167e1faa4a0c5e7021600d40bf90d709fa171c0a0810d0b02057c50694570cbe4ea4558922f127f0584487c79b00161f0a42dca4f090e069239dc4fd06c2171c0a0806d0e761fee3ac8a9e8f03043408581cb0032057a3accb690216019c0328061229a05fc250473b80da2da416083610c661d4439d40cf819e5114927475582161fac3fd8ba48ea304340ce819f249a06fc88184a08e77108c0364617821624cc435925511e5184e1b0863300da0b041e083cf092e108a2b2c4fd09f2216447287f70cba23ca250c10b108a20c441f92551075125e08681c30339108e0258a9e86c301b427193450ad60d840a0842305b20b84085849702fa21a224bc3610282108c49f861300da138c9a2853b088a4d8c48044458a62481a211c61302020d840a094e100da0b0427193451a4a0b6417083a70002042c2b287590eaa241c24b835d0c2e0e14a208423088a471c88e85f902fa00dc06e94e30e75108e1b086130aca1d6448384970c2e5104271806d268a0e141ae8755028253841608d2508460b641708b6909d20e9c3a884a1006e1da40b5914089430d74080810b02f6189486a84a10e771cec2598769121d1d46222844b0816245a30bc06d0582138c9a2836102820b8408684f903361cbc2ad44978aca0d8416c82e10216125c30b817d10b5185e0a09362892f1d448ca806d0582138c9a28d2508460d840a082d90bce4d8c24b44d5816a182224bc16b11fe00dc31289030a5e09fc26a86170ff2125c5ba88fc8acb184c03684e3268a0d842b2853b15a605049b188fe8acb184c1b0806d0582138c9a28d2508460b6429d83a70bce15940d9894118721e022b2c2d905c2042c8a085650a5a05f4312886aa2830b64170810b02fa219a4a0c35d021605ac01b86250a6e159464e894102e2128430b47b990ce14b4435461386c201b416084e3268a349421182d905c2042c2f3861302fa1e6a32dc24d0bf9184e0a087b70f6a0b6429d83a70c2618943dc4613821614bc13f865b0ea24654309858502de1e82692c3cf2281108e1b082d900da2da427c842307820f1c1e58ac525aa0d5c01b804b149e471c6928863262b46146274d2589f20d5c692885927ea362a692c4f906ae042c5d291851a491eae08587af0f361eac3d3925586162e928e8c08d1221108e1b08423000213f42fc83ed028213a428c8517048e0cfc97b442386c2050427e859f048e17f21b0c4e300da0b0407a84e300da4d14160856b228213e421183bd078a4d8c2ad851b037e0d82211c4e300da4d14160856b2282042c211914703ee46ee148803502fd451e0de81c518220efca18442389c601b49a28b11058215ac8a08037084602dc18382db01bd108e271806d268a2c442bf82c10f92108a80fc56b0a32145c0df83bf18212c462b584e909f217948a3851907c60efc0df855a884700ec2b591c700da450429d8b690216179c21190d50f061fac588901ea28313e41e18d23007e156a3e4c0010f9217e406450d58216250448190d510d5435e47088d10fea197442b465f91562264428865d0fe10a6e14d865ea1ab14c480fcba51a4b33f420c8cee9a47043427c83c31b1a156a61cc66d00ad2f3610390d4962f04e448f4a6ba4be12545354afd870a13e402583cf0ab527ee1c2819300ce012a414d00d0836407a211c92b0f5e24cc56987ff0ea2465458b43e38ad6043408585190a2e0d1c0af4361821a042c28d815f04bf13cc011406d821a097c21189fb00da088c9e1832b89e61dea050c871011e2032036c3e316d2097c050810d0c6e18cc036832b06c220a44acc1bf033920a61de90f9034a29cc68c481790e61e5e086879686c3043487290f906c221e43cbd1411a390d8687290f9021a13e46918d1d1a560c2c0c68d2510ea0f141ab432b87c627ec05086330b7201b4195836124aa27ec1f180a10b7201b41958a5086c31604528810d09f2146ca4d83bf078a) (ReplayFast.packedGroup 6 0x338c07a50d789fa050412385a104be01b426881f921ab117428b49118f8220dc42293f712213fb60a085189b671f843e1852f0fc933d63da81f899c713f427c84c509a2182a593d3b727e21f6232fc03310a220d445288ab0a5e1cea1b0c36105c2050412f865f227e18cc67a465fa9fa197a3e4c5c30445197e1b0814105b20b84168825f00da13f408684f90cbe1314268860b04ca03b40cd89c519e9197e1b0814104a6042c16c82e102fa0b4412f806d03f203d432f8aa719c61f2422e802700ea00ec593836a8f930b4403680f919c600fc07a865f04be0d840a0825309fa171c17084f9021605bc2ce87c90abe33d62b8851899c701b416880f50cbe2a9c18d91c701f2097c0fc814106c2042c16c82e102fa00cc010804b06de26a422e914b09fa171c28c8ac5147231f46338cf51732335c67183f5150126a60a0851c8cbf0d84085825f03f2050412984fd02de197c2ce87b588ba147232fc10b06c20504168806d01f2010401082d905c205f4019804501ea13f42e3810d0f9228e465a8c7d18ce2e6404d8bd286c30b4403683610cbe133c4d4465f82160b64170817d00da097c12383610cbe00ec120814105a213f408684f90f6a1314268835b0c161d641b582650c4a03b42d0819b05fe271426ac57109a91ed618d810b05b20b840be806d04be091c1b0865f0076090427e81410b8e0b440fc80f5238e2a9c1b585d50682255c3da8b132752141c5284d03a8fe36da528c10d021628645288f3f29a63d62528c10b14320434a588a5129a63762589c10d1142224c56bc63d12712946086810b1b7228640f294d31e991ed60858f8b0f6a141c9d447b58636214493a817320f5197e170815d00e9135627c855b063213f42e38a3913a22b0a1b0c247048213f40a085c702160b64170817d05a2097c036803309aa133c07c865f06c228e467e85071945197e0a082d109fa2c4c1b8836f231e193c5a689570b41135608582d905c205f401982d104be01b427c84d506de0d6c553847b01e9135608582d905c205f401984fd0282171c03684f906ae0d8451c8cec86c313f408585e7160e1f2432f859f299a431c9b98c9284bf01b427e84e309d2097c1b083c707960c0c26a82d105b205043ac86250bfa091c07a91c725ed13561b083cf07961354011856f078e13e41e0835716d245343da92d7006e216c250940517211ed61b0856f079e0f2c26a8023229a0f1c27c83c104be2da403684fd0216180c30082b329ca2b5c01a885b0942501439d8507170d13561b0856f079e0f04271806d021a1ed426a8625059e15ac0ce804b01f113561b083cf0782097c26a806c8f6b0d841e083cf04be01b43da84d58e9e13523dac7b506c215bc12f806d0c360f1c1e792d5006e0f0427e81f705720af42e5804b14a2144451c8c5494a313a469391128f6b050432d475985b20b4427e84f90c06180406082648b2f042c7f644d589fa13e430182b30f690d8612f8b6909d2138c036810d02160d840a084d50b2e0f341e483c314a20c0c4e887590496146c3c081cb02be019403580f3238e2dd4a598af389f20d5c579875510b65044715485b90b61f5a56acad51f311d6612f806d06c2165c1e183cd028213f427c86030c0236cc9b0875893ab2dd456347b589fa043427c86030c0203046d991cb00961dd616d819c8b2f165c1e2825f06c205043ba87b50066200447fc51b102b13f427c84ed038a180c14981f69003042c88f47b5878a0ef412f84e300da2dd43da804b0ff7205407b47b580da097c26a89590a351dd60368b6904be13542cb83bd078a042c0bf851b12b2274466f87fb02161dd22cbc06d04be0d8426a814109d213f408585e721aa172c2f290d702fe447468185970eeb327c0b98cf88b2f042c0bf8d0309fa172c1d3859713a20efc7219195128624ac3da88ef11fe231c4ea88010ca612d408084430d4e128c3ba51958a62241429f88769c87043467e8cb11982082ca04459789f2042c39783570b2d340e27e85cb10da218c43388530b5e340c721853d0e5e21728a0c10b0f71447627e84f916ea037430d82870c05435e271810b006e00d41488b7502fa0b4c0e281bd01ee146c1df804aa1ab0d840a0806d05724e5a692d3b30a352dd627e84f9016e02d4305472f821a435226ac10d09f215642ab8385057a0efc0cd81bf0a350d8612f84f906c21cbc2ab436184be01b427e85c306c22b4c51c84d516ea1cbc69289d0a1ab01140cf4e4390da219c29f884e96eb042c7d18d2516ea0ef41df83030a1a4172692c9590a312dd60258dae95a7043415c91da947328e4a7f892e9587042c8158fa32102390c548c1e124e90d8626a836094a3043415e8ac286c3097c036851928b6138c08684f90216145c1df855712b20d8407c82d105a6057a51cd503126a16ac4604a0d85724d1a4acc10d057a2562309c23d15210d86397804a84bf0d8412f85b90c2601b4160810d12830874481c2410a31216e08587db0fa649543e148059472108a2fcc0010bf11fee9fa88588bf317e42fd80c8887b002421e47f98fd6214403d87c289ab0f3428b425f80da0b04271800104be17e42fd84d5019203d23dccc5902e6318a3c6c7a303a21e9226ac36109aa097a3a8c5950c49135627e94f30b8d097e1b0863300da0b0412f8423149e13543a8806101b1)))) (q (q (ReplayFast.packedGroup 6 0xa74255849307761bf226bc10d0fb61f34250d11d1271033e08080ce842301b45ba82c106c21354211800d04be1eac0fc810d043a084416084fd08be29bc209c64f060f152c28b421184be1eac0fc830708d1033e07f8792801b097c3d5836100da043400680eb043a128406781f70b362efc32740cf84be1eac0fc821108c6119c006836102160b6c209817f16a2453428d82db06c2003412f87ab03f2084423184670826042c553806d01d6128426a85f902fe2d448a6845f229e0dac01a803f16ca09b4086821d0636471c8d68bbf0a76476c27e85a309ae504406786a10e2e13bc4608933122e22842c78afe89df275445c83791169135e3ff89d50fe5104e036841309ab0a542114413954e097c3d581f90422118c22f914f06d60984250831b0216179c2fc803b052e104c3aa816f0afe1e0a250c25f0f5607e4108846308be453c233810d00da00340758aa70636471c27c810b16ea2d4c125830705b60a4c30d828906d600ec25085110aae06744e88af289430c6c01d885b0216009c250823928262ac426b430784be1eac0fc85df0c490846086806d001a03ac1b0821d154e471c12f87ab03f210fc10884d5060e2dd427781f722060dbc8ac892f0ffe24d44858863223e23ea277c4fd09f2186ca5b430789aa08442bf84fd021a01b400680eb06c208742e3831b04be1eac0fc843f0216179c327859b04c607dc183826d0c3602dc2ce846108ba13bc0af851716a2216c3aa8413158a1294524823d146113be12f87ab042213f4036800d01d60d84086821d0b8e193c2cd81f70c3633d42ce44d5842213f4086806d001a03ac1b0821d0b8e1eac26a864f0b3607dc149828b0b3d1356036800d01d60d8440a916d0a31084627e810d00da00340758361043a171c18d91c704be1eac0fc843f09f2179c26a8a3909de08448b68557249a274484090a31d9d45b627e84f925ae07241318602842328e410844ef821a01b400680eb06c2087426a8a3904be1eac0fc843f0bce13bc108c92f118224d44858231054e12e410844ef80da13545ba810d001a03ac1b0821d154e471c12f87ab03f245641b5836f22064a548a684eea2b30c6c08684fd0b8e24e451c843f0076442446488b9119a1fcc42988b7223f195c25c83a921bd1356085816f09a9447631e910998fa082466350d58352442262bc2091051292644588df02c221a226aca490f56097c0fc84d51523119428b44d5801a01b43d580eb021a0d8410e84d508460c6c8e3825f03f243543acc4fd0b8e1d62524c06d06c2003407587ab09fa043410e85c70c9e1354211859b04c607dc14b831b238e097c0fc810b158a05fc86693b30a3a02a422e87598eb22924548459b89f2064c8cb44d58bf20a54312400d80da2a7c12f87ab03f200342ed913e81fb2c9ca0887ca801b315c0368b75154e471c12f87ab03f20d8427e84f90216338c07c915705320b3c16982bd0c0603f400684d50b3607ca26ac25f0f5607e422e845f09f2157c26a400d83f213f408581f1001a118c561c5a11c89003627c855f063607e48a784691586253c4e892d70a22502c1b58b71004e210401d8b99031a003207ec43f08ca11847e888ed122e1ffc49a890b10fe03f424f83ab0972150c8b64ce3821a4d2a62bc06d16ea2a9c8e3825f0f560d8427e810d09f2169c67180c10c064d2c0fc90830b4e0c6c08684f9021628e407c824b08be0af4589855f164e315c4e88df51b82534c7194c5783f2117c5938463229e042c96b940b06d63784420803b29a6315a841c5a708ce2b4c51c4ce3800251623d5c36100da13f4000810d09f2042c27084cf098a1344671831b06b60fb430082b30512099405a915901da069c10e85cb210628e42f2824b0b2a2c4c2798b2721ae143c0e792d7129e00cc3aa87ab233a216a86bc10d09f2155c0cf90a593a23452841c10d09f2420c2ab819f13a2425a841c1cf25ae00cc676436184be01b427e810d09f20b44170814106c2090c2e39083214a11940fc84cf09a203b45538a390336271484b857113a142961b0824d1351420e16c82d1223a01b2814c5690f32503c3e04841821a46cc46a885f02c221ea3d6c7d9108200243d64fed8216390481481e11f41391627e85c7152239143f187cb0fb21f342c58b2715fd39167f688c9112622f42c5807f1c893fb6086810b011a3a044aa941528221fc2548c92f1182245c450858b276e2bfa524d1d11192224c45e858b00fe388c6e184211c8924461c88aa68eb313f42e3810d0fb61f8c3e587d90f9a24e42c585ad2106429420d918c8df73abca0a927486c3050416c82e105a2097c036810b0bce05f41b08fed0ae2256c3ac84d1158a152c48881f90482091c289843f01ea2a7c8e380b7016a2a9c0258abf0f8a03fc37d89d5223d1bee46488c5116e195c37d88b893ab0c6c0868939021618f40468eaf1cde3a4c54889548eb301b44ea87589223097c0a082e11fda1474524857112b60d8416c806d09fa04342f384d1158a152c0fc831b087e117427790d7016e108c553862506d6168411f8911232a476e3ed8bd31271465618d80ff232a447e49789271216447c47d519581fe043449c93bb23a2232446288b7223f195c37d50d785b245ba7f6c36105b201b47f686250eb2108c5834fed86c20b64168806d1fda435c5ba911da396) (q (ReplayFast.packedGroup 6 0x1f04288815f037e1f8416d87c70cb20a8c3ab86a301fa1d446d947378422042c37ac17f0f85084619b829b0c260034011825f04221bd45a987370bae0504011878325ae34923c1c02302162164428890f15611cde00684590282132c9f491dd086d1bd600684cb08b207e40a083370bce0b045f7896f0bf215fca1893b30fd61e0c4354613801a11640a084cb021605bc12581f10b322d4c16791dd0b6e25bc9e284328423132c22c81f9074e050401180cf0c26225c44987f10f420844117827d94c609f2309c14104ee08d4011810d02161cdc37a87b7001e002c3cc879502be01ec0d386128f6f042c5c58b8703c22e0239bc277046a043445a87f70f4e01ec0d9861394f2317462d82070ead0a6e19b802304be043452887e9269e091c14d88f10fa622d43fb8613112d0a6e12f833713de29443f48023269e091c0e682d903021cdc14d87e30f6e200c45381b323390a6e12f83370046179c4f78a510fd24d3c1148247039a0b640c087370dea033c32b844f158a2bcc3c987cb03660a6c3e780c10fbe511c3f385f90fae16143f24af3821a002c3ca87a10c2701ec62e8c5b0412082c30946f58f9a1e8c3f9889300f61bd2562caf31716113c32b80cf158a1e4c3de83b904f92bce0868b88958b082410592b08e6f008c086810b10a621a442c87f910a21f0c4878bb5176e2ee40f182090e6d1fa601180cf0216212c41b883b0f821e643f48657047a002c1dc827d02fe20c213ec10d04fa06cc02c8b89179a2e2a528c337167127be19b8516900b201406c49e387ba4512485c85d10ce14f4436433782160cdc16d82e103e20034265845703f20f1419b826b05a603e42cd80f505b613f4485896f16a618942ca91dd22964c449c140fd964e03f43f8496f8b6e193a4adc34703f1242e00684cb08ae07e419b826b05a603e42cd804b12b217f23acd1850e750cde00684cb08ae07e43ac833708751f5e3f287830f791eae00684cb09fa13e40798a9f22ae46fa3acc00d0996115c0fc826b09fa13e44738717009603cc54f91570c16121419b94aa8e2f043415e819c84bf0034265810d13960ae4906822304be09ac22b81f911ce0f340ce804a84bf003408682230572087412080db8b761472036c383062d003612f80db001a1eac03684fd09f203cc58392bb0dfa0e4495e46fd89f22c1c4b780f484bf003412f87ab03f201b427e800109f20fa420080f5160e4aec16792b481734bac80580b91ea912ae085816f0fb61f8c3e587d30fca1f5c2c2830b25d6402a108c007001e002c41a87a10396453206dc06d04be1eac0fc800d257613e427e8b070c0603d416782d30572182c10880010956278c37e937f224e036c2e5916f006a323206dcb0709fa172c08590831472118c22f824b22de527c0bd80da8dfb2c1c27e80f50572172c15e82d301e607e427c8dbb06ae505c2b889d11e76042c51c824b09fa172c37e810d210628e4589846308be453c5938e331bea38542de8dc08dfb04348158e8f2036534c7db44ab80da003458384fd0f5603d427c92bb0c160b3c301825f03f213fc000848b22ca100431244139ec214348014361917221c42a188cc842313e427e806d001a2c1c3d592bb0c1603cc12f81f909fe00040bc92fb22c90036036800d16ea0b041b08211052207dc0e2842325ae097c3d581f90826118c28d441380da00345ba82c106c2084414881f7038a3ba4211400d8422097c3d581f906c201b427e810b082612ac231845d16ca168437e800d12b6338c7228a9f1471003637e825f0f5607e4255800d06720e8a37ec25f0f5607e4255845d09fa118c1b082110216104c5b285a100da0434075821d0dfa1c5c72283a50c9e28e226bd3b30a3912ae1b0825f063201b427e810d13de03ac10e84d704220d84209800d00da0c644f7804100464ecc07587ab0a3645b42a5864e8827097c3d581f908ca0c6423391c70955084612f87ab03f248fc108825f0f5607e41b084fd0216104c232846308ba1c5c0b781f10c36167238bc10d06c201b44f780eb043a471c27e85a10eb1104e086836100da08444f780eb043a097c27e841309af2efc2e544138e2e0844006806d13de01048e3825f0f5607e41b080010216338c209845f14a2032413081f101b7008c019810d09ae242c06d8b13164e051462e4a5184be1eac0fc800d00da08444f780410826117c1b08ce30e2e008c0198373238e043423584d7121629448ad80db8fe6214c45a88bd0f460ee403e849f0016036a528cc7521da31c24f7c00d0f56097c000839d090e5162209c06d08260d846718a390e2e08448e380330046242e26b8c7d1732026c63344138f5601b400682c108251c5e10891c704be1eac0fc8467095712ac37ec36109fa043489f8637043a171a255c25f0f5607e423084fd08ce4d342d0914f06c201b40868ce30dfa24e47e884ab13de420a37ec4fd0b4224bc46087ff122e228404084d58b162bfa108c25f0f5607e41b0806d09fa108c26a821108ce11849ed84ef8b421892255c10b1626294410994d31bc2079ca4088bc842301b45ba8a9f04be1eac0fc821108ba118c0368b7505820d8426a81f7034e02d405b800d238e13f40868041008a08742e3864f074a152c52494e10f8a12ac8e8886311b2058443f44ab9182214c4598871118e23143d188bd04e2) (ReplayFast.packedGroup 6 0x1694333806b005e00ac00684fd09f2071c28b84590cc307e425f84c924ca182a0e3cb5b0b4a199c03581c70ae22d6c2d28667001a01ac96b869903f2116428e815d08b600ac22a840701fa13f42d0802f130e10fc003805710024b54932881504da152c350889b101e226445584bb0cc11a86181810b0f7a1a846ed8dfd03c6385a3dec7d30fee44e447546a196f6035435086a5141e44dc3de881f1212235425d93ee8f7b0be440246678cce4ecc3de88028ccf2d6c2d2866724861fac030800d0a36147496b84590d3207e23f5c10d0fd6067a333c5a50cce015c00690f9009e131c0fc84590fe12016a2689008ccf1a0433348038c264eca3fdc317021a1fe43fd87fd064206346ac47fd821a06346ad47fb91de150447447f9821a06345d145a5801a169422b845908b6008c3f8c7e90a391fae27e810d09f247dc6da863b25ae155a3f4c45708b24ecc28b87bd85b24b522d2c10b0b4a4b5c14987bd290a13e4085855b0ab20ecc8a3817c8fc306346a247d7831a359211dc44904751ef600685a525ae1ef4135810b0526146c0e2817c8f7b169414992d700ae04340858049033e1ef44e88d531ac635d4400817d12f60b840e29155043e36bc10587a3118e2c5c41b47bd8b4a4b5c00684c90f7a1f5c28b47bd801a169426481f905264b5c1a387bd001a13249d985190faf20044b747bd82160b840be47b780920e64a7345a596b6042c34c81f90b4a0f1c934915e8b4b1a640fc8057001a043427c88010f6e16941de804923ee156c9b1814112de23fa3dbcb5b0d322004006810b006a0a440be81c50f6e1ee44b785188f7313f427c860129ca180a3dbc10b16b61a6401a829102fa451c0fc45a5801a115c2d247ab877a0e8c3b7c42903f11d5e174836c8d33003427e84f9097e500a333c7b70a2d169600684fd09f20f14333940303f109f6023810d0216017c6a9425f9b5a142c6a940f79b0614346a9405fa9ea2eba02bc05700be00342d2827d01ee2694265806f09d20f3418b869881ef017c2d28057001a132c12f81f9079203dc01d80b70ff503de00684cb00be1d5c40080f68eaf015c13e800d0996097c0fc83cd062e169434cc4850869097e13e85a500be097c00684fd08b21d5c24287aa81a31a6453691070ede03443f88803289a1ff23d5c4cb27062a7c2e24757801a115c22c84e904fa017c02b84cb09f2288c07b8a4f0abe0b4c4d0427d80be00344d2800d0996015c02f83c300de09aca3a85a509f2121c05b83a1289609f44e4855925ae4942037c1f908b601ba3a8c53711ed19a684f90008b4b169402f8a9e8c27050428b406f80e201bc0e586728bf304346c645a580be003427c84fd0c16132c8ab429785b21892033c209146622740e888d480bf0034033845708b20a5c28b805700be132c30982c1279a13a402093830c6615c2211c2d926b50a5e085817f001a019c22a84fd08b217e42ce84cb0c26115c27482e908b6015c02084f90216108c0b7880501fa0a5c2ff835b26fa1ee45b0885910be21a43f585a510a1108e006806708aa13f422c85f90b3a132c30982c1279a115c27482e908b610fc12f810d0bce108c20387570ea21f0c429886b10be21a43f58851045e16148d9820b0cd11d46006806708aa11642fc845b0846101c3a8478382ba19ca211c42301b91d5e20380fd18b917e630988050bf22c1a309c057008213e401f855f001a019c22b84e908b2276428b406780ae003426581f9079a0f3c03380650ead0cde64e8cc103c633ea02bc613001a132c02b845b03f20cdc28b85fd078215ac18b8959086a012c3d5461389e6015a2b2c7a1143e229213ecb5304f913be2db843a84fb003426584fd09f22c1c95d860280af0cdc00684cb09fa13e4085805704fa0a34277814108b2184c12581f9161a180c160896f149e27ec0fb44ef866e008c13e84d7a5a24d6a207c10d188a311c1058c5484fb015c19b800d09fa09f414a840f16ea135c8ee84ef0582132c22c896f0b6e4f149fc44d780ae09f414a8625001a015c265827d14560a5419b859501be135c9b1803689af4b5c28b440f80ae2b1c13ec057066e008c00684cb09fa043427c810b084609f422a81f9081e167c0a089930c060b04527896f13f6057ca18440f8846103a171c45505c5103e006845509fa13e406c8993081e1824545830284fb008c00684fd021a13e408585a322de264c16d82d90c06057c13e4057866e008c00684cb0216015c01a80330aca07241e3817d03f20b6422c84d68acb15943c147b782823492203c4fd021616740b742e387ba2bb417184068f2b0f041e383568343043408581a08f07008c3abc10d0216145c0d0c14103411d4607e91408e6f47046ec46f587821a8e0fc821188b2147202bc21100ae042c5b6429b80464d6a02bcb5b00ae0cdc01188590fd6243c37a829b021605bc351807d265a217a351c10b0d451bd608587f90d472ef42838bb484fb2fbc28e405784220cdc12f810b0f9a1bd43e9879307721ef401180cf00ae0a6c3e08569045a09f214dc10d0216091c375815e80af1e4c0d9816b0fa60ee401180cf0f961edc2b487c10536453416c814123961f8c3e7865700ae19b48f9429b85b606fc8e587c484230cdc011825f021a042c14d81410c2608443e687930f7a1f2c11582790e6e05ac0d987b70ad2))) (q (ReplayFast.packedGroup 6 0x13a42d2c10d09f2114c9e2843a8343042c0b781a088e7195432b894688a709ac22b87eb03f201241e5819b0ab50ea61648169903624140b490e0834316940d042c987520b2407386b10d661c6c3c7862f24be24521d4c81d104e125492f84730e310b2607d82c9055a0a9448a8949127a23341d48a6b0486114c3f343378a6e4ea212fc10b066d068600681a108ae07e427c826b079606c447380572936156c85a8b108423163c9da41a183420b6c12f86250d3208440fc490f898e13242ab4211842200323dcd1dd22dd097ea1881b0834300340d0845b04be1c543dc490190a6044444948ff804a349c47bc0651a45097e00681a108b606c427c89a903ee18ec47b81f9098e097a47bc1b10c7613e421182b111d31564452c3c10abd205627e92348bc7015c0068001097e178a12fc6a104a70ac42af41a18342097c12981f7001a1c5410887b9836250c40fc47158d320a243504297852a1ee2129c14104a5068614b80270342146214bc1b10c760b3c12f800d09fa0a5c2e284590ad607e42e0c6250d310a5e168800d14ba147212fc00d0d3a14720d8c00d03621a7412f82410b820a5c34c81f90d93115c28e4297852e097a2a1c89b0a8621ba2f1c9630d41170612f81b10482003434e85fc84bf00340d885c1021a483412f442389fa13e495a425f84be13e427e81b103ee0abc95a42e393c60b8c4e943a1897a03a212fd4f90363071c00684f90362131c12f85e3006e00ec1e18423074229cc1ac800d098e45bc56382cf0d921ee2211c00d0362131c0e3825f0bc600dc1e181f908b611641358b510846178c00681b104d6131c0e3825f006e0f0c0fc845b16a2116440a84d70362071c12f85e3006e1fc402b800d098e0f0c0fc845b08b2115401d826b06061044085916f14e647741b689610c9e21a455888a504aa09dc9c784d503ce520226ac10d060646cc085938f2542378426a93fd03c6204445a90e7158212c438a427790be21ec40f88bd0fb22474492827703520a9447448a5914a217c43d88bd0fb22474492898d04ee06a4474c5ab0cae43c2452c10b14664e3c3e2809b2542078c9514869901e224c44e87cb011228ca40ac5e3001a06c413584c7038e097c01b83c303f2116c5a8845905a24d6a3f8c10d0086067a2f1c00d038e06c412f85e30fe209ac18184c7021605bc40a925d01fa116c0fc886929f622749b89185254d21a608594cd218e079c6494815821620523f8c5e3001a06c412f84c7038e015c08587f103f2115422d816f01fa205226ac10b02de226445b84d512012056632850b18b11fc608583c121f231443eb884f110e21dc29893a90fe11f5e086818d18891bd637a826b0a35178e12f800d036209ac02b87d7102a178c42c804710d24d3c8a68bef05a60b6c435c6250f7121a600684c704d60b640a080dd0a2e29cc1e083a090b3043408581bf02be0b440ce4815801a1f5c0d8826b102a0f0c9d38022902b131c13581f908b2116c01181cb1341202e012867307862c8a3ebc00d0362131c13587d71003116435447d7801a06c4135851c86db131c0fc84290735097e00681b104d6015c00083bd28ea097c3eb80d906da0d34a3247d784be00340d884c7077a07e422d845904d600b4011935b00ae043416882e1150e1f5a3fbc34d06d5097e00681b104d6131c1de81f9042251d41b8800d098e0ef40fc845904d6071c12f80328faf003426384fd14121eac1a6864f1699097e0e590ba8363015c27e84f90362439416786251b6906c60e380570362097c427880d10f221c43ce82a509760ebc0d9858981ce30e4358425f80ae013c3eb41b184be2a9c02b804f001a00040d880c30d4235bc2c487d78fae1f822c4c7eb021621c443981d110de0a3496881f284c306346c141b180ae013c12f82610fee08a40a085891002165c40581b10faf142c3eb41b180ae013c40581c7109e203443c88710362222c3e384bb0cae05c4865480b821a042c6a28d470fc24f5c68d45898fee050402b804f0216202c6aa87e10b12222a405c7f70282097c02b804f038e2014427880d10f221c40d8888b280209dc25d8657049a432c3e3480584f6078c3eb480180ae013c0e3886f1136203c4498851114e1f8407d82a5097606a432b938b141e05c437947f784be015c02781c7021a496c13181cb039e1fdc40087d70fc2078c452889b11264eac41a47e1821a042c3f08d528faf04343eb8dac9003213c406887910e221bc419888701f60a9425d822b04ee202c9f047f78216351c13d940110dd169634c91870d4106c60e3884f034e06c40da82631066221c0ae868084bf015c02781c702161fdc2d28057009e071c12f8801100a213c406887910e212ec15280fb04e204340858d311a5e2a7407381ff02da29ea402c10d031a34c2400c873031a0434085942a8fef351c13d884f02e635ca3f8c16f10dd1fae22b83cd03f11a8600684fd09f212fc99045a580ae071c2d286a08f7b00ec0278c408d43013c08589930076314c2858c428b4b16948c386988b4b1694350800d0f7a07e422a84570ddd1ef61e389d1056a25bc9b146a1801a13f400084f9131e0d5c1ad847b0bfe19844e883c729a9198622c85c52705169602b804f04bf042c12f41c7801a13f427c8b5b0b4a00bc01581c708ae0f3433046678416083473e41c796b6) (q (ReplayFast.packedGroup 6 0x7e42b0829710f209ac1bd81b4852f15840fc84f906e60d5c132c3c5062e06d68b384328353015c036880d038e213c0b4800d0bce06a427184a9098e132443c8891055a4d7444389d1036a0eb438841a9838e01b402b81a903f106c643b88870a62042c0d08d50835343e4427810b1a9a06860b98d9680db05a409a809f038e015c006841109fa043427c810b033e06fc42c819d059e0b4415f82b11b6a1a8430581f9293601b4032804906e637fca7d930f28f6145c01b81a882d304d402b800d09fa13e40d0816906e6131c41381f90c0620741e183c1077a0df42ac8187216a09ac0e38037013e186c0068411021a042c9e2851722ce06a69f4824b01be06a453e8cac8353042c5d292a718bd05a60d0853b00ae003427c85e70abe155c0df85110e9e07e425484bf0d421c541298655056207dc3db815d05922c7401681688343015c006810d099218ec31981f9034206fc0cd949b00da10ea0d0c00d099207e4608800d099207e43198381087502ee62181e1188d027e00681b1013e02ec264863303520b8426a40bb8176027c0d081b100ae003427c84230abe131c41340bb813e06840d88057037e02ec0d4842304a6209a0d4c09f0362015c00684c90c7618cc2d240bb834206fc04f81b100ae003405d916f03520994264863b0b4909960d080bb013e06c402b84528353027c0d081b10c66108c13181410482205205dc09f03620b6438a82970c66135204fc10b013e05bc0d081b1001a0434270845508b6115c07e829b0c7618cc1328023039602ec4fa819b270601748ee80d88177071c04f810b02de003422a845b090a015c1718265000e06c414d8633034218ec9a380fd08ae453c05d81a910d209b43dc448590a21f0c03f885e85c703ec07f87be84cb003422d81b1053618cc0d0810b013e05bc22a80fd08ae1164270934f05b209920d4c1b1053618cc0d0863b268e003422d8459021605bc02b80bb101e224c45387cb10de0a94044865703521bda05dc00100ae003422d81b1053618cc0d0863b268e042c04f816f08aa03f422b8459087e138455880231036263c21291dd01b22b1ca60802d08e62abc17187cd0fca1f643ea80bb0f8d0b8e03f881f117a23ac4848921054a02241d5863927390a6e085809f02de003422a845b01fa0a5c14d82d110d50a6e27e800d00ae1154085809f02de116c07e829722de4774270829b0cc2037c22b8459034206c49a7802300d2145c0fb82630a9e0b0a14dc29b034213f427c824129ba239c301429b8216027c0b7800d08aa116c07e829708b206840d884fd021a13e440a920d0482089495a409f85c6027c14b829a88a7108c2e08826852f0b3c14b429b8c4a027c17184fd09f218044e78602813f0b8c0d88057001a043427c84c90c7618cc245809f05c20b6431781f908a61154132d16f23ba206a04fc00d036218cc245826503424f4431d84c905c6071c02b84fd09f2042c26a845508b6115c9a7816f0536001c0fb851704da0a542a5854d0c1211cc9c18485013e3754108c211276a160c453409f90be207c45e87d910f60a940d4809e89ab2c440fc448b82822972132c1b10c760b8c14382650bf6068482894e504aa18cc9e8800d0992071c02b841109fa000408684f909160b84126862f03f2114c22a82e907d6258443493830872152c96c836b275213543a8448b836218cc00684c9034213f400084f904c606fc0e581cd0ab609ac9a7802308b607e49e283bd0d560c0c92e83ea85c706c400684fd00020b8c3de84c90c6617fc245845508b2115c1f5881b860e4e0a3dec2e30342252415887bd04824e5a3dec949001a015c0e381b103420b8c3de8253104e115c27482e911d20ac42fc804308b20a6c27e80010cc2263c904826505b245345a8937d103525260068057036206841718253104e116427e84f90abe25241cb896305a20b6412082650b8a482421c4963836213e42af89490722003402b81c703420b8c3de8253104e115c27482e911d2116414d914d16a24df4a76881b89fa171440d494989f206c42af800d00ae071c0d082e30f7a094c413845709d20ba44748459053613f4038803b12c60b3c312894892c7071c0d0800d00ae06c41718253104e115c3de8459053613a417488e900e200ec27c85590d02157c27e815d03ee0a244a4c7f70c0123a622b845909d213f40198023269e09042e283711035209e27c81f9103a23a432ac10d0ca920761c28adb0f6d1ef617181a10362015c006810d09f2116c126848b14061edc12993e50ab2195615893c884a7003427c84c70e2a094c2f1448b8362015c00684c90c7618cc32a81f885c700343de842308ae116c22c84f909fa182c301800100ae030c35081a1038e0b8c14d882711ce206c4a4881d0915252600684fd0002263c1a6866091cf4d1c1678624904f003422b845b08b213a40d081b1038e13e421388150de2122c120855f07220d348a6803b00de008a211c4f909fa182c35081b100ae00340fc8423059e0b6ca74862e903b000427e803909d2109c1b5881b80760434111810b02de31740a294cd11251ef602b86a10362003431d86330caa07e422c84570a2e00343508057038e06c431d86330caa07e400080c30a9615349c1898f08ae11548a7836b0f791c661f5938285370b840e5829a8cab18bc1708b108c5f) (ReplayFast.packedGroup 6 0x25c04982150136004c1048e008457026c85c90c124ee0c74007923b267637ba10ac09b064a37aa09dc721224a106c00880e10126026c04282150e42449420d801101c2024c04d90c102760c3a101ce2b1ba604fe05f8b4e82770c7491d8e29007a141c6ef401188361c8486089ab002104c6a4d91d8802309fc09d8105002204c41d4827f247604ec08280110242001c04282031c52141c16441318606001c1d4804f009202ee1e491d680231c8420d871f0d0e449433b809b012a07f44ce831d229e04fc1f792dd026204d40088051009200f405d413f8e42449420d809b012a07f438f8687229e0c0c91d83ef06ba4b7409f820307be07846b7413f81361c7c343808325ba09e43909125083602541158093054a03ec0fe87230e7a19dc860837706220dd407382370d62283c35984d9094a19b4379813f002201443b481b3009214e46cb413f8de6076409a93e128fa04fc08e85391f090dde33b837700a2012401e8d75081f07846a941058e42430408243df82422854207427f8e424304082813b0e42106c892867704fe026c04a83df010a00f46a484238a0e36021efc1fd009201441bbcaf7002109fe042821584fe141c7094203832e013a09dc41b0e4243044d582150e42430420d90b9224a001c0428377061e05d410482030426083c18883731bfa469c58790031616026c02780490126061c0e084bb024e039c09a813b141e147428d86f30bba0f3c13683df23c50dde390841b0e3e1a1c89280851bd6026c04a8fc11f5a07f4184808507a6000c000820d1f960ddc8b385d726b215cc2e3851d29564d721bbcdeb23664a2c7e44325841237f210ac7212182085493e42378e3e1a1c39091250136020c96e8095012609e415280e71642034a10ac21506e6106c39091252182004c187832302ea083c11b809b012612ec29542378e42106c860830f02ea082418e80070a6105d685c9125012a003c094401386e6106c0098def1bea148c9018c5a80271c8489286770136025404984bb02ea0ddc19183af002505d61528174842b0dcc39090c108361c7c343875d224a001c1ba9277063a0c948a783ef0846122c26a809b25ba0254049822b03c2079c1528fb101ce1abc89b86ed046e08542d88fbd0a0e2a9c77844d5860637bc26a8d0c89171c8485c81392675108e39090c124ee0c748a783ef08361c7c34390b9224a108c245809b01064b742a28095012608ac13c820f01ce1ab4507910701a64cec26c92888917122c6ef923b18b1122e003848b0a630c0c6878e0109ab013c024923b06c6475a245c7290dca1c8485c89c08847108c181871f0d0e1c8433b8007009e01240e083c9021201d491d8def28d23d12164c27f0606108c027804903220f2403a923b0591114e7e0803d1ecd10ce2818f888847103c91d8c45007a310a207cd4d007a35721d4cd11247630fa164d2f11bbd09fe01e8dda84a7021470a421f87921bba0e3c0230fe2153c28b41b1800e002c0079243269e1e620d4c24703e1068617187bf0fa61f644be87e729ae1f520b8c22f047a232207bc1710d3d027e85a81f080af3bec2868ed8801b003402b809f08b213f422a85a10b3a186c22b810b25a207c2036c10d0591015e036800d034203dc0e38057001a087c0d481b109921a84129804f05624392129c10d0216067c42789d11aa605cc6d241b181ee01b40e3805703f209fc0d8949b0a3506c627c8357021a067c0d8884e8353087c07b806d038e015c08684f904a607e41e78d27078e01241ab819f0351094e10f80f700ae003427184a90992478c2b8880d10f222440d381cf055a1e741d78588843f015c006810d09f2087c1d483c703f2535426486a104a605a44ae82b1157e070c3db819a8753087c036800d09f2243c13f81f8843f01b402b800d09f2087c3db83a9121e1fac28d43a980ae087c02781990f6e166c29d800d0bce0f3c2a681f9095212fc38a81f702820ea210fc00d021a13e410f81f90d42243c0b482c98562488a10fc1c709f20434085856b13ae155c2ad863b216a17e410f8037036a103c42941b5988605cc62741a9806e20cc3ac884e81ef003427c8187059203dc0b493e30ab503de02b81870592013c036800d09f203dc0fc84bf09921a6438a895d035206d44e88d98836b1c542b882d324d2037c2f141a9813e015c0c3804f09fa042c1b581a905fe06d44e890e305c2143c1c0c1f10b4106a68a785950a3903de02b81870592013c03681c701ee0f1c13f40f789f2042c1ab81a9006e01ac1e683cf06061fec07b42c980da00340d0c26b098e1aa20b4c4c70992157a036c057001a05a403681870342138c26384c9009e4d744e881b4834301b40c3816900ae003408684f903f243e40d0895d090e1f8469e818d0537141c6b041a180ae01b40c381f921f2071c0b481a107860ef4132c03703531f5c6cc41a18352015c036818703f243e40e381690342099214bc18d1b4909960c390f910ba15040dac7e10a0e36920d4c05700da061c0fc90f9038e05a40da829704ca0f3c0d44265830e43e41324297830e43e41e3826590ce06860d087e0836b027c0e381f900da05a402b800d000213e44c7895d036a0f1ca3d8264836b061c87c84f906ae0f0c0d4c0370fae3142036c09f001a000427c806d0352263c4ae847b03f206d43ca8886836b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d418588f48497015c77f84f906ae21942628475063629ec00684fd021a042c2ab819f21ca012416782b7165652142e581a314da092c2f589430a5e21b2125c10d1266232c49c863d1e11068e0a08a7b0216092c24584f301fa068a220c00d10ba2b0453d810b112211042f5888d0c0a092c427811510dd2a4649d885d00ae29ec00684fd0002130424683e9152222442f5888d0882165430e4441927621fc42e84fd0b8611047844a91801a015c77f84c1000213f424683e90faa53ec0fc939f08be1fc24a5c5ab1f751fc628b851d0a9e21643f880229277015c25f8ac114f613f4006848d00020f7401c8aec90bb015c77f8a7b001a13f400084f90986123449d83dd007221744a58357152250fc52e85b726c52a4653d84fd00ae0034261848d000224ec1ee803910ba252c583804f1a65252e00684c3091a0f741bb92e904d624f643b887b05f221d249dc057001a130c2468ac11dfe29ec27e800109f20fa443283570faa0c0c57647d5877e1f52432c00d00ae123400084fd07d23bfc1a682cb10ca003402b800109fa0fa4a4189c9021610040b78a9d24e92196006898b191d17b62338a9080af00340c2805711b62b0477f84f906b629ec58588650c0a24ec2f58af71279015e2f6800d030a015c46c8eff15e629ec57a8efd1e02106c72645ed9dfe13e41ad8a7b158217bc2f68b0b12962bde51384cd15ee0e44699494b801a252c302886c961700340b98a6c95ef015c77f8af309f20d6c00684fd0216191c4fb92c9059e0b4415d82c108c6117c2ec846703e6453c54e886895eb13e41ad800d09fa043495f8389070e0c6413d819f0d8a220c43992c90bde191c448405789f23bfc1ad826b098e2d8c174810b00ad2bce27e800109f251541f64aed8a1a2172572c00d24dd2b6e2868ff891c300340c288e111e60c2c4e4491591a624542f58912958b453c8a5845705ad2a765608a7b153a068a560c00d270d2afe085816f0002225440988d90fa2022c6db947f1cbd2a760f38f069537042c0b7800d030a2724545c0b911292a1e27c923b06ce480c1ac826906861c4253dc00d204e003408585071ec529e62bd83eb14ea5322536cf0304ba3ce2535c0850a0a0cec80c4a63880a43aa197c32f06f60c5a52ec57b28ce11d41f54a51856a1932511c07716ae4812180c33f0601287e1df83b28e230dfc3884a09831a3572501c18d1abd27fe1e7804a93eb148c1ab835906fa219a4f9c00d239127be8dd817c85bf0b7c2a343e783f2116422f83e693c70ffc43349d78c0a188c147811e93933bf412e8f2285172b940c0c28b0301271e201857707c926c60208022933b309404d8e249327082499e498d84d648ea4bec2d102bd25ee12e82168ec730cca438016866b1d8c173c69318650b7629282e7242a0e2c54d82dd097e121c901833512ed1dbe218876e8b6b06342da49779b7601d48eb82d3237925be006916292c72a7c082481b96d2206c18c49618a0a3b8a4a4ce9b0a0e3982484cf170a063c4a475c505215d205608d8a11102923a6282932a91cf14147f148798a0a3aea435c64b0336157a433c47503f1217e78d885d84ba3bea2dac213152e46a42da48278a0a140c2838f6e903f079c6dc481b867207e240ad161030207242ad480583de07da3fdc33306e91f9602e91528faf143470b46a58816453a06ac0d525561a923eac45d03f11f4e03b898e8f7f106494947bd8836025a3dcc00d243d1e5624380ca8f0f116ca6a477188b20f24a6a4769849a280a3acc2f122d1006600c87cb000900be01791928ea709746b9412d848204b20a6c4f5029a17742e383250a3a1d4622b84348dc32d74a1180ca86a70d9c875923b06a60d540bc832f070e07e21a9c6e106a61d4a3a5c21318651cf620c8a4a8e2b43ac91d920308ba1c461c781f88def021454246ef8802109c1f246ed80ee3b6a355ca851ed11aa698c8f7086630cc459681f88d4f1a4c350ca3d01291a7e001946e8d331494509467d86ce2a32198c331258119de22d8b508cdb093457a46619cae01dc75f42158412085231cc51d26de145a317c0851ca518969af851684c309846ac46098bae13642e382bb23cd180e22e89fe8bff0ae407a45f9836619f2096c1bf025a057a0dec1bd038249c2226c09521fe04aa1e5c5d722aa14741e5834a81631134058427584ea2f0a2f1c2750f0d170640287e08b633bdc3b845a58662518a16ec38b05b9041e271810684230fbc10843e3a03e0f8a2c4c44713e51516179935887430ab41d0454187de53aa29cc9c728f514c626794b48a570f1c1b544d98ae64bf226ac1c31361122e22f93e887bf0a9c35343a9800644d21bbc4c10e950dd61cb83168597117416b413d827204f2162c2c505950d762eb85730b3a0a3c98243258b8e13242e242c9829a178428c427f82fe07148af401d879a00744bb427983ee05dc0a9811a846f0c0ca4c91670bae138c9af422b9f8a141c7a04215841a3f2a101d4ab13a505d68608175061d04162e585c52956132c009c45903f10046390841b224a004407080970126026c08280130406316c1048c5c840704140098721224a106c00880e10126026c01e8c590a0e318a09dc5071c51004e04287210836449400880e1012e024c09d8215013608ac101948f0e42430493e80850e42106c892801101c2) (ReplayFast.packedGroup 6 0x236400084f91a6e0d6c8f0881301f6042c086946b290a215c0cf853b00ae13f4471896b0ca60ab445985cb011e16bc3188e811cde1e440b681ff01ed27d62d78eb8934304345048d9892fb015c086910b04163bba4bac057001a097479e496b821a13e40cf946b216a29dc2ab488d821a223249dc057001a097472d48e1801a0974768472b8e5621fa446d20d2599036606c8d3690d7015c006875584ba350a125c10d1ddd036602b800d09fa043427c835b01b2123493384c30636092c2e58755127221962d888c08eab092c00684f901b2499c1ad848d098a015c42d8d188497092c00684f901b2499c1ad848d0636130c235805709fa0434111920d0b864b34287855f0ea9092e00684f901b2499c1ad848d0636130c2358057021a092c2ab819f0eab27441a6424b89f20d5c3aa802306b6003406c848d09c6092c0e5807106ce499c26184fd021a14442e18771844628e43b8485ba7e608243bd89708ee3015c0868d311b46361c2de8d2c8eab092c00684f901b2499c1ad848d0636130c271846b00ae043408594610abe0d349ae89d0869b00340868d911b6236846958d6304ba2d0a125c02704961a0428d424b804e40a45cf40d989f20d6c1ab8475049607e4a5482d713160f1c1e480d9069a0f7428d8023001a043408594610a2e30440a0914d05a61bac32680fd21490d3606c81f90792008c085817f062e0f1c00684fd000204341f480f310b6491c3aa9363028216542cc834d229a518460885d7241a191c9f9856d93a234aa1a6c02301b2042c0bf90290cbe01ec5de850517750bf68148b9c8497003427e8001049610041f484590b4249e42ce424ba78e0c5c00681a3139213a402b84fd00020434085816f04960fa493a845f03a20b2c111920d0b860aec10e8241004e2dc48148ab085974f2c45c424b821605bc27c835b08ea068c9e384e9001a04341ee842708b20ba442f824b01fa45bc16782db10d62682125c10d0446015c0a288b505fa22f20d1d3c7062e13e41ad8057001a0614000810d0216233c3e888d3034605bc54d8895061623641ee842711aa088c03f81451165068e2748057001a061427e8001021a10041f48a5d11aa1164111859d11662b1c0a2807d0fe9015e006818509fa000427c8eff00ae068c0c3824b059609ec1a683570ab6157c1e384c3149e07e42468865273e0fa42008abe869b068c165827b0496015c77f800d030a13f4000810b09820ddc24689f507d24e7c20080f302de2afc54e88a10f96203c0458d1e8597068c0c380571dfe003427e8001294e12341658711273e042c1258057001a068c0c394a7091a3bfc1658711000213f41f4840102de1f541bb8185069a26c4020949f01b215b446787d10f4a22544ba87f48adb015c00682cb06ee527c647434d8216092c02b800d0346061ca53848d1dfe0b2c388800109fa0fa4200816f08be0e449648647030a04341118abf14722a744b58e928597092c00084fd00ae00340d18187294e12341f48eff09f24afc0c283570096219416583c9119e234c46c81f90616100454d424b8346061c02b8eff001a043427c810b097e12341ee824b069a15b4027804b160e0f242af878701ea0b3c1688b2b03e222322b6ceff00ae092c1a681a3001a12fc24683dd030e000427c810b04f6156c2af83c70f0e297432582cf05a207c48b788e084973bfc3b88a8d00ae003425f848d09fa00040d1848b03f24e7c27c835704d6092c1ee85170a3a15b449d84d70fd201cc01b80d911c124ee00681851dfe015c25f848d07ba00040d1848b14ba04340fc8223030e1dc454680f309f20d5c135824b0a2e152c161856d0a3a13f49cf815d004607dc037893b0dce0a346878485890a061c0b087c51287235403f889492772ca4470c0fd1a1d1dc677f8057001a12fc24681a3091607e421284f906ae061c4d78771039e15c2446c0fd1bd20634703485d821a042c954802312f9073e16981cf25511dc677f8057001a12fc24681a309f20d5c135824b0a2d122e27c8357292e0df413d424b897e13e422c81f9049627d4a4b827a849712fc22c81f9030e13e41a68771078e012c2ad827a8347015c77f800d030a13e408581a3049612fc2458357111a11644c5885c911b068c006818500ae092c77f84f909160d5c46f888d26c65352446c0570496003425f848d030a068c439810d084e50fc11188e3116616ac784448b801a06140d18057049612fc24683dd11aa13f40008039082221cc77f810d06e60ddc974826b29f6234447188cf03f2297417c842508b23eb47fb90032316237a125c00d030a068c43980571dfe13f4000824b09161304a7d848d0a5f4e840fc448b801a06140d1848b11c6092c27c88d30a5e143c46e85570a7a3c1242ec17f10ae324c302c173198114be0d1800d030a234c46c805704962b8c467830b1df9122e02b824b15c600340c281a311b221cc77f84fd000213e408584c325d212341ab88d307d20b2c22f88cf13160c2c5d2844182fe215a125c00d030a068c43980571dfe13f400084f90496130c974923d0a9a12341ab83e90596145a125c00d030a068c46c84fd0b860fec78441a389fa043442e893b152211040d185c3044628e478441a394f60034125850f0916187432885d70345122e18d800d030a245400689c9091617ac47089328917)) (q (ReplayFast.packedGroup 6 0xa6416782d105760adc0748873141e1acc3c781ab044506ee233851c8357238c32988d9096e03ec00684fd0216169c964910b0a7e237428884d9107207cc30f81ab112a206411941a3801a06140b688d901b2015c27e8001021a06ec10488b30446068c24a83890702090c55092c9272e119c15b89b510e63c740c6841b21111256086822309fa2c1c15c85c3028208721c0c495009d068e006818500ae06ec10488b301b213e40d1838106b6123426294a7092b0adc8724381821a00340c2805703760824459822302da036427e871125920504233939705720e220d1c10d001a061402b81bb041222cc111816d01b213f400083e903461c4422f92c88347000427e83ed08ea036427c81a2837700340c2816d11b2036427e800109f2092c0dd838107da12540d1c3571b760f240fc8791034512560b6800109fa092c1c083e9001a061446c80d9021a1c449cf845f0fa24b24046844f844622ca1c0c0d902da00340c288d9037613e495f84fd021a24e4246878706b607e4964845f0bb2118c46a914f236506ee27c92bf09fa04341c7835b08ea131426194a71272439415b85ca82db00340c281bb0992238c26584c702da21cc87282d309c6234c1c0853d0ae223721c0c00d030a05b443981bb098e132c87282b711661324471800110260ab425f84e109f225742548057021a25f4779878f04121acc1d041bb801a06140b6887301b20e040fc81bb079e0f3403283a790b2146a0ddc1bb1b7603620ddc38103f20e9c006818502da21cc91e88e30ca60364000871104d60f0c1e083bd0e5e123c46787a511ba234440988db020206ec24a84bd09be1f3c51b844f11be050402d44df8202114400584df0daa2ba21c0c00d030a05b4439845b08b2115c3f8800d030a000422d816d10e648f41c084fd08b2171422a938307d6068c2474381801a06140b68873056e48741c090e482db04340b6822302da03640c3921d009e17b41c082d1059e00340c2800108b61f4422c88df047a115446a881301f6131c30c88e30556194c02390f909f2042c213836d091a0d6446d8b2b29be124c3fa885703e201f433890d487031164135810d15da08720d8c2d1059e116422a826b28ea131c006818509fa13e4085842706da12341ac94df070221020b6c18701b200340c281b10f9e116c0b685ed09962dcc0fc82c10ba117b602790f9098e07e20b6c00d030a22cc02b820902d90ede0c69096836300340c288b300ae0004086810b03620224104820d10262c1c26583b70ba207e422a8427158a46ac7e545d1801a06144718187021a3bcc9d7853f11a60f0446e43b7960e036427e84f904964afc082843883630434725816d831a3952079c4fd00022a4a06cc00d030a000408685ed01e6269443587d1102605b4459808901b2067c40b40d98bda00340c2800110d61f4407989a5102605b4459808901b209ac46784c71a6e13f4086837d03f211641db8873216a4ba40e381b10b8a159c5e243b7801a061443580f301b2131c69b837d03f2115446a845904d651d496c85ed00021f444d2881302da22cc04488cf00ae04341db84391a5a2bcc10583771ce60be446843b791be14ec27e85a70b8a152c46e81af076d05b62f6800d030a000443587d101b203cc13588cf08a2269440984c71a6e043430c888d044616ec47188730b4e237c15584bd047a05b429d837d221607e43c58455226e23542e893bf0afe3ccc9cc889482db21ac0068185111a21cc086822301b203cc13588cf098e34dc27c87ab06b20c0c468848d07ba098417c88d481e721ac08680d91a6e03cc1c6819f099e17b400681850712205a079cd370bda0364006818509fa0004079816d15e60fa41bb87d5060621ac4688389119e0bec727416d8bda03cc02b800d030a05b43aa838892830034541438980022afc3e8416d81b20e2469b878703f2270c57a84f9001a12341ac83a3030a042c49d894106ce05b24a0c4fd021a2bdc2e1854b0c8225021dbc3b70ed92bde22f85d91466235257ac4fd0bb6171a4e1c00d0bda03cc02b8185021a088c3b8893b0b6222ca3b8d3f30ef61f6a1c4c0011a6e036400684fd021a0e241bd8319138607e43628b4107d24b1c323877095db090428e4ae3a1f604a2563d1e503f12afe46c808b10252a763e888cf00161e92432c87510ee0bec42f45ed90ca34dc06c810d033e53ec2a7838d0bda07e2432cd3701b2015c0068185021a350c698825d10e6063469e838d06fa21940fc8af311b6116c2308d3911b20f5446a4a9b90be14349c34a9180ae203412c889094f7280c7974a5d80ae00340868ef8949f082449d4a0384ba015a4f8c10d140636824b5c50d10bd219626087908f0f003427c84e3091a2d8a318c4fd000227c204fc10d021651ac04f40d990d60362220c41b083209620dac05709fa04342e5893b10ca003420d8a8281ef06d442740d981b200340c284f9021634dc1ab835b01ee1e441b28787088103de006818501b2234c69b84f906ae0d6c07b8631063611ac02b84750986157c9d7834c8f23003427e8001091a4e7c0fc478789f20d5c0858365036918c6085878706ca05b60bf81b510ad03de27c8d3706b60d5c006818501b20434085819f28d6521442b816d0aae03dc1e3878682db000400684fd0216130c246939f131606d207bc00d030a) (q (ReplayFast.packedGroup 6 0x15c2a593770c8e0db40d8893b084e16f44a041ab801a13f40d5854b2592191a0d5c1f901ce13f4000810d0b8606ac9cf893b03bf088c3b841ab89fa170c07380d9001a27641cb81aa83bb1e0428e41b982da0364073800d09fa13840c7804f0bda0e6426683950c624b240d5c9c929fa06d20c7c0d9294e039c02b84f9138a132c26884cf12ea24ec24a81b882db039c06c805709f205040b68975031e06aca5380f109a2133c9cb893b03730d841ad8209049506ae0c780e70a2203640d1800d09fa00040fc845f08b2119c23193ad229e0fa418c802710be250424689c90356106c49d41ab81ce003418c89c9124e24d447685ef06422f7a0d1c3c113fd063e073816d12ea036400684fd0002013c87c83730a1e06141d985ed0e2226d4550824b139225040c783ef21e6291c20c818d1521063e27e80d9009e06143888001001a17b455090f90766039c4da89c9036a043411180e7001a453c42f894101b2013c1b985d7127643cc1f98f2a830b039c00684fd00020434270845f08b2176c323881b07d2272411181b482db144407380d9001a00040868afd02da013c1c883970732152c1f389c903f211640da85db044505b606c8afd01ce003427c89c503f2117c2338463004e453c42f93ad0abe0104814850d17c5039e06c800d030a05b40d181b901ce23742a58b07009d039e006818501ce13f40d5816d034618fc06c81b915fa07e453788d5087e22cc43982a30b4e015c00084f90ac206bc2ad839115ca236c1258209024620e40ee87a50082072c40984b101d2063c3578141048e44dc46f93bf112907760b680d90372039c0d1864100a24aa20dcc1b901ce05b40d1863f275906e6006818502da068c2aa88d30372236425980e70c7e13f40d5864112a622cc29d80d90002204c152808f01d21ac438d8379119e118c0edd49b03f106e6006818502da068c2aa88d30a9a23741d680e70c7e06ac45985a70a76036400085b711be08c40dc8813009212ec3f588cf23f2507c3b241b981ce068c0b6864116e5068e00681850356039c0b680d909fa238c2e581a310e606645b9800d030a238c0d18873035613f407385c50b96116445982a70b4e05b429d80d900ae000427c88130f6e207425e804303f2442c469842d0f1e499c359824b0412510a0d5c0e70b4e05b429d80d9001a0614000810d03b60b1c0d588df0372186490e88e31026068c25e8873221606643c5821d04864aac3e841ab81ce00340c285b90356238a0dcc1db01ce05b4006818509fa17342e181b925d2152c43981af11b906e6073816d09fa17342e1864103b603640068185021a125410e804f0482153441c81b911b9076e006818503b6238c583800d030a039c0ed88e302da19049cb8001001a061440980e703b6238c2dc88df0cae186446c85a702da14ec02b8229048608fc3e88389112a03ec15488730aaa153446988dd075a1db207dc4b701f603a43578a0f0d361bcc0ee81e883b7039c2d3816d0a76036402b800d030a13f4000810d0c4e194c0d18873033206ac46f85c3243a204c07d84bd055a442c3c59129226e08741148243047e1bcc3e8889503be2ab20d5c16d01b200340c281a310e606640d541a38c4e039c2d3816d0a760364006818509f2061c1558afd0abe0e441cc8ae503f2236c257910b0f1644dc2ed800d030a05b406c839903f2039c2d384fd0002237c2e1845b0e821f42073c16d01b2015c006818509f2042c0738b5d11c6068c43989c515fa157c15581f90722010421f87a5020206b411988b3243a338c46c8229028208fc76f88df07f6076c44a4233801a06140738b5d11c605b427c81a30abe03641c88ae511b612bc43989c515fa07e421f82ab0ab214ec02b8233041607fc091910b10721e2c28891370ba6237a119c00d01ce2d740b684f90346157c06c83910495068e073816d01b2015c006818509fa000408682bd0346088c07a88b30996131410488d9074a0fb449c41a3801a061407380d9008a234c01f87a5075e00040d18ad319c628343e881411072237c0db843c834700340c280e701b2011401f88b31b7600340c280e716ba238c0b684cb098a236454c89f481cf05b402b800d030a13f4000810d1026039c47181a30aaa50fc27084c90986514c46c94fd07da2a644598939011e082c75c41a3801a061407388e30002204c0b680d900ae0434439804f008e43e41c883990a960ecc5728a2d0c96237421f88db11660b4416981af09623bdc0c7c00d030a22cc43982a902da14ec02b8001021603a435786b10d361b640c781ff024620e43c09151165e1f42073c00d030a0434073844f000200340c28813055a12f4313816d0a76036402b84f9041a16bc2d583a111b2237c35984590f1e17b43db881d008607e425f8a9912f9039e000800d030a204c15684bd02da14ec885878f0d66039a0b6c00d030a05b40d18381116608cc0d1816d01b213f426f83810b96134432190e5009d0e061c080d889bf068c0b680d909fa0a642e58381892a0e0214cc00d0c9a48f4a6d41a382da036400684fd03460a642e592e9099a27dc16090f915ea07e2254c4cd0c8d076e32b81e303b64c6a14cc00d030a068c459823380ae04342d841a382da1254006816d09fa068ca7e92c9035705049cb41a3801a06140b688d90002204c25b81a3021a) (ReplayFast.packedGroup 6 0xb6413341df801a01149ec40e7898e07e422a845b08b213f408580e68373131c0fc845900ea03c400684fd0b8a4ba44398307294101d6006810d044616ec9b58075055e099c16c939681e3043412a80f1044616ec9b58075830a043490682230b7604b40068619098e07e421f845500ea1fc408682230b4e21d444587c70f3a08f41dc800b12e501d602b80010086010403a88751122203443d80c3005a2c6443b893d0d5a0ec424d871306bd061608682230b7604b42d3800d0c32015c00089b1004e008c06586f10786274c44587c711222034986823d163248e42e9412d898e116c9b481f881e3095406c84c700ae003427e800101e2116c0fc843508760f041de83c3060604b443888b5118e22dc3d192e9008a19642e288cd019620442c084bd07ba001c11d88bc825b03d4085812c81e3095406c80f5098e042c07881f9070a0f041de83c306060494096c2091eaa14347fb412580460e9c43840f184aa036407a845908aa03c43f8887081e303c402180410f8e022440640f5801a3a1c12e8eb081e313f4085802301cf135c3f8886f0b4202e206ecc0b04122f2a06cc4c700ae0034000810d09f24afc4da8383084a1dbc244845b0446032c0228041136221d43e388710f3a002c2b34057801a043402b80d901ce07a407a818701ba0dcc021893b041203c4092841112fe27244da83830ede116c11180230f4622d43e6800b0259049607881e900ae039c49d820901b203d406e8043008a0dcc0c3800d09fa000418c89c912fe106c4a0863115420fa43888461030a1bc43b840f183d2015c073893b041203d406c80dd008a0dcc0c3800d09fa043418e826b0e0a27241ca89b5072e1b1423292c703bd037607a80dd056e03c49cb86f1135103760f480e7001a03c418b89c901ba015c27c893b04120b2c26484bf119a0d6c46285ef1e5d03c60dc81e901ce00340788139025a0d1454d40f181e208cc092815d0259049611981e900ae039c07880f501ba24ec1048187024a1afc33c831d01b2144c00a8051286508ce0dc80e701e203d40df800d229a0d144b541ff849a2daa078c1e901ce015c52780dd01e207fc18e883701ea061c0f480e7001a13f40868223272e04941c9863f02821afc4e485c30da648020ffc0dd01ea039c4ba90e5092e13440c740f1907e037407a81e901ce036402b810b059e0b440cc82b701e20afc4ba88371012063c0e88209041607fca2188350d5e143c0f99137109615fc2e741b99582039a0c2c021025a40a4073800d08ba4f1c3d68941091a0f5442387df00121eca096c0e700ae003491240dd81ea036406e8199030e07a40738057001a042c0c28135025a07e43a791790c96272409386bf0da606e42dc85150bae16dc16581d1279d06e62b5800d09fa0f8c28b8241063a48044a9412d830a03d406c80dd033207a40738057001a04b418b89c9039e15342888233268e06e452782ca837300340738a6d09d20ba40dc423389fa1bc42e241cf801a13e42ab85170bb6192a096c00d09fa13e408584630a260d2422b8557025a254a0c2c0e7001a06140a085fd0a3a073c0fc418581ba1bf40c241db8a0a29b20c2c0f501b203740cc810d009206d40fc821d030906d61e69430830b07a40738057030a1164233885b1275061607a80e7001a146428e854d0369037607a80e701b2003414c81db0386125c38b82cf05a20adc02483cf03f2061406e851d036b0ce43f593c7036a272206ec0f503d2039c06c805710b21e04003805d1276037410487710fe61f34464845504e619ac45e41db801a039c07a823301b201240ed885900ba323a0edc0d90a32146c0c281da8467036414c80e712ea03d402b800d057a4934485825d2179063e424884d0a7a20fa07ac0e701b213e407a8233009e156c0c7897505322742119c23301ce092c4a080d900ae0034154818f098e13341ca880d10fe224422089c88553039c0069387049613e424682a906b2323c1b3896a8553003453d80e68497092c07380d9001a13f4000863105522b9455083eb04d611540fc85ed070a0ef458389750606217c155853f120a0bec47a42ab81ce003418188648553039c00680d90e222bcc9e383770606217c154887505f621da154c0e701b20e444ba818d03d1092e07a88870467059c07340f581ce03d449d41cf868229b40dcc50510bd06ae147840682db150c45740f581b2068c0dc81f902da039c00684fd000213e40e780f506e608cc4e492bf02f20ce4572881b0a3a0fac22d885d008206aa07ac1e900ae082407380d9009e1bf458380f512ea0ae41b0423383d2015c10480d9034606e40fc80e7001a13f400082330822106c4a083ed273e4f1c247824b009e125445d424b81b2073c0b6800d09fa04341c892c9044614743b8804110b908ce0f48057041203640d181b903f205b40d8899f026a03843c281aa83d3297407341b184122b8a0d5c0d9034605b40dc804f06e6011c0d580e7001a07e422b947510be06c40f48057021a08cc21c837514ba16c4a048974846703640d1816d0372013c1b980470356039c00681f908ae51d442f81b129fa07a60fc845708b610440738057001a13f4086810b0ede109c2e289c9127625040fe8a5d0b7a2b8c09a93951406009c5ef41b181ce003406c81a3009e06e40fc816d008e06ac22b947510be)))) (q (q (ReplayFast.packedGroup 6 0x21ba068c1850f8a22d445b81710762161a052c00d098e01d422c80db269e145c0ef805909d2008c037815b038e001c22a8019155213f4000810b025a08a416781f10b42187c05289cf0dce0fac4348277246e4e3a052c45508b210fc02b800d0002031407e81b7130e06840688171014908a602b800d000207dc2768287018a00ec0dbc621084a14e2096c0570002030c161822881b713a402c8aa9098e015c00082d105c20b640f480f90196030c06f815d00e61fa43fb8036814721d43e3800b0f3901d622c84e90032016426384fd0852171418383a2803304d402c8aa9098e10441b98057001a13fc27e8001021a042c0fe888d1396088c90685bb01c6090406580c30b4e057c0038517078207e43b789d3087e116c213862100461b9c328859d22f6210457180b9112e00644538899076208f44b9405980ae0004086810b00b2088c90685bb01c604b403a824102be4e5c4d88b51047501d6086805901b6088a02cc4c7036e202c0db80a300b2061c2638057001a13f40008075034614440fc85c508b6152c9bb89b116a2528411dc2cf23fd08ce3e28745149101d62638ac7036e01d427483c3015a008a0dbc0a300ea01640c384c700ae003408581b708b216dc0fc85ed07820ef41e180eb0a3645449d985d705b600dc0f9861f04ce42fc19b87a1134e22ac29b8895115e21442f585f8836f01d49ad40a380ea131c0db81f908b2028c9ad422da7f61f32092c10d0ace04945fb422981ae07da051c4c7036e07e422d845900ea01640c3800d1362145c11480a30586077e2a5864681470b3c0fc845b16a2001c08582b503e207e422a845b08b210fc02b800d09fa00042d080df0c3e031407e81df07a6120c3ab81a102e2029411686970146283c58c88cc8453131c0db81f908b6009c03a815b16a226c4003845508b210fc02b800d0002192c0fb826d04520a0c1448287018a03f40ef83d309061d5c4c3823303431f6410881a0846705c41168acb01461fca114c075098e06dc0fc845b004e056c0fb89b1000e115422c843f00b2061c02b80010196030c4de828d052a077c1e987c502e208b405188c9112622f411488ca845b0004415880f104220b4114c07f0e7d077e00684f908724afc244407580b2061c263805700020b4416c814103d201d40ef81b703f2116c107c9b116a247fa0efc4c700ae003427e80010b8a27dc57e839103f2116c21389b101b31224065407582820b4400684fd00ea17149bb851680eb050406c80750fc61f340f487cf05a2131c00684fd0c9606dc3f381f90b5611543ec851d048e1f2c2d081d10b1640b203ac14100ea14720dbc4c709d20e0c21d4125821a159c9ff407581b207a40a082d100b2061c263800d09fa091c28b81a326ee07e42e2843f08aa01d409281850fd212120c2d3fd25ca2552092c2d9001a050427e85a10c3e07a411488c91166224c46688bd119609bc2c585eb093a28c2078c00d128603c444988af1156082410585eb1dad03c60e8807f117901d6086807501ce22cc44a88d500fe0512073c075001a0434603825d1d06026c6fd4075821a39c45fb809b1bd1016600684fd021a03c443a805900ea03643e380e710e2061409282d10282091c0f4888b0a2e21bc439937703a222442e2894a830b131c37a4125801a0434085915105a60b6c0e582670f3a21cc0058c0717ed039e086810b044648342dd92f30a39038e0f494ec80eb03c443a810d000e01d44d880270f8e203422880a310e2061415782410439028e152808901c64f7203ac4c708b607e41e180e680b301d4263841106e629f409a880b08220dcc03a8a7d026a25fc0788875098e03643e3805907861a8a02cc00f08a203fc1168057001a011c3ce80eb077206dc02c867f120e1a6c0518209041e305c53382cd04da095c133887281e301d4263841106e6003427e92e9008603c44bf8a7d03fa04d401280d90ad2159c40085c481e306e4235804300ea10441b98057021a049406c80dd20522ff424190e917fd0376086810b037e1fc40a0815e81b34e24078407581ba049406c80dd0372077c1c884f9257e010c086807501e22fec42c902883bf131c006810d09123f3c21289b48373011402b800103be032a06ec0d9001a043443a80dd00ea21c407887c7037226d41c183970ede1164254888b112216ac6fc8e81013630120dcc10d1cea2fec044800b101a01043ce40f1898e003427e845b0b02444c0fc89b508760b441c292ce81bb0364006810d01ba116c0dc89b510e62fd47d740dd81b2131c08689b116a243e42f694751956115408684f9257e1d5c49e8fc081b3131c006810d09f2037407892bf136a0e0c1cb84250ede169406c817908b2116c5288489044626c45a881df10e220343ab888b0f8e224404485ab127a3a82078c0dd01e2042c09288730372009c0118b5103964ce45d2884e83d300340f441b9898e015c006845b03f217b41e083bd078603ac06080b5110e1e7413388830fda3a9c1368b3e824b010c01180e7a74e009206ec0f1098e003427e807501ce13a41c283c107060f0c21d81b925d221642e28581024a40a406e41b9801a13f4439887510e21e74a5080dd0b02002c3e340e780ea131c00684f903f2116c0dc80e7257e109406c848903be21d43e388710ace003c00588330f3a072c8a681e985a2) (q (ReplayFast.packedGroup 6 0x9fc431418b8ca60404006810d036609c466b8ca919b218ac102412d801601d400c84fd021a03ee11184f30b85037628e84f30015028e80b83b727ad01d600580750376006400584cd00ea028c16881f9286a444a051c00d09fa1934051895301b7090c9cb40a388ce160447f81f880eb13340058019001a13f4086824d00ea0ecc23380a3043a254a051c4cd001a13f415d85c703be145a03ac00b049a010e27480ac8017006400580a30786010c03a84cd056a037203ac0430216043403a800b0146072c0af80570002036c26084cf018a0a1c07d8b5101bd03ee02180e30032036c2678771001a13049ec80570002031427e85cb01460f0c03a831909f2485c0168359135e156428880e594723ae206dc04301c613f400c85cb021a002c03a810b0146072c0af83c301b60c640fc80e522ae0e7490b877103122a1c51c8ec90a0a3a82072c04301c613f400c85cb021a002c03a810b0146072c0af80db16a226c43b8818901b328e463e4043821a002c03a810b0146072c0af83c301b6006403781f901ca03ec1118043025a26c40c480d90c49062608680fb04461dc4085845f0bbe453c0b78188825b01bc0e5810d01f2485c0cd812c81f713f49134043859e039405183c300de07e4086800b00ea042c0e5815f01b6006418c8057001a13f41118043038e145c23482c301d60e7455d8a870c46434c2064043821a088c16780e501460f0c03781f9001601d408580db00320c64288845f0bbe453c0f980fb008649143b8818990d228cca0a8917117a16bc49240fb80de015c27c82c30ab203ac1d140e581460f0c03781f9021a002c03a810b0396057c06d80190632015c006800125d2512c06580c30a720c0c06e82cf05762bd43b881df0c8e145c06c845f0bbe1b9c0f98a33108221a448b88bd0c7a505206ec00d09fa043410e89530342192a051c00b01b601d400c8057001a13f4000810d004603748a6934f05a60b6c906826700de028c2e581a10c9a2bf41be80f9019f4fb406540a3801601d4011914d05a6003416d826700de043490681cd034e4ecc06e80190c96028c37580fa8147008c00080e5024a028c54e8023024a033c137893f11ea23b4477853f0ed503960678871116a1f3445988cd0f46231c1dc8235053a09bc29f9104801701d400c800d09fa0b440a0824103d2091c2e3806f0c9628e430984d501ca008c07d800b024a305461e815d84ba22ca005c0a302ba22d43e6800b0f450576067815d0fb61e4c3f187cf035a06220aec4fd0b8e057400581ad11da23c4467818984de45d20aec7af0f1a023474940fb8046224c44b87cb0f42002c09240e580ea039400c81410482003416881e900de13f42e3864b1472091c170810b02ba01cc02087711b8a3a4c76b8e6f03c2062206cc06f00ae003400089b107220362072c14126d1036e072936901ca13f400c807501f609042e3824701b600041f6805709060fa4318831902160e740fc84010316049419e418b83d20b6402b8001041d03ee0728001003213f41f68057090618c403a8319021a042c9a780230a2e0f0c1ce839b1362152c2e182230ee228e49e040e581b601d400c800d028214440db83bd0786008c8a693b305b600dc31180591729036e000801909fa0fb402b84830c6201d4006810d000e037406d81410a2206dc8a693b3077a0f0c16982db241a00dc311805901ca172c3268afd01a23ad2072c00d09f2188c01b80590c9615647218cf881b701d400380dd0002006427e83e90c620034085934f0a2e0b4416c824103d20f049bb85c703f228e41ff840125aa1f1406d809b1c7a379a06dcea10a123b4a03ac0e501b601d400c80fb0a3a05040db9397056e43e207dc0db021a01d407d80568313097444a40e581b6038c086807500ae000407280cb01f703ac4d4821c81cb006403a810d01b6088c071806f001a13f424487110722176c96440db803201d406d80410ee20b8c02183c3004e0c64006810d021614740d0818b045a06dc0dc893917a6503431e822f088e2b747578e931dae39bc20b820704ba04e441d883310120c8c0c482eb01f6039423683f10e4d06e642287db001e23b20dbc4fd000218c4297418b8ee204345e58bc503162f4a0d0c4fd0b96176c1d9418b821a2f140928bd5106e21c44608811083e08e40c591ed0b11036e03a802700320dcc00684fd2052147428d80db008e1dc40c392e90372153c5e38bd70b9611ac5e8825d0be62f5206dc3c100ae003427e810b01d603b49bb81a080eb009c03a90290032146c1e080db0a3a06dc3b88b9c836f13f408584cf153e06860fc85cb0bbe04940b7833c81b7146c1e0810d00320c6427e822301c601bc0fc83a30a96489a068c4fd0b962a7c3b840a581c6172a03ac0190632003408684f90786490c039868105a60b6c906826700de07e41d1855915ea192a037c0570002130426780ca8033131c00c86a3284a00669d3801880b314dc9b24019803201642638057001a0004086810b00de07e41e083bd0786008ca3088030a2e00dc0a0915105a60b6c07c826723fd01be03a845508b213a400c80591552131c02b800d0002042c06d934f000e008c0e3851700de02948ab80f9059e07c40689459036e4b5401d40d189fa168402b8001016e1b9c01683eb0872210418480d100ff12143e2887b00fe) (ReplayFast.packedGroup 6 0x2c02b81a181da0122096c12d00ae000414a828901860324262940a825b003430e4101855e099a06ec2110082227206ac241269d02be44a886f02c22142050cadf019501f616982db04cd01be006828304cd010610893b50b0a247200fc00d205a097485940199142225444e886f144a22bc4558211053a12742f1400b8032043411184fd001609ac071806f0d8a170c15d9397001a4b242a589028033002c13584fd0032172c2e384cd0d890066005826b001a007c09a8041003213842318a3903be146200cc0410032002c1df826b001a13e41d981f914721304267863100de050428793d90ab201f420e877b014202bc00d804713e101f600583bf076613e413580411472143c0fc806f099e003426093d90ab218c400f801900fa231c46688710a7e1cc475e922d08323aaa03ec06f099e003426093d90c6204342d78891024624e473e8387072a2822020c01f0032002c135810b00821b14267832b1cde04041a293bc8083007c00c800b04d6010403e84e1278e04b41a4810080fb002c1df826b03f2133c03a800b077e07e403781e90159010600c800b077e0034020807d03f21304267863100de037446293d903d2006c02381b307aa368a03ec3490015010600f88c90032002c1df826b00ae003402087cd01ba07e422e93c7117a04043bd8b5d119a062c45981a1118a14e405b94f10fe601f413980d4834317bc1ea90a68317015c00684fd018202d48cd8ac2820304340858e811cde04e45ea40dd801609ac26780758ee24f0a020c00b077e119405781f903d201ba00fc00b077e09ac06e88370a2a040451c93c3008207e4267806f0ee207a400f80ae8083002c13580dd106e14540808a392786233400c88c909c2119403a87cd0ef603e402080450f4621c40d68513118e14fc1dd876c82030efc00684cd076601d432540dd8032002c1df826b001a03742678b5d03f204049e193c7025b206c074c10d18ae24e206ec019001609ac02b800d0002037426084cd00de0314143826705a603a49e18101947216bc28a884c81d31dc40ff92fe81bb006400583bf04d6003436281f908ca1dec9e18a390b5a192c4258075821a042c16882d300e9006600583bf04d6003427e810d0216006449a84cd07661b142e3895303be0b4416990c3108a01d61a4815e8033002c13588c1001a043427c8627003201d442280dd14721b1428784cf00de24ac9ec887f0ab2048c29f8e7d041a3eda06ec00b04d601d4422801909fa189c2e588c1077e003408680dd011e11940fc806f099e07a49ec944f10fe011c0918d6681bb249c02b800d0002042c064919b24c22284142828910c624cc08885e91f5501d600c800b04d6189c03a85151472023c232801f2669023e49384fd0c4e172c460800d021a023c46c85ef20623fd41048ed6811f249c25784fd0c4e172c46082a700ae003408680b50ee24f644118e8101d221fc0c693d280eb0efc02b800d0002043408580c924c203140f482db099e057c1a481f8803313f4005826b0c4e172c46083bf021a130436281f91472119422e87db122e00643ff807d1c164ff46fc401989fa189c2e58057017a02dc46c877110460964749400b80ae0064005807501ba09343c0812d0316068499881b7011e23b43d7893511f6218c1da8101018202f441187ff27be128c1624101849a1e043d788fb0ca60ed408084f906b2249c8c284af064e1852047d33109fa172c18c8001021a071c466890511ea21b41d88443011e0fb4250408f80ae030405e882f100e12dc0478a7f21bd071e99884fd0b9609343c0810d038e16bc8848cb4838f12d4329805709f222d43d188b710a6110c1d8810121be1fcc0d980bd064e0d648c241b781ba002c12681b68343002c06e824d034206de056812d00160374126878100ea006400684fd000210fc233939f08c228e429c934d1fa223b43d78935125e245c45089270772040432993bf092612bc90741a18316002c06e824d0f02006418c805709f24c0401b80b5017a268c0238359155e02b20c5c00b01ba09343c0810b0342062c0d3c27f006d0686037812d00160374126878100ea006400684fd00020ef40fc843f08ce4e7c2308a390a72453c9a68fd1124e168447687af126a236448b8ab707721d1a0c5c07509fa006409685cb0016037412687810632000408683030316069c1f7854107d224e40db849b039a06843d387a307620be42d782a7166e071a0e6c10d1272233447a863d05f2400c1048ea08343043427e85cb063200041f783e9127215040d088b3119e0a9c0e641a1820215041da849b0ca612d4337878f021a13f42e5831900020fbc1f489390542073445a83df04ba06820e6c4b50ca61cd438683b50202126c27e85cb05f2073451c81c7838e400a0e6c581000e0cb20e3c653096a19bc3c789890c5a4b2c75041b7821a01d427e8019025a172c18c800107de0fa449c854100de002c06e824d0f02003427c88e5116e1ea44688905077216bc08087471fa223f40fc84890e2253ec43b8d2d0412122a0d3c00b01ba093403a81a7235e24920d3c12d0016037412681a7036746bc45e41a783160064096800b01ba09342d78fd1015906862d7810b0825062e03a84fd003204b42e5800b01ba09343c088c1126a236430a87af11da0ee447d83030216150424d82f90316))) (q (ReplayFast.packedGroup 6 0x20a4898813701b101fe005800d09fa17142e3931708ae15340e74019816213f42cf84f900160d6c018801900fe07e406a8a6f01ba03f471640d5887e13f42cf800b001a00045ae815d06360fb451c8e45228a12ac03a8171125e24cc49a87ff1142249c2c291ea80ff13f427c84d109960c944e28a3901450066018805709fa02d400c84d1064a04b200cc03100ae02d405884fd0b3e002c08581f9087e00642d385c50b8e29bc3b78427153e104406e8ac5009600ac02088411c462bfc6f28e17239a08ca015c10b052200ac599401980ae02d4005800d09fa00040858b5d02ba0c6c1f68a39011e01d49e1845d105244c400c81e101b101d6005831b09fa167c25589d504ed00c60058057001a13f400084f90062031406593d903d20a1c8bd8267056a0abc2e2855f00fe028c0fc815d00e901fe00584f90abe013c103827b0452083a020c10b02de01fa018c10b09fa02c401889d30b3a05bc0d484bf03f2037402080f101fa002c006810d09f2088c906851d084e1bc406a8489009e008c1ab802d00e103c6005851d1a2e1bc402740418062274c058810b09fa16740b780dd0a9201043eb8de4808302c401889d3035212fc0fc804109fa1674085854902de03740058057001a043427c80fd017a0514078851d084e12241ab8b6f00fe06fc15f819b27260122078c10b02de002c006943f003e013c07a825d1aed010608584fd0b3a05bc06e843f0a9211cc006810d0b8a010406c814501e206167f9825d1f7105164a187ce81e3042c00f8669041603c43e640f5801a042c8178ed5040a3ea206cc4fd0b8a042c2ce816f001a03640c288c9119622cc46688930b0a17ac72340d989fa1674006810d1bee37a46fd825d1e650106085816f00ae043405e80fd008206140a28de88083002c45c88cb119a22d43f98281094a12e41d5875e806313f401880410ee2171c06c84fd0b8e015c0068001147e130c0618953059e037a020c05709fa000408681e6806302c4018805709fa0004086804101c6088c90680c30b86035c15d860315da07da072c10b02de002c18d8835280e02e2020c0b10062015c005831b09fa000408587710b8e010406181e9147e039451c81f91d5e37147498e6f08ba07849979274808313f42e38771016200c402b800b0636003408580bd01ae0104261860312a60b440f8859f035603d454541ab8016043408582cb24ea2864681947f028902be005831b02161bea020c4fd0b8e1dc4005831b016200340728a3903f23abc76b8e9308ba097448a88cf06162362018c00d09fa0004085859d07d205bc0d580310ee2171c0e8804101ca28e42448ec1282a3b4c87589df1139010602b80bd021605bc005800d0002130c370943f21d6013c4349237143100c608584fd0b3a05bc00083e90016015c006810d09f2038c111920d0186170c06b84c3057612240fb8357006200b402490b5015e010491b8d548357015c27e8001021a06ac0f3c0e30446030c2e180df05760b6410e41ab801a13f43b885c703a2037c16781aa83a313f42e3810b02de015c00080c31c8a28fc51c41ab98fa27b451c41a9897e50ba0aec00b09fa000422a8718825b0434111800100ae032c2658a390549044602b800124b102c60ff80b1022207e4006864b09fa04b453781ab272d04b609681ff0162044400680010476015c0d480c30c9a002c07c859b02ba06ae16c862282bb003427e81f7051e05720d4c00d0ca105762d0861c82231344261822e816307fc096823d04b207440f384cb03f2115c22d800b09962b1427e85c50476015c00084f902164e0c4f583eb016e05740d4827100160c5c27e85c5001a042c2d080fd0c3e0614136829311721f3446488cd117a22d444987f310a60eac0b886570972162c05c849f01621ba4335811115de385a0d4c10d021614740d480fd0e6d06a608581ab0351057612b8295001a042c7b08fab0496057214ac2950a1a386214ac10b01fa09c60d581f1048e14720f3c4fd025a09642e2823d14720a9412c812d1472074427e81f903ce09c414a85a0811f023c49a4295801a06ac3114271801a187c9cc82951c89079e00681f30c39074612c812d047a09c451c84fd0b8a4f0c12c812d047a09c451c800b063600342b184fd0b8a07fc11d810d02160a940fc81d108ba09dc14e927503ce3eec7a781e31fe1079e0858185041240b40f38f60854b015c0e380ed1b390a86005831b001a043449c8fbb1fea097446c41d180160c6c08581f912ae11742008277053a49d4209800b06360434085814503a207849c288d8853b04347578fd70412403213bc00b0636042c44982cb1c4a40340f08f7e84b308f40ff812d09fa04349cb82590f9209c62658a2a84b3003427e82d9047e168430f4257821a3f82125c10b04124f5211ec00d0002015c0ff823b0ca2030a11dc00d276108be02b800d00020314065829504cd08a6103912b041a1e5a072c4fd021a170c11180e48423015c00084c3056a032a107c00b009e042c44983610399081e448888b0b5621c2102c20d026f078444940a3838e002c086810b212e3ae40b680a3026e3eea072c4fd064a071c3b880e483ff0034167862283e713f42308bb283bf015c0068001056a1b820e6c40f1a29071e005805709f238da096c00d025a188a0dbc00b062e04941658bca8367) (q (ReplayFast.packedGroup 6 0x39c13382b505660abc158855713a235bc0f8820f0cce425c2eb80d500623fb443440f1838e35bc02b846b08f20d32073c2db050e0a149288610808301d400c81410162002c02b800109f2039c1ad80cb01e201040fc80ef01da1344046939701fe009c28780f481ff006403a80e701e201040a0800100ae032c0fc80ed01de032428a815b004607dc06b80708083000402b80cb0192002c00684f908c6117c01180270056177c2ed851116ba155c4ac8041025903c6073800b003205040788511229a4ecc0df81cb0096002c27c855b06b635bc169800100ae032c086920d153e03e44e8808d212e199c09b40f18002015c07380cb09f2002c1ad8019028202c400680f103f203bc07684d1099602349cb831b01ea143c3409029024a233446288b3059617bc61340f58016043427c8557033e35bc4e890970cce22e43e688cb119a22cc41b88c710e203fc11c81af04e903c6000805701ce032c0648075003202c427e845907da0504085939108c6117c8a7800b062e116400684fd021a042c2d185db16ba088c4a780f101722ac416581ab0642085480040f1821a088c8a7800b062e22743e58b1324ea267451940e780ae039c05b8019098a07e422f846300ea02c408080f5248a00fc9cd8959004640a407840f58162006403a80e700ae02dc26281f90202117c231800b001a042c07a80270bbe176c288816f16ba03f4096c9d11c8103d6058801900ea004c0738057016e13140fc800b09f2003422f80d909120d5c231914f028203d48a693b303964b8a07ac45f08c6042c07a80e589fa043408585a301fa03c40728df702723792080c00b001a13e4080855f0bb62d72080c45f08c60504005810d0216491401f859b0046057c81480f101eb177c0b740f189fa168c07e8bc081cf006400981410016015c00084f90186039c9cb80f10202130c2af85570a22070c287802703ee03d406b810682030064009814101ce4e5c3b88075001a07e4231845f01b20404325818881e3006400980e7001a03c40fc864d025903c607380190026015c0a093970ee2000406180b109fa042c27081c7098611e42e585e51d7203c49c885a2826f21c4459816110a503c600c8141272e13f42e5800b21ca0c6c0278d6f0ee21664589810d021616a410740e780ae006400980010186002c18d80b109fa0b3c16980f10092013c0cc802b056e0afc2e58771026e071c23c8eb901be00b402e85711d6a36cc29b89ad11f622dc31e80e6826f006400981f9025b118c22f80d9031103c61698019002601d4005800d09f203c426182bb057e07e43b8846308be036408086470ab614445b8802705f90406231845f229e00342ec8af71daa097474840f185a60064009800b021a13e407882b7033e03d42ab4013897e004a07ac0190a2213f42e587710a1e2dc40139029036d03c600c805701e2120c23e81f908c611640c440f1801613e42af82d31b32002c00c89d10a22143c0138b7120522eaa03ac0190afe00c403a408d81aa002c596805709fa023206ac0570002524a046c0ef01da4e5c4b1408b821605bc02b800d016a0a1c080886880eb006408580750a12142c6ed914f08c607e40e38dde80eb15fc00c80b1021605bc01880751242163444e4075803215fc01880d90162042c0b7807501160fe41fb881f003203640a080d5011a179206cc05709fa00041f5847900260fa2046c7cb003213f406a81f9011a12fc26185ca811b169c005889b0282015c0068001011a132c5f780cb101e22bc9ec80892605023600584f906b622840468eb281ab002c2318459062e453c93a90348117224c465858f117900c60a0800108be00c40fc840b0f76179203ac10b0afe05bc00c81410016015c27e8001021a13e434e80e3044608742dc82cf05720adc06180cb009e157c06f8031028a0fa403a8d6f04f643ac3958a3310f501d600584f90abe042c2bf816f03ca203c450816d0f96022c470403180ae117c0fc8479081500660588057021a00c400c81fd0572038c111821d05b2090411f80d501da07e403a87b501b901d621f84fd0b3e169c06c87b500e90366006810d021638246fb8e471bca097446f87cf107204e43a2407580ae13f400080fd028a02dc06f83eb252e1b2406c8075001a03c4a46825d187503c6005831b1d22402c80e8c130836026c3ed40d9801a042c7af825d1f510356086822309fa023e4e58a9f0b8501d6006810d0309006601880b100ae003427e801908d602dc26281f900ea167c04785c714de109c20880dd01fa391c57f8e09230238d2047c0750062006426281f900ae02dc4a680b1001a2d7404789d301fa0362047c4fd0b3e002c18d8a391c8a117425580af04ee023446c892f126601fe4508585003d01d60188019098a07e421f8057016e2534058800d09fa042c0b784070afe255c20089d302f229bc5ae8a3900ea4f54150800d01d2082446c8933126a17ac81840758f9a232446588cd11661fcc0b8899a803300c40588057001a13f4000810b003205bc2ce807503f2117403f919b019101fe968917a80eb015c27e80ef09a20c94037812c803300c405884fd0002167c00c84e109a2132c19283ed147204b4205818a803300c400c82bd016213f40058057001a000408581f900fe2d740ae80d506360fb451c80b5011e01d49e1845d01d2) (ReplayFast.packedGroup 6 0x216400d83cd0081006e00c88870026138c005800d00361e7402580f90c9a20344e88a351121017e00c80130016042c1e783c70ade007c025805b006e03da02dc10b13dd007e00983cf0016015c086819f092e03ac02440198032004c0c3800b00962bf427182990346007a020c013079e072c28b81412299006600c805b0016061c0098c11021a1f8402f804080cf004c00591768033016c031800b030e004c60884e3001a1e5c03389d1153e191c32682d105a60aec8a680190ee1019e00581870026304427c83c706ae2682031c01309d2444c2c0865a80b7002c0c38013182213e4085805b079e0f1c693835704fe099202dc00b15ce004c1a38187182213a4271800d0a36145c02d8769003e191c27794cb01a21e5a02dc013068e146c09a851700162b9c0c38c1109d2138c0068023008227443fe86470c9a13bc2eb82cf0b2e170493a40418016061c0098c1104f6003408687971ac636c4104803184ba1aea00fc00b00260f34086810b0a36145c0e5814102be0194035819f13a2314200dc01305a20b4ca2d914c803316dc2fe40098f861e6c00488308003002c02b800d0002043427c85570ab651ac15f826723ee030c01b80de8027007c005801b063600640098057001a13f400084f9021613cc2e3804100c62a7c01881f90c964e7c230846503e6016c15a81df269a453c58980c306ae02e45b782cb1082082c895403189c24b6c01840638082006c27e801f002613cc2e3800b09f2157c51c805b03f202b412480a280b7006c27e801f002613cc2e380b1021a118423281f3269a037405782771fe208248164041803613f400f801309e6171c00c80b1001a000485a809f015a46bc9d2859f09c2119406e943f0376453c51c8655054209dc033902c8063015c00680010422130c8bf401f8036004c27e810d01f6004c15d80da8037004c000805708b607e426584bf019607a402d40198026002c02b800d0002006422d81f9099612fc02793d901950066009801908ca07e40d9801b0155006600984f3002613f408680190b8e170c12182bb0439006600580570032007c015c0eb009d007e00c82b7057e007a00cc019005653f400fca39003d00ae02b800d00022d7432584c30195007e05880310032004c27e802b11b224bc02091b10b3a245c2c1801e808324bc27e859f00fd00ae02b801900160c6c009800102163f440fc81c7022203b40d98eb900562544065876908f24bfc0748901226100c6005831b122624cc47988cb00c6251a00cc041003200c2031c30b0b5a0a72020c1e90026002c02b804f009603b43c081bb03f100c6036800b05621c5c8724019803201b40f480130162002c02b800d09fa13e407185c70062157c51c82b10eb6099c2cf8287050a0104076803f03f200cc23080dd1a090106005801903d2004c0ee80488063002c0068b5d147e4f64027401989e6004e058800b021a042c00c814100ea0104031851100da057c28a8ae700262d44073933903f2116422f85df0baa176c06c925b06e2537402c93a9162642b2009c10b021a00640a08063008201b40af85150046002c288807500ae000427c86550ab600c422c801300e207e41ad84cb099235bc06289d1050e00b411281f10e5a083c333909701aa175c3998fed011500c603180190a2a00c4005831b0032018c28884f9008219542ad8075056a0acc15780f113a21dc40fc85df1d9900c6020806d0216043400c814100c6057c011807100160c6c28884f90caa156c02b800d09fa0004133806f09da0a1c01d807d01820d6c1f68d6f06d6087c01889570bae134450689d10146199c86b8b130f9a01ec3f9407d801613e42ad80570002031407191e90ee215b2036c00d00f9018e0208075003202c4005806300da07e422c845f014a02f402785db011902f6052802700ae003415893d900de02f407240a5804e015c00680b50182466c072408d803201b40fc845900820504a6e845f01b2018c013800b062e04348ab8771036e40a40dc822d00e624e40e08bd30dd62752036c063004e002c18b80410032050427c808d29ba146c052806d0d0240a409288710ff22ea45d7816905950296020801902820234a6e81c700c6009c005831700ae003408680ed009e4f6400984790ee206dc75c81b915ae08b2046c04100320504005800d09fa0234079804f01ce0ac49ec90e50a9a004c05240f38032018c013807501e61a0481485d7176103ce28d8063808201d400c800b001a043423181f90a1e039c03185d70286067c079828704ce0ad44e88dac81e700640a0804124b601d468b803101f9039e0058057001a13e40768049009e0ac49ec90e509861c72031c0f50032118c0fc80410282018c1a585e501e610e428781c70162002c006810d09f2042c078826700de039ca358287050a156c6b786490cbe27440e640f18082002c27c82b505660ac42af89d101e2134a07ac01900c6143c23181f90082002c02b800d0002043427c831b165a132c25f84c9121e088c9ec80c513a2013c143826705a601cc13e8d2b101220dc04487c080c7018c01040e7801a13f4133806f05b60a1c14285a30c220bfc01d40638032118c0fc80410016015c006810d09f2143c1a280e701da013c03182b127b248c40ce40e78032143c23181f9038e010403a81410016003408684f90216))))) (q (q (q (ReplayFast.packedGroup 6 0x56c055817a839702ac4b040d187ea3722055c525154a034405541b99e1a4b6478a4125824a06e40e581dd154e24441b98c93193e074463441dd824a32020dcc125039606e40af8c968373072c09281b9154e0e2c64b41cb824a310a0dcc12502f714941798edb0a1225bc772412582da04946458aa71222072c1b98525037205ec2838cfd19f2063488041cb824a05b40af8144824b05b40e58125154e0dcc488850d19a632e463781d1831a0732092c1cb02da2a9c1c58124839f1494179896e839b082420d897e83971434642412d825a2d320e4cd131cc1071e3478f6483872d146a841c18af2149406d41bb9a964b646a941b98af2036a0dbc7250da6106429941b38a1a06ca0dac5250e220d5c1ad847b131506ce283904c835f14342838e9a835714340d1c5071ff90646272861700e5063e286850720ad062e285904e80f701eca4441898a0e35ca0c2c50719f905ee2838cc082f3038c66b400b86c6120400541718a0e38c20b6c507189d057e292921508f60e2c16e84e7062905761b394970e29056e1b3920306b209a4181414b8a16141c83c41458a0e33720a1c50d026d05062838d8e826f141c81b412f8a0e367a096c64f059e0ad487741258a1a332a088c507203104362b985d726cd042e2828f1e82030fbc1ae40ff83222b8207ec3750aba144c51440fb85de15cc02b913f0c6a17dc4ab859c81f3453c202928081ef51cc199801e81eb100ca5c40f383c2074a000c001142d03c6000869881d300042fa40e780022c12072c0010a89038e000912081bf000439c40dd80022d1a06dc00122210366000866481ab00048be40d18002284a05ec001128902c60009142815f0004510400580020012055c50b1e6902962838f30811b1d7404640a38c5216d204fc20b04263932046d1d500bd022e4b08eda802b2a2401e801480c7107402c40518e3e1a1c96e404b8bae15cc5328051233e11dc218814b0096255c1ae4059866a4622028c607025e1de4559404b843607dc929813280371064925401580c600545448159011900565ed80a3002a012c0318f2f00363744544857302ae175c97c81d903de3bfc12e81d50dba449464382790c8213642e2841103fa30cc728404b97b6028c00a8f27013e022c777801b00b22a242b985d725f208dc50d8341067e3bfc34581fd064a07e200acf270116000400d8a8900b20bbc777921f1e524cec35f86790da634dc890808d046e054c18e8333002a3c74028830f061a10441b9804b0aa61362051c135013f3c9c045808d80360164544811d03b2284408d857303da45542eb8eff039214740fb831d0666281c3208f1d09b2171420881fd13f20c3a045c5031e5501fe20d820903f5007e00082ef0ae6175c4a294a50a3a0b441208247064a17142178b310bea193200dc01b1e5a3bbc02c8a891dfe01f400f8f1c80fb16cc368807b94ae468a03ac41d042630cc87f92ee80e34b0c96f404180021ad200cc5d70032136200dc05900823c9400d8b1b00ea018a02bc0010a010106020805700e2051c77740719e5a007c78e8e511dfe015c020820d133205640ec806f03a60c7436e8027224a0264363404180823bbc01e80568083015c5ed8eff1e5a007c78e820b1ca210840ba86dd13821afc349804080cf10848fe89911865015e76f8f2500e2006c0338f0f1636015c03ac9c722ba44b426c84c305ad01c676f8eff1e5a019c7878057003e3c74792915d1ba20c740f08e5100df08349bc401b951200f400d406d86ba07c498240678a1a3b7a00dceef0036018e79585031e4d017e86090b9061e2cec094401b9e4a006c796805f1e1e100c8a594ad229d017e208943b1dbe3bfc792801b1e5a394410485d7085a109c00f805f02b2256c28e405f85ee3c745ed83cb064204d40fd401b9e4a15dc00f8f1d00363c3c20191910a9237445ed82270e063944348805b81361b1a02cc01b1e1d015e2858f2a803f006c00f40419866374200fd4951e1d006e2828f268033171c15d81570439004e09791e322a900360008534801715f41b8836f08060ffc2928a27169900262ed83490a2d0006000801300120f141e4802309d24862004c0010026002c004800d068e0f42006c00b001213e4006855b0aae0afc00088f700250036004800b09f20d5c0008019002604341a383d100d601945ad8c4f033e46144274009801613e41ab80010032004c08583cf1a4e15ac00f827f034600dc98a884e8003004c00d856b0036004c271800b001a13e4085855b0aae50fc00081bf229a0b640a0824726c6145c1e681a70026145c1e69363001a042c0bd862300b22cc412f85648003006c00981b500c6006c0048041001613e42ad801309c6491481483c500010106086800b09f2006c2ab855b057e00248fb946b0026003428d83c5006e188c02c8bac80130024009851b078a004c00d89fb001a138c00584f90ab6155ca1f82bf0216455428c814103ee49240bf861d00b21cea004c013003627ec29d88490f32247c3cc8849002640a41e2883d088a016c004401b8026138c0058057001a043402f801b0a360f341e28041033e48f402480eb0e2e493416d80370c46016467c873b031d0106005801300be006c28d83cd0bfa018c033801909d2138c0068833009650b45d789d10c8e13bca6580d11739006e02f80630026) (q (ReplayFast.packedGroup 6 0x177c31243b99eb6324c1b3923b21d60c741f785031ebe44b47ac8b551cbd0ec61d883b91e9602ac64f8367039648ec875912d063a0fbc7c8873d14963e8c2088d530ae618241da43b987620ee41e38f5128da32421e3c57f0bce32441b381cb225a3d1c5268411083235147a793070e2218245a743b987620ee40558ca506ce48ec875912d063a0cfc1f78f9712ae0f1c5268fab08223b9c2b985d7259252f21dcc3b107720f9c6408367247643ac896831d07de0f421f3d2cb04ba06341d8866307ce082c0e5923b21d60cfc4ab94bd04d6287c26c8e6e87cf4b2c63443b99db2324c91d90eb067e255c1e58d4687630ee41d883e701560fac1f4911687d702ac7d483e9a5960f7a1f3cf5f0a063d6a1f2c20924ee106c13e43e380ee120ca5143dd87ba3e721efd16b1cd10f762818fa687ab48ec875831d02910f467708b551c910f2e1c794bc8793175ca5043c78e7a3e5a1e1c42101450eee1b98b4e87733e641dbc5031f410ed63888354876329847a44063841a018a1d6c5071fc50e9e99985d7233e1dba1d1d26307463d5c1d1850d28e63fe21d1d26328e60dec178826507463d9a1d2c2f106f60e8e19d800487430dec18d804901da4e0a1cbc6e5094d0e562838f4483eb14540fa4393842601621c4c1fb1ead0a1e1438f3e870f140c67e4383a36a33421c0c507186d0c9e06a801483c7078c0f0832682a3054408d437b81aa0dea1bec1df04410dee920801506ae10ac0fc42178c52085a1bcce7f0a0639ea1bbc66d222507d608e8a110bba07d21b8c3710a1214148484371a086140c823436da0921414849436195e23f021afd0990a06424a1acc5051f810d5e1bd9176869b140c80843498a1a0a6219ec50d20950ce69ab8f52866f423c7b343359afa14146cb432b8a063f12193c1e51e99078e6ec81e31bed0c8e6f285031bc50c66105868a862b0c546c085031b090c5628293288617313c2818c5285fb4c8c17e42eba0420baa183ce130a06385a17fd0610a06415a17ece9f0a063a6a17dd05b0a06414a17cc505225d0bae80085031ff90b8e0c786a885bb42ac6ed42db8a4e015a16bc5052159073e41382d7039e3daa16bc5090a1a3e6a166c5051ab10b2e2b992f884330ac4133414d843205320dec2db03790b1e26387aa846308c4a2340f789ea10ba025c04b01ed0b163178e9a855b120c511400185ea0002155c57b0ddd080e1ee820285530f0c298401f821e007a152d3431e810a869aa8fc8853b474c79f42998a0e416214ac5051ac10a4e2838fc485233e7c7b9428f94e23542143c5071f6909fe392949084fb1c0c86086910d4109ee1f7929083bf03ac06541dd9c3e0cec70840e9a53a4a0200fc0e9003e077c05583d3045207743969191081613a494e836e84f34044134c5051ff1007e00f80e984d202ac37f806580ee005200fc0ab04d2019413c80030aea0484132827b04fa09fc05e85d7003e0c7419f80fb0822293418782ff0e0652749a990cf03b203a490881d284ff02ac61781391d72141c10490d91c5109f6055806504f2099411781e1027509ee055826900ca09e4132800301b246441a283ef080a09ec12b81df01564a04676427b845e082ca4481e10e4238ac85c90b684f30994a4a827080cb09a40558065257101d604d844c80cb09a400180d90156048413d827900ca3a247009013181a106c09c933b00ea1afc80b86d31356007a032c27903be02ac3969191068a101490d928100ca0dba13dc0ab04f252548034279815609a40428ff8841f049c35c8116840f2bec503915483bb077413c820f02724364104820684f3142c7164269815e09a213bc0d91ffd09d6089812884e3141c834426d8a0e14348294269815609962838b24808315d4020425f8832106c75042598a0e414a12bc345046d092e28681d0847b141c285902283bf02ac0ef423b8a0e388211ccd6b046714146b9422f94b246e2116cd9b0a06365a114c50b0a1a411a113c5210c662294a28421f85ea1ee210dc50d1d2d08462868e0e841f142c61642078a163ada102c505213507fe286904083f7141c80841e98a0e07a20f9c50b211507a6285909c83cf141c2858da683bf141c6cb41dd8a1640520e8c50719a1073e28590548317141c821412f8a0a33ba055c0ab024a263c055400b8afa120429284eb06b6002c1f2826b229d04962be8525075102ae0c5812f036a049405586ab03970d0491d412f824a02ac097818b8156049464d417b9f26140c7c7412f9f1e14940ad9170824b14340c58487154e29cc092812f071e2444055817b29520d048a7845f0c71062e097852503161204275835b071e072c2869479163632120e5c18b039613aa0c5c0ab014904be097818b131e13ac03b81cb86ce2a920c5c0ab025e062c53983670365062e286852502b63c42097c0ab18822a9c5398487024a04ba0bdc1cf0315049603b84f0815704940558aa714e60dcc1b3817b03ba072c48881df1ea63db40e88e6083bf4d5c2de8d1283bb05ec09280ab14e60d9c55381cb07163d947aa85bd1cc5072e0bd8125015629cc1b38d49268205ee09280ab14e60d9c5538373039605ec488850d0346141c74d81d120a5072e09280ab14e60d9c55381cb0716050a0e5c125015605ee53983670a1a108a055c1250a4a02ac0bd81cb02ba3b6a0bdc1250a4a) (ReplayFast.packedGroup 6 0x383c74b904900c63062147d13d0dba4a3c6764133826643dc147922127da0df2148c25b1f0603ec12d81970522278405781cf00da0fbc5f48f6715023992148cf57032e278450a81fd015e0b8c148913d0dba2fa47b390c10035063e07d818f04d9016602c8f7a868f10843be91fc86834e8c61941eb839e384c74d8c1b00da026c1f781eb0125063e28685070356063c74d83f120b10ce628381c88027053c57d834700250cde28585071d8d0a9627485db06821892147ca43009d07be0f785a2844b032c11280c48177013c02480bb06a9072629d805881471074051405980b20dec07d828f0391071e292815d0015016616e80591a8d041e8a2914a80b30a3c0e38059020e0cdc29280ab00820a92083c1c7051e0b74083431b831a113216ec1c700b20a3c97d8336851f52540e3c1c701f6352a0e3c05901f6071c07d8f750a4a0fea0e4c1c91ec9022e2818f7880b301641bd80fb01163d9402c80fb03930dec347408b80b2022c07d837b1db9022e03b80ae80b3022c02c8d2e8117072402c808a839301640e4948b0029072607d80591db9041ea5f8d4880b301646a6828f01f6352c1a98c4280b3041c02c833907f2072419d83f2839302c41fc4059820e03ec02c8f751f063d5c6ef8f8d1ece0e8c12e83f517d23994984809b1f164b4c361864d03920f5c2088acd03fa261426c8f888393377c7ab80fb1eea1c7c343928b074e3e2202cc29107f24bd419c82dd04ba0e2c18d8411062e072422b8059150a0fd41eb93090e521b94284850503aa3e6c58a8f9c80b30e2c18d831708ae10445f280591ee24b4c1ab81f887f303ec0e34107820e0fe47ab8f8d1e8a4b2c73243f981f60fe4a4a8f551e864b2c731410781f6041ca4a8f74820f03ec08384f5257e0fee0ae8c96820f03ec1fc810706a60f2c875923b1eaa3ddc7318f7907de1d4412e93091efe1b0c32685cb03fa44f4371872507b211ac5a7921312ae2c0a083cc9707160cbca39831b020e0cc49c143f9a9163e02086c365292d00e62bd807700720ffc08694c908f207e41b4c36915550436216810d151d0ec603b848314f1049605e81ce81f703441fc812501f50b2602e8be8824b01dc092801481f7034407d83fb01f603441648f53010a3d62164c0d107f20b2404285091f261a7c7c142c981f603441fc800307620b248d285251ecd0ec607d8f6907f20ec47b88407041a3b6c6ed827d24fa0dcc5538f66880f03ec73043f981a203ec1fc86ed00ee25821fcc0d101f60fe41fdcf6d010a3e421fcc0d10dee03ec0688d491ed20fe473083f3192a0fec5f2840580ba053c23b846e87f7034407d801114be0fbc6e6806d88ee01b21fcc3f9010a3e5c7ac80851f2a097495b82178842085a1fccf531ee60ec47b8825d042e39821f9ce611ea63dcc9658f4087e310841db43eb94ea0fb2068c10101a10b960c690dc82030bd400240d185ca03ec35580d101f60404164935707d6106c0068f451a9a32640c68209159e01740e680e115f10fae0068e64859339847a98f4125963dcc0558f668203034407d83eb001a39942848f8913b6053c4f082c908ee2bec8aa831d14ee04045aa42c993b6278415b8221048a0b241a391e2848b276c122896c87d700347b343b986961892068c0d105cb03ec56a40d181f60b9476d8ee117b239240688a8085cb03ec1728f671f062fa47328a8107ea377a172c0fb05ca353c6a48d1b17422a041fa8d0a85cb0b945428bf31a262a041fa82dc876f097410b42e585e63da47a98be51cc2106c17280ab0a4a2a9c7a0837324fa46947b8820d04fa376a172cf691cc2106c7a983091ee6097496582171e823dc43618ddb076e0dcc1c7837f13ee49f44d990f304fa11ac6e681fd0ae604142e285d905c90ede6ed809b1ed6140c7b78093883611dc2eb806d07de297c5aa8721063a44948b3862501260f3c93d43b19ed210647b84393a50a5302086c33f145503ee07d810d1f0d0dde210839281f703ec0868f5681f703ec086832681f703ec0868f8281f703ec0868f45031a399420d8209089a42dc85c8a3d1bbd03ee07d810d086604347c240fb821a3e0c1d8810d05aa15d41848c9906ee0f442eb8237063a0cfc07d8411149a0c3c50e870303f24c1486790f506490536184814d0bae08dc19f80fb0822293450e806c86ef3e2c1e8837714b24714732437797d23e2c8cc836903f210641848255002a11fc6ef81651a9a03b4732843906ee031c04d94f712cd0ec60868527076210cc7c243b185de448c7c18f8d1f16097420c82171cc904361d8810d1f320ee41db840321d6327a1dcc3b7193e48ec18e90eb07de0ee47c8410d87d60ec41f8810d21d648ec19f895707e6353c1e58ee087e748ec18e90eb07de0ee65aa8367140a293420884191cde15cc2eb860925922d3a086c3b107720fac1f882d5170e326c5028ca518b20fcc08681fd18d244f420d922a87e731645c38c9b1946106402c8c6887e3100c1f190eb19010fae1f883eb193a072e87581cb08150fae1f883eb0a0648ec18e90eb07de3e4c5aa8e6c87e30ec41f88d51030632721f8c3b105aa0fac1b381cb030648ec875833f13c607e42728b4f098e0ab40c8899487d7140c650418386ce096c0c1830321d62d3c22e871087d30fbc87543e78e22041a02cc20d00b10f462748341078f))) (q (ReplayFast.packedGroup 6 0x5760f3815d0316141c2868d9707c636020c5c12d0a0e14346c085071b2e141c6cf8c4f247643ac18e83ef16aa34a20b6c50b02d9060e13b900482ff06444ca84e482db141c61a415d8a0e34ea096c12d1a9a04b40e481ba825b04b40a0414f8aee0fac9bd414d880643aa09bc1dd010a3832099c36709060ab44c68b4e825b04b4a4a850d1af904b60b6850d06a6108a07ec41d2589037e283850d183502ee00980df00ee04b407d801301be01dc05d821a81bf037c05d81010711037e05d80fb04b602bc56d40bb802602ec06f80650026022c05d821f01f6004c05780df04c902ee00980fd00ee02ec096c101002902ee04580fd0176004c2bd8527075102ee0458013025a02ec09b825d035e092c2838405026504de009812d069202ee0c180ba826714340e78c1b04520fbc70981e1254a2cd205dc5070a1602ec67d412d826603ea052c50b0a0e42ba045c0a50116142c88a408b8202004c1bd850b01f6022a052c0a5025a05747c4412d8026040409b857d0a4a12041ad838f025904de00980fd00ee0dec0808137047a0dec28390af215241e48568a6d042e3b1a09bc0fb1ef9029609b80a5140a004c132840323ba005209bc0a5140a004c1bd8f7513e603ea052c0a502670404193801282030a3c12d40a5814a0404009857705ea0b6a080c01301760dec0c7814281fb040400940bb85ea15dc02b840307a243ac16a871101fa0d5405d89c7099652a207ec3510602219a052c01306f60162009c0fd0a1a04cc052801325f6410c28380fc8267525405240ff83923d7207ec013014a4bec07e81c91f0d029607f80a5026604dc009933703d104de1478f828267029412281330dfd029607f8013014a04dc99b828f047a3d5a09bc0ff0026029409b933700061ee450a81fd02963df47318ddd145e1e2209bc013026e000c3dc93370a16141c0e78337215a0d7471d41378026000c3dc9337145204d450a81fd051e0f740e782d517d229640e98323026e2862052c0a5029e07ec009850b0a0e281481140a580b2029413880a500b209940528059029a142c0aec5072121053605280ff00b2004c001815d234a0b540a6415d8a0e3ad4714835d212502960098059014a14940ae8a050a0e142c67d40ff831605fc07f825b0a1a004c82080e703e5062e07f825b1f0505fe07f824504b61bfa07fc0ff04b60e220a7c0fb1ea903fe12d80ff027709c47ba40ff84b603fc057826481ff03ec0cb80130a4228a407f80af000a13ec09d86c328a218cc28885c302d21d6422a86cd039d04ee12d80150026096c07d800501fe28540fe819721ee098c1be846b1cca10e420d888102ce439a099c013140a07a2052ca05039d01b628290a0802704cc00980a500da06cc7ac833b1ed101b60528013036601b2052d4950149040e0e48f90814b040c00a8103002604cc14780a50489040e009806d0dfe01b40998013029e141c677406d8266004c122828f256500fe0e48f6c802704cc0098103010a2a8c0428eda8027040c00980fd0266021401f813b1ff2021407e817f20960e8c042825d1c1e3a5c60c81e103aa1b8c34492dd07de0fdc036904682ff0e8c04283a7209504ee16e8f6c807f004c01f809d06ae1dba01fc01302060e2c18b809d08ae473c95f84f514820e8421b803f079a11f493983552726031c13382830512168c0e74103a92a004a049c1c91f49004e0098103012604cc042818a826f106c0088a550ec5040e081801304e2024a081c1030026024c0fd8013026e097409d81e103aa1b743718145a18209fa09bc0130421040e00982210127004c7ba801300b23e3450a81fd032e3d5c64c913d0dba4494732841b0f7a02540708ddf01360b240234013852204cc08180930356021409b825d0a0e0a3c0428259058a085c285905720aa004c0f5409381260a440998145029e3bf491d831d21d60fbc2838b551d19053e91d90eb08ba04fc20541458266024c0818291028a50f40a5813f879648ec875845d12ae1c4409f949a828b097491d831d21d60fbc5aa8507247643ac22e83ef1b7e0784388872708d62d3a081c2910266021414c8291029e024c91d831d21d60fbc1488b550a0e3b2a049c09319160a42049c133052202140e8817f02660a440a2828f0a16061420d8a4d0a0e318c67d8103069e024c16a809b172906162838c7682ff04cc14783f1067a0a440bf8407030a10e41fc862907f5101e2838cf887f726dc0b9860512f631da1fcc419083a141c75443f18952473c324435d83c2083452c81d2867b0a442838cfe852304cc02c828f832e28548c783910a46013c05f89c50bfd091607d8f7684531b0c07f847706ba07da02cc0fb00b108862839094826702c4099421b8a0e3c0a0ffc5071c7d053e283907c8267096c0998f750a1a02bc819413384b60054099819713c204cc148825b03fe28a409a8a15032e43dc057833d01fe053a108c5071d6904ce099825b052207fe05781fe832b017493f41338266096c14880af067a084456d825d043607840ea86e30e4a297c1f7806d0451053e0fe814f1d1238046068ff908360c843b1414f83fa44f436e91250436106c04b918101c211ac112413384b604cc0ca829107e202bc0a789db03fa08843368245063a4a5c19e828f15b50fc605783f087e7026c4b843f1867a14341d3d0451ff2) (q (ReplayFast.packedGroup 6 0xc320e0c10701da052401c87430516086c12e8315231e11ac5a182fc820f00e40a481070fa60a3c10f410781da052401c8107038e070418a41c7825e06dc10d92cb05f507060998270836f04bc0bfce9d04963a8a097c12f21d5041e0a480390e860c548c78483043d03b617580ed00720d9c08380ed05d600e41b390eb026604bc0afc3690e5a05fa097c3ff02660d9c3888b4f13c60184a4f40ed82be0baa026c159133228448fa929680730dc402694c7007209940db8289292a08a40e3812f038100e6116837b04ca01340e3822906d22c6c0fc820904421a2c369801500ee00e423c80ed06be03148fe8b6f22750a2e4748296808305640ca804084b352ac3a882e8843f4c94484421b85b60cc20f7d327060d07461a88107820e0c0a0e6c523231e0e440cc855f0c8a12320e3c21f1d6907066168503185501461fb8051253d06de1858e2c80cf0c84033415183ee05dc0a84179a296453c1a194a8805f05641039182805305648c18999068a1cb48c8802f0051048e42188bf024621f20afc00b02b2460c1a28a1109b600920a4c00b0083056450891830082055c26d927e81e30214973406fa1a22662026c00b0083460c1458998801701bc5c5804d00de01040788b8d00162e42078c04d00de01045c68b9301e22e3c5c8815f16fd03c6177807d17321ee45cb818d17222e1455381cd17050136037804d17362dfc1ae8b90809b01bc020804d17360d6c96c8b90809b2e345c78b9b1726097403e874917320d5c5cb80e5009901be173814900de0104a4a81ef01e105260378041292a3332037c06f04b201bc0a4804102f207440db800b03820e3462541b7808201bc0a4817903a2071c29282ef01c60d941c3820b04364b8428186e319ba06dc677436599c233cc03e8d0483a30104037814902f2318400a835719d631cc8ee81e504120fbc99e4179999a321429282f30fa62a9c1b98cd51996333c0e881788617140c714414982920b9e0378259a21e33120a4c06f02920b9c185825d04b10c2e367818d1a02140c67c42e785ce013412ccd070a0633fa026c30b0722097436781870a46013440a8135065e31dc12c945c85cf33ac2818ce88437140c631414980de01041c1406f80de0524020949503df3124666899719090526020806f02920dec65c8cc9197a32fc62392d9030231b466180a3198d06061c5821a829f0ccc11b4149a92a3334078d2d905ce3362037c14f00de05240788cbc829301bc0a781811906332462e8cbb188e0f8c65f8c6d0292331c1c48377198505262b980e50bae08dc18e81090291060665e806f829e01bc0c08403225a453c00583c506dd060607883568213275c50e859c80df053c1b2857708062a54896914f00ee275c18e85a303de16740ec85d70a2a046c084818122c20b4c9548d411a3201bc69a4365829e0d5c1b28397074208843698725292233dc9658cf0874331fc1258c78872f03941c6918f071211ac6478c89169232321c6cc5500fa31321c4c52309ba0d8c8c7847d06fb52a44ab85d486cb3394625825d0d9e31c40c6832f19be04d4291839110290d5e66d8c6119ce31cc13fc209083609f413f8220829f053c0208ccd05e61dca1a6c0d92089053e0208cb900820d340a743558a4600021a6cc49199a321466c8483231e0b9e63792cb19a5053e0208ccb19b2333c12e8ccd029e1d24669852301ca06dc66b414f84ba1b8c89e81d5218a07f40ec8cd70ae60d5a097c20908360b9c1104041829e04bc1aa85090a4a4afc0208c52825f04bc8fd414f825e36f48fd835506f6053c1a68cf6829f0d3496c837b19e24b2c63a412f825e053c1b28b910fa62e121b2c14f025e0df465e8321002a31848e3841106ca31ca1bec7d316bd053e0a7835486cb08241a0414f825e053c5c58b9b16fe0d765c28483231e0d6e5c192cb172d053e0978dbd16be01dc24185090a0a0d6c4f583b1029e0dcc6838d05251a0974380435b8a4633fc67c92cb18ed0d562828ce8825f0d540974357a60a29bc96f43559b7a0d345c8832118c20f94639434d8b7a141463b433d86ca495a19dc483231d01362af80570ab62d74294804c80af0bd402b4331a0c6140c82c4211842202c2197c2090d750b0e16180cb0c861222191c08500190c5e2e580cb0bb62df2180c2991b0d0b7632086e085b7142447542d79ff24b647ff42d582ee046a164c50520e5006e1cb870700362fc2148c29115a10b16148903a855b142416b4299872e1efa14bd1a120990a462848503206d0a3e29286ca8513422c2819086850736bc03e8da084ef0c3c186841106e6134a114c22920d109c669f85031a7509961a69014839b0dcc0e6425b852e1b3a12cd18f08d619f412e850304b22d0c63d42599d5a4b2c83f867d19c1092e12e8748848b05641a2945e8453140c83642218d7e1b8c4e0421f8a063ada0f3c4e9078d05b60b68bec8387079c0e140a5814a446210dc32f0661085e1bd94be84230dec53541f380263d1a05dc0bb02b5022e045815a83d70dec19d40138026056a0f4c525008107760e48fa083a3082c3b041bb85ea148c02bc57b00ad06be733837b1cc5065e0e48e6a8323175c0e7415d8a0e142c71d415b82ba04b66a6815d268205746a4812d01f6148c0ad8c42831f0e34a54418b80ee00320a4c149229501ee383872900f5) (ReplayFast.packedGroup 6 0x1c0c38386d3219e43f411082830e920c7c12e8ed681c7006c00582f3043601f401d801b001605240bf818302a606dc071903d207240fc17240e38036055c02080e3039607340b58318839b073475186851d390736105822108421a4c0ba8c330dba44f470d41cb83963a820dbc391033200ac0e6417fa1d60da44ab83cb00f2003201dc01b001603940a481d105e602f429282cb0232060c01d820702fd00ee00d800b01ca05240e882f3017a1494165811902a6060c167803b02ff006c00580e503a20bcc05e852505960464345820902fd01f60a4800b05e6006c0a6807d1e1a01dc564407d80fa006c0058355029205340c182f3024206dc13081f5043714944b741f58d9e09746c441b78036002c1aa8149029a054c16981b70fa6120427581b52616438c2ef840106e6151c20884570622147c383813521fa52ec78c41b78036002c0a4815700820d540a680e3036e088434981cb00b638541e18e1a83974194965905c80fb006c0058355029205340c181d100fa0b2c08c81cb0d16082469041cb8036002c1aa81490d1608240db4183839607d40c18d6d1ad6052400590eb24760fbc18e8d790e7a35c20c1c1f50036052400581831fee298c1b481f907963bf20c1c14900160bcc00d821b0bce149414781831ff6400c0c687bf21fa2a5c742421b8436087c7fd8fff200a028e80180a31d09087e0a4800b003643ac91d8a6306d20fbc18e81f907963c2439e8f0084370524005801b02ae148c3a180411bfa3fec60490030f7e106474286950e9507d600d800b05e6039405e81d10a4a0b2c08c81f50292002c6b5820786ce48ec00e803683eb006c00580e50292074417980bd0a4a0b2c08c815305a607b42eb8573040600bc1678157007637f47ff8c09031a3a14054809b12ca05944b4403b86ce43ac531836900761c444ab94bd22dd072e00d800b029205340c58efa838336ac3a9825a820f041c0bb92ed02a1036e1298e3280fb01f406d40f59ffa021480c40db8a4a15cc3e9848109d603d45b1930b058e0b7c1d9860b01b6180207ac4810555038e60f8bc92596307206dc61b0b2a446c2e4407d89020aac0da407ba5b23a7202bc36306f9005e2b985d908021672005c00b1c52038ca4a800b1c52038c177801b0292054c0058e1d1c02015c713807d1c5e02f402f80170a4d017e2eb857305de054c06c8641059652e426c85c503b20fbc2df4017803603d409a81d08017005c1bd83a305e2006c005805f04f20e9460c904104163a5c03d809b083a0c6c1a6407ba08230648258e97227a1074915400b802e017c0059017074a4122005c017003609e42eb85730016054c1bd807b0efe072c31b81d10852171496f81fd02321a2a03dc01700360bc459e800b04f2054c2b985d70406149c165864109b217140fe82b90d16046457d8313009e0cd2005c0170746002a02fd495002f017c834807b01b6017c803801720de082c0a4801b02ae0484833906f1d4a10e411194c7015210741f98c2081b7017c834805700f71414819405f8036055c00b812100be0c9c03d820b01b607046be84390446010405481f4838301ec02f83270a0a07020fad04104be3a5c1f98c1881b7017c193807b029201f4a638eb31852016c349822080f7005c193908d00be0db413f8eb880bf005c0a49011202e017c80785051ff201ec06d94c71819036e34a805b1d11017e808826900af006c0328a94802f015c00d805f005e3084835906903a204d499d86bf0a0a19e48198237063a005c7524057803605240a9805f03a204d402b80db01eb006c2eb81cb01ea0c74a55862481b7017c00d814903a2036c02b82790ae6054c2eb820305a60b2c293811903da0ea434581fd0b8a0b04161801480af017c0a4805703ea149a101c2b724a507d600d81d1026a054c16785d701ea0c748b386250c720f3c01a80d522dd07b62b989cd0791036e00d814900be074409a81530ae6036c11b831d0a4e03d62eb85730c6e072c58085c480bf006c2b9814900be401c0ab81530bae0b4c32085c50b8607f415782b708223a9407a90710f72039c4f982ed2066419c235820307ea439c0b3887c81eb006c0ab9007227a1b746c59125008230cc610405f803605242b9815702a6175c16986410b8a170c0fe82af056e104402f80f50a420bb4113855f03520dcc57d813515c503d639086dd0822006c0fe82cb03b203d40e9827881eb03d4a5c83ef03a60f5c80741d1840e046a0e5c63709b1054e0ab817705aa047c0a98804838f07f419241598ae6175c0ac94b8834301741cc81a08383421c0bcc3f50da105661928956820f05540f640ed82b226641a2929b0489038e2828e0e807305e44bb401b81da041c00d82f7074a0a4200dc0390382149408382f701da0524179831501c60134156801b05161f4c99241c1820e03b401c81c1064623a20e0c2f705b60c5412e874905f20cec9924107829200e40e08107051e149418a92bf0589041e08381c101da052401c81cb03a24b6416241c1807203b40a482f3020e0704292828f05160a6407182fe8383041c0768149007207040e381d1843609743a482fa838f0d9c91d81c709ba1c0c38386d309ea074486790fd04422d3c18f800d043e293420881f51da6140c76441f583ea4b2210fc6610a06394a0e3c3672476137418e81d10776)))) (q (q (ReplayFast.packedGroup 6 0xbd407a800305e6033c02e8038819f0bd407a80cf28d60862061c2f501ea0bcc061811d28d6086400a80cf85ea03d40cf80cf033601a40df927e819f0bd400184fb05e20adc32082bd062e080a061c2f501ea000c179805d0242030c01cc0390282034407580cf00910346068819c82830ac43ba826680730bd400182f30326066401c81f7025f035c91992948187048417a80f5000613ec178801f025e03ec3198193033207dc131821d01ae0414061412f85e20bcc7ba412185e60052084c24304824a5a078c249048e4a5a031c28d252900a615b82b9008d00766ae8063052a3564090814701e23584283812d005204bc6b385730bae03940e88237059600740848a1b006e3112097c063052a35646ad812f1abe46641b38c4480c7355c0908147052a35640788d69025e357c96c8d631a1a51cc5d1814f1ace018c68e40f1988a0a3c0784029805205020a3c1c3001600f46b24141853604b2097c12f00ee34c2097c00d1ab904862818d60823b002c00f812c820304040ad411b8492093408e40ab801602aa08ccfe5010a3f1a086c40d01fd042e46187dd0112209207fc439236624e448c40f5828e004a078c2cd1ac102960058209025a09d40e94075a92a00fa025c33300ea51cc1c0833300ea03c402594390075012e1998075001602940258507216103c619981ff00eb002c03a83750259029600580a481df3bd42818ef081c739d4a4a94c280130024058c05d0162433406ec047099e0e6c27483bf243502c6068805d033a0b3c15e817d009249ac1cf4009801a02c402e807901ba4334023838f06fe02cc94a926d235a002206ec05d01a2067416782d101d605f40ca8049073e0cf49ae838f001300244c540d185c206fc0ca40b180ba03541c981bd033a0b3c94140a39802140c601409f8a16141c7f5409d8a0e3f4a049c38b25b22b9c3038c1c8077024c28680930346525401d4093801603fc005803b25b23d5a03ec12d06f63e443fd8f6880eb002c049407380160772036c00b0d1d00ee01d850d0076002c9ab403b801600ec0c4812c80c3002c0a0812c807700ec030806d035501860fd803b80163d4c7aa80fb00c200ea036c507198248ec875823d1e060cfc033c3cb12ad018633e8c928077002c7ab403989220684244402b801605ea00dc12f00ee463c1c88a8d07c211d41b18038802f03447b2400b8076005c005801b03d6003200dc01b0016052400b802b06a600ec0f492d9024209840fa402b8076002c00b949504224bec04e841100c2082c015818d2692005c9318e1b1d4601d460f402b8076005c0058149292a006c97d821125b20e2c184815320be097436781b9030e00aa030c01700164bec0a48211292a006c01792d9039500ee0058017029200ec1a982388077006c0058149002e00bc1bd949504224bec16b900501463fea017d26325b20dec0a982d30ae6175c0e8820301ba053ca3882cb023200bc51d865126a6477c204402f86f602c402780eb00f1005e030806d005e005c01d800b00ce14940398b7880cf005c030806d005e00ec5bc800b00e6148c0334073801614146cf82991b5101b600d800b05e6086c030802f0076002c00d835500cf14140e04061805e08cc01d402f807600bc030806726a2002c2de82c880cf00ec00b802f00160bcc00d806d01b214940308067031a05240a982d3021a15c4090822308721d2412a807300fa0a6443c407d9cb23b0407580850f2901ce00d814902a6002c2de807316b1019e00582f300ce03c45644073842610844df897f13fa0afc29e8a0080db00ec00581490036054c01781b700c2005c039807d031a1b3c12e806d1d6101ce0a4800b0036054c0db80730e9209740368ed71b8e05e4761406d801616f4036407380ce3b3c6e081791d79019e00585bd040901860178061007500be00b803b05ee006c0a4815305a6002c2bb8355005e019c0da848109d6177c200930b21c6151c2d0837304d6104428f8135023201cc18c8f2114fa06c48b940739e123bf404f8ae280cf052400d800b00760bdc00b802f00e6042c0718066805f055c02083550aee054c2418077005e4dec1f6811f0802166421d84e30771038e0ed874880cf006c005814902ae01041aa81530242019c4bc85051d89019e01785b11e7639546e9806717b901ce00b803b2012006c0ab804100e6046c09a8505181e40945778e8c80e7006c005814906aa054c0178f091e0a39341e18f0a805f120c0758077018a4dec5b784010769005e01d82f7003605240a982d3059e002c17980e5017a00bc0e885250596046400b8a3b0ca24d4c8b7818b081211740f3401780e6005a03ec00b05e641d40428ac880e7006c005803b01ca0bcc05e85250596074408c868b041200340428e38802f006c005814902a600ec17b80e5005e0bcc05e852505a60b2c0f681d10232005c030c00b05e60bdc28280f51591005e17980bd0a4a175c07282cf00e649c403086250696188c00b4073890601dc0ef403b8306002c03e803b01c601cc07785251af6002c6c382991afd03be01d818300fa038c0398d7b001604840fa82611afe148c1804073803605240a982d3001651b41b3874306d22c24039803702d603bc6c98d910d0a3652077c1490036002c1b390eb02be054c1b48957297a133423e80ef24760c74a36874304ee) (q (ReplayFast.packedGroup 6 0x8e1b083d302ae0c246f783691cee0104054841b17fa026c01480230ae6175c11b82a5063a07e40e38340805339dc7d88fe10446009621c914880473ec465680231fba017c1ac40239bde3ec40268fdf17fa07940288e768013001417982f501ea0024005802302aa046c94b8d5c8047002400582f501ea007417a80f50012002c012800305e600b40cc82bd0562030c01184c1286d008e17882f501ea00240058023127210e498e805d004a00a4461802d057a209404487dd0332030c1798043073500b602e802500520bc417a80f50012002c01189390872001c8668881006a14ec06e4023804a008c02e802d008e03ac067402d804601740128029001213ec0cc82bf018600b42e5403791ce3f0a019c5051fa50096004800b05ea03d4177810702ee0544012803328d610348d9887d11ae05844304033801205dc0a88063023d00b61358592804b00240bb8a0b02a1008e17982f501ea00240058d5c8013002417a80f5003a02c401190cd03320174024802505ea03d427d82f1028e0874082863300722c1a012c023016214ec00482f501ea0bbc1788007004a017486694c50872088c49c890d11861ec41d780550cf644a401689370a9a247c496402d854e4434106829c804b002417a80f50039008e1798015005a02c400482f500060bbc17884f705e6008c035806900ba0aa41ce8aaf02d213042668409004a0b44050803309f617742e140338bce0bd407a82f1014e088c49c85e1118624a449b89191262112c118402585ea03d400184fb05e208942e594c5015a24e40854023804600b4058853b00120bd407a84fb05e2001c012804701d600cc10e8035020a18cc091403585ea0bc421c89390f62230c0d6805305461b5c33d403385ea0bbc022929d0811009601680b100120bd400182f3004a0b3c16882d303e200cc15a863b05b900ce17882f3155e0bd407a800305de13ec27b855907820e744e281690982102411285cb01a1009601680b1004a0b8416c817d05e20bcc55784f7006e0ef41d980ff0ab1009601680b100060bbc17884f705e600941ce89c5098213341b580a1019615649348262804b0ef41df8024804700b4058800305e213dc1798023006600d406589c5011e2abc55e921a811f000c01180350192035c05884f7005a032c4e2803300120e1407581f9253a2bac01b804503ee071493f404585ea03d4078812f028e023a01ac023006600b405882ef05e600d41c28047016e46da01ac4c1004600cc1788621157a00960d380248067000c17882f300d60174154839d0982032a011c00905ea03d4179802300ba3572011c02d016200cc17884f705e6011c557803501ae011401b80b50ab20ad450f80250046093427640b5a4d205f2022c2f305de49aa01ac003008a0312019c4f705520acc06080b50f3e00cc01a88850fde0a1424c826701fe156444485fb167e0a0444740ff85de0bcc295404585e200d40238620805b0bd407a802d05e20bcc15e82a9008a133c8fb93b9073900b617a80f500060bc4179802d00d601a402e819b073a0ac426080cb002900b605882f501ea000c17782f3024200b427183990982032c15891f706d600da016c2f105e600b455e839d004a0ef40d3402d816215540048385032606643db802d03ee03c494e82f501ea13ec09781090b8a023a068c141011d02c617882f301a2069417782f501ea02c206ec2f105e6069402e80dc81a3002417a80f5003a030e17a80f500ba433402482bd01a1029e17a82ef05e20432047c2f505de13ec17885a101fd008607d8f42801313ec00482d10186051c08e85dd014e023c01085c3284e047400182f301420052010c0090186051c05382430482009c18e802100d6177411f81fd023a0b6427b84110ce6115c0a4814f0a31029e2ee84fb0b8e0c943ac80a70f05053e360818702d22772047c4fb011d052630c81a905ea0bbc178927325be187c05c88ad114622c445485e92109051e17a84fb05e204bc08485c7064a10d43a88676825f093c128929681870bd407a82f10872088c09780c3025e0bd407a822305de3a6417a82f108720bbc0a3412f85de4f5417a80f504460bc421c814f05ea0bbc58f400985ea03d417782f1001210e4111812f02922c7c178814f85e641bc177841b11860824209414985de4f52097c2f5001203d411182f108720bbc061812f028f051ca688e62828f0bbc20c88c30416470a097c2f505de3a62061c2f505de0bc410988c3084210747f4402d85de0bcc1b587e480130bd407a82ef09f60bc40618121005a04b402e90cd008e03ac10e8105024618cc004412385ea03d410e8003024604ba016c12101860bd407a800309f60bc400f802d00ba433402380eb043a048c082812f825e27dc1c282ef05e607dc0ca81c506d60e7a016c01f02420bd407a800309f60bcc016821d05760abc15c80cb091212fc2e182ef032100b600f812105ea000c27d82f112c600b4050812385ea13ec1798489284e12fc2e5402d85ea13ec1788963003e0484061800305de0bcc16782c3056a17142e5845929562df40628409028200b437381470246175c0a4414783e2007c17a82ef0a22175c30f814702934a1c51981730076082442a4147913e23e4491891b0a5a38120a0d21b0a2a49fa067c2f509f60bc402e94c1008e00a458381048073) (ReplayFast.packedGroup 6 0x400a802b1696021401b8f6f025a082420d827d06220dcc1f2831d07a601e401a8309003604ac0948187026a013c57d80b3044610e4046808113050136015801500020f94104841b04fa0c441d5803508920214079804d0dba1b8c196912521721c9438487bd02560f6c50784b12715010601b802b000208240058015010a010407986dd0eba0134285850700a201541d18c1a80ab141c00f8037002a021482c92d90a0e00dc0158015010a00041369055183603f437c905680a3002c01b814300810136015800104125232020c015010a3d9403a92d91ecd00de0158015006e000402083e5292a082402680f303c2141c86c86e3026a04e43448073184501360158015006e000402083e5292a002c096804d17ce0d148c880e9192d0136005949500b200ac00a8037000201041f282090006026c4c28f7d01b23e040268a2f01ca3dd2026c02b0002082461991250dba44f2020c037002a0004015820900160214020841b006a01fc18790c90e06124c34890cf14a61ef404a81d303ae0a7c11a8591022609bc1fe8ab502790106a4a800b00a900de00a83d3000201e4a4a802b0412002c18e914f06060fbc01a803706c601340e980b912ae11f402080f3047501360058015063a453c1f78035292a00dc371872507b211ac020823b0016525418e8037002a00ac8a783ef0dc61c941ec846b008200041eb8415271a1b6c35b80350d1202140f08993010e0ca424c870b220e4a6408b814b0a0e04d457d907a808304b48c78058806f00048a783ef006a52540158209001638747ba80f303c21b8c4c98689184241dc03940358056000410480150836297c87987210e520dcc89290b90dca025c095920b014900ae01d801b050e006c015803501da2fda01ac01b005652540268015000200446538a5f07de43ac016402b802a0f4c01d806b00c5006e0448015806a00ec01a800b005601dc01b8dc9006a007c01b802b00ee000400a8dd7259614349898d090036373a01bc08f006a00ac032800b00ee3b6c28292ac806b01040158035010600da020c02b0082014403b80ee808300ac0208077263d010601580771dd500de1bd8037008201640808f74808300f401bc07706f63bb201ac0350056043c05d807706f650f201ac02b00ee023c6e5402b806a00ac7ac807d1c0500ae015803500f205c4957402b80fa00d401b8a8500563da201bc03500d637c403e81f2803315cc00c403580d6002c01b803d00823f947f1803500f200b4657813f0039010601e8041195d00ae047805b00ca00aa02dc0010412002c04780650206039c7cb825d03ae1b743ae90b92182016c5f594731eee04a409a8345068e2bec7ca405b811e002c0e4805f0002026c10481d70dba449404880e10016040c0968663030e05d4208804f013e016c7ca409f800613642a880bc80cb002c1bd8059025a006c032408f80fa023c050809f00a2000410490d9027204d40f0810f03a61b8c344807302d9027e028837b0296014408780bb013d028603b8aa4811b000410481d305c61b74210808c811f01f40d58051047901f6088807d011d022ea4a85730bae022a047c10f00260eb2045c32504b2171a03ec1b30002082486c8139026a07840e986e30a0e1a246188073868a464413d802680a70214149403996ee444c232914e80532ae48994001805200040324029807200a400580010a0e399201cc0011d6900a60008e77011e00f40534001805201f400085230d9631da014c02900a601f400085230d9600e40058c6a8073140c000807d0a0e04b47368a8d231e006c03c847d00ad000603e808b0002028428180a900fa022c00080a10072141c03940a98052014a050cec51d8e142c0e4800b007a39ea045c06b005201f4045800b1cf2038c740919906ce31aa045c08b00fa00a40508e691cf63b2475d8dbf03c250e41178bcf28e63aa2050c507032d022e7478e8d00d639c4005833880530284045807d00520dec00081bb0152016201ac503006900a604580a1014e01f4a4a803d1cea39e473d8c6b0d960d9c27a8a4d0822140c0148038815300f41bc40a780263972050c08b021e023c1bd85071cf602ec754408f821e004c238408b80fa02ac0458507011e3b1419b8ecb1b7e3a3412b8bcf0272097499d90db1669023e04580e5066d022e00581c91cd603941ef408987a601aa03ec089011601f404280e3001614340d7407d80fa022e044808b1d2a0dec035408b81120214045821726a1022e745837b1d0d0226041808900fb01f47394089810614342828e69001639ea041c03d017501f6005894880d700f400940298052054a034c5031fa5018e7d980851f59017e03e8f7680bb140c6f94051864e0006896800107c605340288403069e457422b94a9099646440988c4080a3100c4e3914b00a201949ba405584763772029c03d011501461a88000809b00ec7d74049808a142419540478a06011601c82a0808703345b791ef010500e601c8fef196601063a1802c80730a8401ac035005a0a3c659403580723f9c1508035005900e60168039003a0f4c29d8e7f054206047ea82a50d4a0c7465983e916a900e67f88ff31cfe10741db8fb8806b32cc0998ef4805b32b41b0802d00473f741ca8d5d292a3f3c0118014805b3f7c2818fdc8047008c06a8fda8053175c2e382bb09b1))) (q (ReplayFast.packedGroup 6 0x3c12e800721ba06341058025027200340498003218a1b7c3bb936d0dca1b8c28387bf0032148c5b3400d800200540028013001e097400390c50dbe1ddc9b686e30416009409c80090a0e30a4534801f0032000a003c00b001a001c824400d8002002c00685070a16415c79b801d215900260008507000e0024668400f8002141c00b8e3f0002005c00585070a1a004400790b08023005c0038010801f00540008013002e50e41c0400b800e0004007800b00120004286800d801a001c666400b8002004c00580210a0e197400a80130412009400d4021830a000200dc01719fd002e00a80130002143400d8023027200840f090d903fa002c0ea816702ca083a010c017000e386a00dc0150002004c00d800304ba009c104832f227a04e436e86e3028a0082013c0150002004c0118139004a07f412e850b00162cd401480271b8500a600a800104ba07540ec8b3503de00542b9825d0bae2cc401585c50c1a1c8c31387770be1002e00980010016008c09c86dd0dc61b6c85c87250d6e26e40b1811703b200a40e7802b8ae6175c9828a450b8d00a6014802786d2009a014c015000207840ae4027802e0562012c0150062004a011c0070043037c000401b8036000400a801304ba143401081e1022604541978023031a1a0c99d402380021434a4a807b1c1d008600a80130002141c12e81d50dba1b6c85c86b7003e049c0b18116803f525400080130272306a00dc001002e0d24009804b002f004c00f8000802b00ec009c0170025002e0878001800e000401e80010016004e006802c80030014000801314b5000600286ab003600ec7b380ab1ee6097417980210006000400a852308d62d240928f7080434b6401f401b801a423a007c0050365000e00d8005001e000c009809c8037003c00d813a801f002c003803d001d000e0028002803b43ac1b480668037002c030801b00da3d9402c867d192d006e283850d000e40da00cc4190da61c948d1831129120f6c22483ab095a124c387401780d6001617a8004802b04b48c780fa8023002466c400f80663efa000c001002d0036000800c800b0004002400980020022003c001015d000e0098f42800300640038027292a003c00d801507a60004001919107de004400e8a5f0e42430401280d9004201e493e850706e632c45538022804b0054000802b004e46441f7801d14be1ca4372841b00220d14007801b07a601e435281e302de10fc22f846108aa4cfc4dd81d513ce257c10085d3016602fc3b3898113ca441c24c827301a500760088027292a003c00d80351e8500460768026800f009ca4a800f003600bc00880071e8603b45fd40078036003c0038045008200bc013802b002a0f4c000841b00320d148c880ed0d4a3d240f1816f0c3a115430789e88033003c00d8011000e028a008c01b001e001c02280150002006420d801115b2017200cc01b001e001c0228027292a01a2003c027292a003c00d802b002a0f4c0008029000e00dc0ab8039003a37b404d8019044624e40128fd68033000404d801507a6009c0ab8079292a006c00c808b08220964a558305099607f410e8c33055e1a3406386750d0e010ca34401d802a0f4c0008027005201e4003800f0036004452f83ef005a0f548a585d500ae0f9c00e4037805e009ca4a800f003600540008f430042004401b4029805e009c007801b005204b45f0834501f23242014c00f003600b4007801b004e52540ab824517f600a45c440418036009ca4a800f1fb200b40148cb6806f000400a841b004e003c00d8a5f07b60fbc016846b229617540c78a98806b006c0139495001e0272017c027292a003c00d809d0036003c01680290a0e32c2014c027002a0f5400040278036003c00a805300360054042800f1f82006c007801507a6009c18480290042000420d8119005602140178fcd076e09747e5803514be1ca400886e500de2fe201ac00f003600541e983ef297246ca017c01b001e1a7c0244027801e0054042801b1f82003c00a8085003608ac00d800f002a021401a8fcb1f7e32a40178026806b003c00a8085003600d47e683d3005204640158001083a0eda01ac01b001e005404280350d3e009a01ac01b001e00540428fc08053003c00a8085003600a47df92d91f8100a600a80850036003c0158001083600a408780351f9a00dc8c0845308d6463c00e4037806e00a4184801507a6006c01580850002000c0fe8215167a15cc2eb8019064a1d4407b40378036003c0244035802a021400d800f1bd600ac00080030f72036410a8789008900a600a80850036003c1154027808e3f12007c037006a009c01b8035001600540428ddb006e00d4007802b002a0f4c09b802b0052000410480150a16007c35e90cf03a607643a68035006e02141e98e1b1c2e03f40388e18805300dc01a802b00020824095818d004f003c0158015010a0f4c09b80db25b2383a007c02b000208240058015010a00a40958129001e1b8c0e981131bb5003e09a81870002005420d802b041202143698693061e49f43de8095063a0dcc0708099001e013c0138ba68053000400a841b0056082404286bf0d7a1b4c3498725219e0c3c93e8a530f7a297c1ed81d308920eac25884930b2200a201ac02b0002082400a8041083600d435f90b90d4d00d60058041009a) (q (ReplayFast.packedGroup 1 0x54005800f0a0e000c0028025041636a2002c0010026000c00485072451000e00a800100260014004800f0a0e001c1058025027230c400a80010026) (ReplayFast.packedGroup 0 0x428680010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41527 : (runProg 6 (evenMask 217) (s41527,get4 s41527 0) p41527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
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
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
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
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h67 h74 h75 h85 h89 h110 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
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
  have good : Claims4 f s41527 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4174,(R Z7694 u89 89),(R u65 Z31 65)⟩,⟨Z1363,Z5697,Z1363,Z1363⟩,⟨Z2165,(R Z6813 u118 118),Z2165,Z2165⟩,⟨Z3152,(R (R (R Z7240 u37 37) u74 74) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z478,Z4400,Z7792,Z478⟩,⟨(R u32 Z1535 32),(R (R Z6042 u6 6) u13 13),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,(R (R Z6932 u6 6) u13 13),Z2338,Z2338⟩,⟨Z3395,(R Z7330 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),(R Z6420 u37 37),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7031 u6 6),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3644,(R (R Z7437 u13 13) u89 89),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5121,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2009,(R (R Z6714 u6 6) u74 74),Z2009,Z2009⟩,⟨(R u50 Z2957 50),(R (R Z7132 u7 7) u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3877,Z7538,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4228,(R (R Z7723 u89 89) u118 118),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5743,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2209,(R Z6848 u37 37),Z2209,Z2209⟩,⟨(R Z3207 u110 110),(R (R Z7260 u74 74) u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z588,Z4446,(R Z7826 u118 118),Z588⟩,⟨(R u32 Z1576 32),(R Z6118 u7 7),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z6956 u6 6),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,(R Z7360 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨Z1822,(R Z6528 u89 89),Z1822,Z1822⟩,⟨(R u113 Z2718 113),(R (R Z7058 u7 7) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3699,(R Z7459 u13 13),Z3699,Z3699⟩⟩,⟨⟨(R Z1198 u85 85),Z5330,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2027,(R Z6734 u7 7),Z2027,Z2027⟩,⟨(R Z2996 u114 114),(R Z7154 u7 7),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3998,Z7561,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z335,Z4286,(R Z7741 u37 37),Z335⟩,⟨(R u96 Z1444 96),Z5830,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z6886 u6 6) u7 7) u13 13),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3255,(R Z7287 u74 74),Z3255,Z3255⟩⟩,⟨⟨Z660,Z4490,Z660,Z660⟩,⟨(R u96 Z1608 96),(R Z6223 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6987 u6 6) u89 89) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3506,(R Z7381 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z1011 u52 52),Z4714,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1858 116),(R Z6582 u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2797,(R (R Z7080 u7 7) u13 13),Z2797,Z2797⟩,⟨Z3762,Z7491,Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1235 96),Z5529,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),(R Z6761 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,(R (R Z7184 u74 74) u75 75),Z3044,Z3044⟩,⟨Z4058,(R Z7589 u37 37),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z383,Z4344,Z7766,Z383⟩,⟨Z1502,Z5872,Z1502,Z1502⟩,⟨(R u112 Z2281 112),(R (R (R Z6909 u6 6) u37 37) u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7310 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨(R u96 Z1652 96),(R Z6292 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7006 u6 6),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3559,(R Z7404 u13 13),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1044 21),Z4930,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1950 u6 6),Z6644,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2840,(R (R Z7102 u7 7) u118 118),Z2840,Z2840⟩,⟨Z3855,(R Z7520 u89 89),Z3855,Z3855⟩⟩,⟨⟨Z1315,Z5607,Z1315,Z1315⟩,⟨Z2116,Z6793,Z2116,Z2116⟩,⟨(R u116 Z3093 116),(R Z7208 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z4106,(R Z7610 u37 37),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4190,(R (R Z7700 u89 89) u118 118),Z158⟩,⟨Z1374,Z5707,Z1374,Z1374⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6829 u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3156,(R (R Z7245 u74 74) u89 89),Z3156,Z3156⟩⟩,⟨⟨Z518,Z4408,(R Z7799 u37 37),Z518⟩,⟨(R u96 Z1549 96),(R (R Z6070 u6 6) u37 37),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2342 u110 110),(R (R Z6939 u6 6) u13 13),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3418,(R (R (R Z7345 u37 37) u75 75) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4622,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z6448,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R (R Z7038 u7 7) u13 13) u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3652,(R (R Z7442 u13 13) u89 89),Z3652,Z3652⟩⟩,⟨⟨(R u21 Z1149 21),Z5163,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2015,(R Z6718 u6 6),Z2015,Z2015⟩,⟨(R u50 Z2961 50),(R Z7136 u7 7),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3881,(R Z7543 u37 37),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4238,(R Z7727 u89 89),(R Z192 u67 67)⟩,⟨Z1413,Z5749,Z1413,Z1413⟩,⟨Z2223,(R Z6856 u37 37),Z2223,Z2223⟩,⟨Z3222,(R (R (R Z7267 u37 37) u74 74) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4460,(R Z7843 u118 118),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1580 32),(R (R Z6138 u7 7) u37 37),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R Z6961 u6 6),Z2401,Z2401⟩,⟨Z3456,(R (R Z7365 u75 75) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4676,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1842 u52 52),(R Z6540 u37 37),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u50 Z2745 50),(R (R (R Z7063 u7 7) u75 75) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3706,(R (R Z7464 u13 13) u37 37),Z3706,Z3706⟩⟩,⟨⟨(R u32 Z1203 32),Z5441,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R Z6739 u7 7),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3005,(R (R Z7165 u7 7) u118 118),Z3005,Z3005⟩,⟨Z4014,Z7565,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4298,(R Z7746 u37 37),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5849,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2253 48),(R (R Z6891 u6 6) u7 7),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3259,(R (R Z7293 u13 13) u75 75),Z3259,Z3259⟩⟩,⟨⟨(R Z669 u69 69),Z4502,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1631 32),(R Z6258 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R (R Z6991 u6 6) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3514,(R (R Z7390 u75 75) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u116 Z1019 116),Z4726,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1864 116),Z6592,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2816,(R Z7085 u7 7),Z2816,Z2816⟩,⟨Z3820,(R Z7496 u118 118),Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1242 96),Z5540,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),(R Z6769 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),(R (R Z7188 u13 13) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4068,Z7594,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z391,Z4358,(R (R Z7771 u37 37) u118 118),Z391⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5997 u37 37),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2292,(R (R Z6918 u6 6) u75 75),Z2292,Z2292⟩,⟨Z3331,(R (R Z7315 u75 75) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R Z749 u7 7),Z4558,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1656 96),(R Z6322 u13 13),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7011 u6 6) u37 37) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R (R Z7412 u13 13) u89 89),Z3566,Z3566⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4968,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1963,(R Z6676 u118 118),Z1963,Z1963⟩,⟨(R Z2866 u52 52),(R Z7106 u7 7),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3860,Z7524,Z3860,Z3860⟩⟩,⟨⟨Z1329,Z5641,Z1329,Z1329⟩,⟨Z2133,(R Z6798 u37 37),Z2133,Z2133⟩,⟨Z3108,(R (R Z7216 u74 74) u89 89),Z3108,Z3108⟩,⟨Z4126,Z7616,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4206,(R (R (R Z7707 u37 37) u89 89) u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z1378,Z5727,Z1378,Z1378⟩,⟨Z2189,(R Z6835 u89 89),Z2189,Z2189⟩,⟨Z3167,(R Z7250 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4418,(R (R Z7809 u37 37) u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6084 u6 6) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2346 u110 110),(R Z6946 u6 6),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,(R (R Z7350 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z894,Z4638,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6502 u37 37) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2672 116),(R (R (R Z7045 u7 7) u37 37) u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3660,(R Z7446 u13 13),Z3660,Z3660⟩⟩,⟨⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z2019,(R (R Z6723 u6 6) u37 37),Z2019,Z2019⟩,⟨(R u50 Z2966 50),(R Z7141 u7 7),(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z3886,Z7548,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z293,Z4254,(R Z7732 u89 89),Z293⟩,⟨(R u32 Z1420 32),Z5788,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R Z6864 u118 118),Z2232,Z2232⟩,⟨Z3236,(R (R Z7273 u74 74) u118 118),Z3236,Z3236⟩⟩,⟨⟨(R Z617 u74 74),Z4468,(R Z7848 u118 118),(R Z617 u74 74)⟩,⟨(R u96 Z1600 96),(R Z6158 u7 7),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R (R Z6966 u6 6) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,(R Z7369 u75 75),Z3464,Z3464⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4684,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1846,Z6556,Z1846,Z1846⟩,⟨Z2750,(R (R Z7069 u7 7) u13 13),Z2750,Z2750⟩,⟨Z3733,(R (R Z7469 u13 13) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1212 32),Z5462,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),(R Z6745 u7 7),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7169 u7 7),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4028,(R (R Z7580 u37 37) u89 89),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z353,Z4318,Z7752,Z353⟩,⟨(R u96 Z1458 96),Z5859,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),(R (R Z6897 u6 6) u7 7),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R (R (R Z7299 u13 13) u37 37) u75 75),Z3264,Z3264⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z4518,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨(R u96 Z1644 96),(R (R Z6274 u75 75) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R (R Z6996 u6 6) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3524,(R Z7394 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z1027,Z4737,Z1027,Z1027⟩,⟨Z1905,(R (R Z6612 u37 37) u118 118),Z1905,Z1905⟩,⟨Z2827,(R (R Z7090 u7 7) u118 118),Z2827,Z2827⟩,⟨Z3827,Z7500,Z3827,Z3827⟩⟩,⟨⟨Z1255,Z5579,Z1255,Z1255⟩,⟨Z2079,(R Z6775 u75 75),Z2079,Z2079⟩,⟨Z3075,(R (R (R Z7194 u13 13) u37 37) u74 74),Z3075,Z3075⟩,⟨Z4080,Z7598,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z403,Z4374,(R Z7775 u37 37),Z403⟩,⟨(R u32 Z1521 32),Z6020,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2316 u37 37),(R (R Z6923 u6 6) u75 75),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3339,(R (R Z7321 u75 75) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z770,Z4578,Z770,Z770⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6382 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2485 112),(R Z7018 u6 6),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R (R Z7418 u13 13) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u21 Z1100 21),Z4996,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6688 u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2890 u118 118),(R (R Z7121 u7 7) u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3864,Z7529,Z3864,Z3864⟩⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z5661,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2143,Z6803,Z2143,Z2143⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7220 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4138,Z7630,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z4216,(R (R Z7713 u89 89) u118 118),Z184⟩,⟨Z1395,Z5737,Z1395,Z1395⟩,⟨Z2203,(R Z6840 u37 37),Z2203,Z2203⟩,⟨Z3184,(R Z7255 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z565,Z4434,(R Z7815 u37 37),Z565⟩,⟨Z1572,(R (R Z6106 u7 7) u75 75),Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R (R Z6951 u6 6) u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7355 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z920,Z4652,Z920,Z920⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6520 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R (R Z7053 u7 7) u13 13) u75 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3682,(R Z7451 u13 13),Z3682,Z3682⟩⟩,⟨⟨Z1194,Z5284,Z1194,Z1194⟩,⟨Z2023,(R Z6729 u6 6),Z2023,Z2023⟩,⟨Z2988,(R (R Z7148 u7 7) u37 37),Z2988,Z2988⟩,⟨Z3986,(R Z7557 u118 118),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4270,Z7737,(R Z297 u69 69)⟩,⟨(R u32 Z1430 32),Z5815,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u75 75),Z6878,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3251,(R (R Z7283 u74 74) u118 118),Z3251,Z3251⟩⟩,⟨⟨Z650,Z4482,Z650,Z650⟩,⟨(R u96 Z1604 96),(R Z6195 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),(R (R Z6982 u6 6) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3498,(R (R Z7375 u37 37) u75 75),Z3498,Z3498⟩⟩,⟨⟨Z992,Z4698,Z992,Z992⟩,⟨(R u116 Z1852 116),Z6564,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2758 u53 53),(R (R Z7075 u7 7) u13 13),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3758,(R (R Z7482 u13 13) u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1219 32),Z5502,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R (R Z7178 u74 74) u75 75),Z3032,Z3032⟩,⟨Z4042,(R Z7585 u89 89),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4330,(R Z7762 u118 118),(R Z378 u7 7)⟩,⟨(R u21 Z1477 21),Z5865,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2274 112),(R (R Z6903 u6 6) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7305 u13 13) u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4530,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1648 96),(R Z6284 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2463 48),(R Z7000 u6 6),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3540,(R (R Z7400 u13 13) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u116 Z1031 116),Z4848,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1922 u69 69),(R Z6634 u118 118),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2835 u115 115),(R Z7097 u7 7),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3831,(R Z7515 u89 89),Z3831,Z3831⟩⟩,⟨⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6779 u13 13),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R Z7202 u74 74),Z3081,Z3081⟩,⟨Z4094,Z7604,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4390,(R Z7788 u118 118),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u32 Z1531 32),(R (R Z6035 u6 6) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R (R Z6928 u6 6) u75 75),Z2334,Z2334⟩,⟨Z3357,(R Z7325 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R Z775 u75 75),Z4596,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1723,Z6396,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R (R Z7027 u6 6) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7422 u13 13),Z3617,Z3617⟩⟩,⟨⟨Z1138,Z5042,Z1138,Z1138⟩,⟨(R Z2002 u7 7),Z6704,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R u113 Z2930 113),(R (R Z7126 u7 7) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3870,(R Z7534 u118 118),Z3870,Z3870⟩⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z5686,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2156,Z6808,Z2156,Z2156⟩,⟨Z3134,(R Z7225 u74 74),Z3134,Z3134⟩,⟨Z4154,(R (R Z7689 u37 37) u89 89),Z4154,Z4154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4178,(R Z7695 u89 89),(R u65 Z32 65)⟩,⟨Z1368,Z5704,Z1368,Z1368⟩,⟨Z2170,Z6815,Z2170,Z2170⟩,⟨Z3153,(R (R Z7241 u74 74) u89 89),Z3153,Z3153⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4402,Z7794,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z6058 u6 6) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,(R (R (R Z6935 u6 6) u13 13) u89 89),Z2339,Z2339⟩,⟨Z3397,(R Z7331 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4614,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6432 u118 118),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7032 u6 6),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3647,(R (R (R Z7439 u13 13) u89 89) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5132,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2010,(R (R Z6715 u6 6) u75 75),Z2010,Z2010⟩,⟨Z2958,(R Z7133 u7 7),Z2958,Z2958⟩,⟨Z3878,(R Z7539 u37 37),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4230,(R (R Z7724 u89 89) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5745,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2211,(R Z6851 u118 118),Z2211,Z2211⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7262 u74 74),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z590,Z4452,Z7828,Z590⟩,⟨(R u32 Z1577 32),(R Z6130 u7 7),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6957 u6 6),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z7361 u75 75),Z3452,Z3452⟩⟩,⟨⟨Z941,Z4668,Z941,Z941⟩,⟨Z1825,(R Z6532 u89 89),Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R (R Z7059 u7 7) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3701,(R Z7460 u13 13),Z3701,Z3701⟩⟩,⟨⟨Z1199,Z5362,Z1199,Z1199⟩,⟨Z2028,(R Z6735 u7 7),Z2028,Z2028⟩,⟨(R Z2997 u114 114),(R Z7156 u7 7),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4002,Z7562,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z336,Z4288,(R (R Z7743 u37 37) u118 118),Z336⟩,⟨(R u96 Z1445 96),Z5831,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2247 48),(R (R Z6887 u6 6) u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3256,(R Z7288 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R Z665 u69 69),Z4492,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1624,(R Z6224 u74 74),Z1624,Z1624⟩,⟨(R u112 Z2430 112),(R (R Z6988 u6 6) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3508,(R Z7382 u75 75),Z3508,Z3508⟩⟩,⟨⟨(R Z1014 u52 52),Z4718,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1859,(R Z6584 u118 118),Z1859,Z1859⟩,⟨Z2807,(R (R Z7081 u7 7) u13 13),Z2807,Z2807⟩,⟨Z3763,Z7492,Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1236 96),Z5534,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),(R Z6765 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3046 u115 115),(R (R Z7185 u74 74) u75 75),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4062,Z7590,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z385,Z4346,Z7767,Z385⟩,⟨Z1508,(R Z5955 u6 6),Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R (R (R Z6912 u6 6) u74 74) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,(R Z7311 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R (R Z745 u7 7) u13 13),Z4550,(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,⟨(R u96 Z1653 96),(R Z6310 u13 13),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R Z7007 u6 6),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3560,(R (R Z7406 u13 13) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u21 (R u5 Z1045 5) 21),Z4938,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1951,Z6648,Z1951,Z1951⟩,⟨(R Z2862 u52 52),(R Z7103 u7 7),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3856,(R Z7521 u89 89),Z3856,Z3856⟩⟩,⟨⟨Z1316,Z5624,Z1316,Z1316⟩,⟨Z2119,(R Z6795 u89 89),Z2119,Z2119⟩,⟨(R u116 Z3098 116),(R (R Z7210 u74 74) u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩,⟨Z4110,(R Z7613 u118 118),Z4110,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4194,(R Z7702 u89 89),Z159⟩,⟨Z1375,Z5721,Z1375,Z1375⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6830 u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3157,(R (R Z7246 u74 74) u89 89),Z3157,Z3157⟩⟩,⟨⟨Z519,Z4410,(R Z7800 u37 37),Z519⟩,⟨(R u96 Z1556 96),(R Z6074 u6 6),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2343 u110 110),(R (R (R Z6941 u6 6) u13 13) u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3420,(R (R Z7346 u75 75) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4626,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z6493 u89 89),Z1770,Z1770⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7039 u7 7) u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3653,(R (R Z7443 u13 13) u89 89),Z3653,Z3653⟩⟩,⟨⟨(R u21 Z1159 21),Z5164,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2016,(R (R Z6720 u6 6) u89 89),Z2016,Z2016⟩,⟨Z2962,(R (R Z7137 u7 7) u37 37),Z2962,Z2962⟩,⟨Z3883,(R Z7544 u37 37),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z287,Z4242,(R Z7728 u89 89),Z287⟩,⟨(R u32 Z1414 32),Z5750,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R (R Z6858 u37 37) u118 118),Z2226,Z2226⟩,⟨Z3223,(R (R Z7268 u37 37) u74 74),Z3223,Z3223⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4462,(R Z7844 u118 118),(R (R Z613 u74 74) u75 75)⟩,⟨(R u32 Z1581 32),(R Z6142 u7 7),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R Z6962 u6 6),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7366 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4678,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z6541,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2746 50),(R (R Z7064 u7 7) u75 75),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3707,(R (R Z7465 u13 13) u37 37),Z3707,Z3707⟩⟩,⟨⟨(R u32 Z1206 32),Z5453,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R (R Z6740 u7 7) u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3006,(R (R Z7166 u7 7) u118 118),Z3006,Z3006⟩,⟨Z4018,Z7566,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4302,(R Z7747 u37 37),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5852,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R Z6892 u6 6) u7 7),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R (R Z7294 u13 13) u75 75),Z3260,Z3260⟩⟩,⟨⟨(R Z670 u69 69),Z4506,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1633 32),(R Z6260 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2434 112),(R Z6992 u6 6),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3515,(R (R Z7391 u75 75) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R u116 Z1022 116),Z4730,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1866,Z6600,Z1866,Z1866⟩,⟨Z2821,(R Z7086 u7 7),Z2821,Z2821⟩,⟨Z3822,Z7497,Z3822,Z3822⟩⟩,⟨⟨(R u96 Z1244 96),Z5541,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),(R Z6770 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u115 115),(R (R Z7189 u13 13) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4070,Z7595,Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z392,Z4362,(R Z7772 u37 37),Z392⟩,⟨(R (R Z1518 u85 85) u89 89),Z6004,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2295,(R (R Z6919 u6 6) u75 75),Z2295,Z2295⟩,⟨Z3333,(R Z7316 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z764,Z4562,Z764,Z764⟩,⟨(R u96 Z1657 96),(R (R Z6330 u13 13) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R (R Z7013 u6 6) u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,(R Z7413 u13 13),Z3572,Z3572⟩⟩,⟨⟨Z1095,Z4979,Z1095,Z1095⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6678 u118 118),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2872 116),(R (R Z7118 u7 7) u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3861,(R Z7526 u118 118),Z3861,Z3861⟩⟩,⟨⟨Z1333,Z5649,Z1333,Z1333⟩,⟨Z2134,Z6799,Z2134,Z2134⟩,⟨Z3109,(R Z7217 u74 74),Z3109,Z3109⟩,⟨Z4130,(R Z7624 u118 118),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4210,(R (R Z7708 u37 37) u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨Z1380,Z5728,Z1380,Z1380⟩,⟨Z2191,(R Z6836 u89 89),Z2191,Z2191⟩,⟨Z3180,(R (R Z7252 u74 74) u118 118),Z3180,Z3180⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4422,(R (R Z7810 u37 37) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6090 u6 6),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),(R (R Z6948 u6 6) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3428,(R (R Z7351 u75 75) u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u50 Z898 50),Z4642,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1796,(R (R Z6504 u37 37) u89 89),Z1796,Z1796⟩,⟨(R u116 Z2673 116),(R (R (R Z7048 u7 7) u74 74) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3672,(R (R Z7448 u13 13) u118 118),Z3672,Z3672⟩⟩,⟨⟨Z1184,Z5235,Z1184,Z1184⟩,⟨Z2020,(R Z6724 u6 6),Z2020,Z2020⟩,⟨Z2976,(R Z7143 u7 7),Z2976,Z2976⟩,⟨Z3974,Z7549,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4258,(R Z7733 u37 37),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1424 32),Z5800,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2236,(R Z6874 u118 118),Z2236,Z2236⟩,⟨Z3248,(R Z7274 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z645,Z4470,Z7852,Z645⟩,⟨(R u96 Z1601 96),(R Z6162 u7 7),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R Z6968 u6 6),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R (R Z7370 u37 37) u75 75),Z3465,Z3465⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4686,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1847 116),Z6557,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 Z2751 50),(R (R (R Z7071 u7 7) u13 13) u89 89),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3735,(R Z7473 u13 13),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z1215 32),Z5463,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7174 u74 74) u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4030,(R Z7581 u89 89),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),Z4322,(R Z7759 u118 118),(R (R Z374 u6 6) u7 7)⟩,⟨Z1463,Z5860,Z1463,Z1463⟩,⟨(R u48 Z2261 48),(R (R Z6898 u6 6) u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7302 u13 13) u75 75) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4522,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1645 96),(R (R Z6276 u75 75) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2453,(R Z6997 u6 6),Z2453,Z2453⟩,⟨Z3525,(R Z7395 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u116 Z1028 116),Z4740,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,(R Z6616 u37 37),Z1911,Z1911⟩,⟨Z2828,(R Z7091 u7 7),Z2828,Z2828⟩,⟨Z3828,(R Z7512 u89 89),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5582,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2083,(R Z6776 u75 75),Z2083,Z2083⟩,⟨(R Z3077 u52 52),(R (R Z7198 u13 13) u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4082,(R Z7600 u118 118),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z404,Z4378,(R Z7777 u118 118),Z404⟩,⟨(R u32 Z1522 32),Z6026,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2319 u13 13) u37 37),(R (R (R Z6924 u6 6) u37 37) u75 75),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3341,(R Z7322 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z772 u75 75),Z4582,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6384 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z7019 u6 6),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3614,(R Z7419 u13 13),Z3614,Z3614⟩⟩,⟨⟨(R u21 Z1102 21),Z5001,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1977,Z6692,Z1977,Z1977⟩,⟨(R u113 Z2921 113),(R (R (R Z7123 u7 7) u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3866,Z7530,Z3866,Z3866⟩⟩,⟨⟨(R Z1355 u89 89),Z5679,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2144,Z6804,Z2144,Z2144⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7222 u74 74) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4142,Z7631,Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z4218,(R Z7714 u89 89),Z185⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨Z2204,(R Z6843 u118 118),Z2204,Z2204⟩,⟨Z3191,(R Z7256 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z567,Z4438,(R Z7823 u118 118),Z567⟩,⟨(R u32 Z1573 32),(R (R Z6108 u7 7) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6952 u6 6),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,(R (R Z7357 u75 75) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4660,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6522 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7054 u7 7) u75 75),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3684,(R Z7452 u13 13),Z3684,Z3684⟩⟩,⟨⟨(R Z1195 u85 85),Z5298,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2024,(R Z6730 u6 6),Z2024,Z2024⟩,⟨Z2991,(R (R Z7149 u7 7) u37 37),Z2991,Z2991⟩,⟨Z3990,(R Z7558 u118 118),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4274,Z7738,(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5816,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u75 75),Z6882,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3252,(R (R Z7284 u74 74) u118 118),Z3252,Z3252⟩⟩,⟨⟨Z651,Z4484,Z651,Z651⟩,⟨(R u96 Z1605 96),(R Z6205 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z6983 u6 6) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,(R (R Z7378 u75 75) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z995,Z4702,Z995,Z995⟩,⟨Z1853,Z6568,Z1853,Z1853⟩,⟨Z2787,(R (R (R Z7077 u7 7) u13 13) u118 118),Z2787,Z2787⟩,⟨Z3759,(R Z7484 u13 13),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1221 32),Z5505,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6754 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R Z7179 u74 74) u75 75),Z3035,Z3035⟩,⟨Z4046,(R Z7586 u89 89),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4334,Z7763,(R Z379 u6 6)⟩,⟨Z1479,Z5868,Z1479,Z1479⟩,⟨(R u112 Z2275 112),(R (R Z6904 u6 6) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7306 u13 13) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4534,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1649 96),(R Z6285 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2464 48),(R (R Z7001 u6 6) u37 37),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3553,(R Z7401 u13 13),Z3553,Z3553⟩⟩,⟨⟨(R u116 Z1034 116),Z4875,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1923 u69 69),(R Z6636 u118 118),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2836 u115 115),(R Z7098 u7 7),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3832,(R (R Z7517 u89 89) u118 118),Z3832,Z3832⟩⟩,⟨⟨Z1312,Z5592,Z1312,Z1312⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6785 u13 13) u37 37),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3086 116),(R Z7205 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩,⟨Z4098,(R Z7605 u37 37),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z471,Z4394,(R Z7789 u118 118),Z471⟩,⟨(R u32 Z1532 32),(R (R Z6036 u6 6) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R (R Z6929 u6 6) u75 75),Z2335,Z2335⟩,⟨Z3392,(R (R Z7327 u75 75) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4598,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 Z1724 50),Z6398,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u113 Z2518 113),(R (R Z7028 u6 6) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R (R Z7434 u13 13) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R Z1142 u85 85),Z5053,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,Z6708,Z2004,Z2004⟩,⟨(R u113 Z2933 113),(R Z7128 u7 7),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3873,Z7535,Z3873,Z3873⟩⟩,⟨⟨(R Z1359 u74 74),Z5692,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2159,Z6809,Z2159,Z2159⟩,⟨Z3135,(R Z7226 u74 74),Z3135,Z3135⟩,⟨Z4158,(R Z7690 u89 89),Z4158,Z4158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4182,(R Z7696 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1369,Z5705,Z1369,Z1369⟩,⟨Z2176,Z6816,Z2176,Z2176⟩,⟨Z3154,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3154,Z3154⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4404,Z7795,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6062 u6 6),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,(R (R Z6936 u6 6) u13 13),Z2340,Z2340⟩,⟨Z3399,(R (R Z7343 u75 75) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4618,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6436,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7034 u6 6),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3649,(R (R Z7440 u13 13) u89 89),Z3649,Z3649⟩⟩,⟨⟨(R Z1147 u118 118),Z5137,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2013,(R (R Z6716 u6 6) u13 13),Z2013,Z2013⟩,⟨Z2959,(R Z7134 u7 7),Z2959,Z2959⟩,⟨Z3879,(R (R Z7541 u37 37) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4232,(R (R Z7725 u89 89) u118 118),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1411 u75 75),Z5747,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2217,Z6854,Z2217,Z2217⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7263 u74 74),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z591,Z4454,Z7830,Z591⟩,⟨(R u32 Z1578 32),(R Z6132 u7 7),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6958 u6 6),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3454,(R (R Z7362 u37 37) u75 75),Z3454,Z3454⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4670,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1827,Z6534,Z1827,Z1827⟩,⟨(R u113 Z2724 113),(R (R (R Z7060 u7 7) u37 37) u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3703,(R (R Z7461 u13 13) u37 37),Z3703,Z3703⟩⟩,⟨⟨(R Z1200 u85 85),Z5417,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2029,(R (R Z6737 u7 7) u89 89),Z2029,Z2029⟩,⟨(R Z2998 u114 114),(R (R Z7163 u7 7) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4006,Z7563,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z346,Z4290,(R Z7744 u37 37),Z346⟩,⟨(R u96 Z1446 96),Z5836,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),(R (R Z6888 u6 6) u7 7),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3257,(R Z7290 u74 74),Z3257,Z3257⟩⟩,⟨⟨(R Z666 u69 69),Z4494,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1627 32),(R Z6244 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),(R (R Z6989 u6 6) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,(R (R Z7388 u75 75) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z1015 u52 52),Z4720,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),Z6588,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7082 u7 7),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3764,(R Z7493 u37 37),Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1238 96),Z5537,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),(R Z6766 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u115 115),(R (R Z7186 u74 74) u75 75),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4064,(R Z7592 u118 118),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z386,Z4350,Z7768,Z386⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5964 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6914 u6 6) u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3324,(R (R Z7312 u37 37) u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z747 u13 13),Z4554,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1654 96),(R (R Z6318 u13 13) u37 37),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z7008 u6 6),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3561,(R Z7408 u13 13),Z3561,Z3561⟩⟩,⟨⟨(R u21 (R u5 Z1050 5) 21),Z4952,(R u21 (R u5 Z1050 5) 21),(R u21 (R u5 Z1050 5) 21)⟩,⟨Z1954,Z6652,Z1954,Z1954⟩,⟨Z2864,(R Z7104 u7 7),Z2864,Z2864⟩,⟨Z3858,Z7522,Z3858,Z3858⟩⟩,⟨⟨Z1317,Z5638,Z1317,Z1317⟩,⟨Z2130,Z6796,Z2130,Z2130⟩,⟨Z3101,(R Z7212 u74 74),Z3101,Z3101⟩,⟨Z4114,Z7614,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4198,(R Z7703 u89 89),Z160⟩,⟨Z1376,Z5723,Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z6831 u37 37) u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3158,(R Z7248 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z522,Z4414,(R Z7801 u37 37),Z522⟩,⟨(R u96 Z1557 96),(R Z6076 u6 6),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2344 u110 110),(R (R Z6944 u6 6) u13 13),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4628,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6494 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7040 u7 7) u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3654,(R Z7444 u13 13),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1161 21),Z5176,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2017,(R Z6721 u6 6),Z2017,Z2017⟩,⟨(R u50 Z2964 50),(R Z7138 u7 7),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3884,(R Z7545 u37 37),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z288,Z4246,(R Z7730 u89 89),Z288⟩,⟨(R u32 Z1418 32),Z5751,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6860 u37 37),Z2227,Z2227⟩,⟨Z3234,(R (R Z7269 u37 37) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4464,(R Z7846 u118 118),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1582 32),(R (R Z6152 u7 7) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R (R Z6963 u6 6) u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R Z7367 u75 75),Z3462,Z3462⟩⟩,⟨⟨Z967,Z4680,Z967,Z967⟩,⟨(R Z1844 u52 52),Z6542,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2748,(R (R Z7066 u7 7) u75 75),Z2748,Z2748⟩,⟨Z3708,(R (R Z7466 u13 13) u37 37),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1209 32),Z5455,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),(R (R Z6743 u7 7) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3009,(R Z7167 u7 7),Z3009,Z3009⟩,⟨Z4022,(R Z7578 u89 89),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4310,(R Z7749 u118 118),(R Z350 u69 69)⟩,⟨(R u96 Z1456 96),Z5855,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),(R (R Z6894 u6 6) u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3261,(R (R (R Z7296 u13 13) u75 75) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z671,Z4510,Z671,Z671⟩,⟨(R u32 Z1642 32),(R (R Z6262 u37 37) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R Z6993 u6 6) u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R Z7392 u75 75),Z3519,Z3519⟩⟩,⟨⟨(R u116 Z1024 116),Z4732,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1899,(R Z6602 u37 37),Z1899,Z1899⟩,⟨Z2822,(R (R Z7087 u7 7) u37 37),Z2822,Z2822⟩,⟨Z3823,Z7498,Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1245 96),Z5574,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),(R (R Z6771 u37 37) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R (R (R Z7191 u13 13) u74 74) u89 89),Z3052,Z3052⟩,⟨Z4074,Z7596,Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z398,Z4366,(R Z7773 u37 37),Z398⟩,⟨Z1519,(R Z6012 u118 118),Z1519,Z1519⟩,⟨Z2301,(R (R (R Z6921 u6 6) u75 75) u89 89),Z2301,Z2301⟩,⟨Z3335,(R Z7317 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z765,Z4566,Z765,Z765⟩,⟨(R u96 Z1658 96),(R (R Z6332 u13 13) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R (R Z7014 u6 6) u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3575,(R Z7414 u13 13),Z3575,Z3575⟩⟩,⟨⟨(R u21 Z1096 21),Z4984,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1972 u110 110),(R Z6680 u118 118),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2873 116),(R (R Z7119 u7 7) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3862,Z7527,Z3862,Z3862⟩⟩,⟨⟨Z1348,Z5652,Z1348,Z1348⟩,⟨Z2135,(R Z6801 u118 118),Z2135,Z2135⟩,⟨Z3115,(R Z7218 u74 74),Z3115,Z3115⟩,⟨Z4134,(R Z7625 u118 118),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4212,(R (R Z7709 u37 37) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1382,Z5730,Z1382,Z1382⟩,⟨Z2193,(R Z6837 u89 89),Z2193,Z2193⟩,⟨Z3181,(R Z7253 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4426,(R (R Z7811 u37 37) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6102 u7 7) u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),(R Z6949 u6 6),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3430,(R Z7353 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R u50 Z901 50),Z4646,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1812 u115 115),(R (R Z6514 u89 89) u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z7049 u7 7) u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3675,(R Z7449 u13 13),Z3675,Z3675⟩⟩,⟨⟨Z1191,Z5241,Z1191,Z1191⟩,⟨Z2021,(R (R Z6726 u6 6) u118 118),Z2021,Z2021⟩,⟨Z2984,(R Z7144 u7 7),Z2984,Z2984⟩,⟨Z3978,Z7550,Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4262,Z7734,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1425 32),Z5810,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2237 u75 75),(R Z6875 u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3249,(R Z7275 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z647,Z4474,Z647,Z647⟩,⟨(R u96 Z1602 96),(R Z6179 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R Z6969 u6 6),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R (R (R Z7372 u37 37) u75 75) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z989,Z4690,Z989,Z989⟩,⟨Z1848,Z6560,Z1848,Z1848⟩,⟨(R u50 Z2752 50),(R (R Z7073 u7 7) u13 13),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3742,(R (R Z7480 u13 13) u118 118),Z3742,Z3742⟩⟩,⟨⟨(R u32 Z1216 32),Z5480,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),(R Z6750 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7175 u74 74) u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4034,(R (R Z7583 u89 89) u118 118),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z4324,(R Z7760 u118 118),(R (R Z375 u6 6) u7 7)⟩,⟨Z1466,Z5862,Z1466,Z1466⟩,⟨(R u112 Z2269 112),(R (R Z6899 u6 6) u7 7),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7303 u13 13) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z697 u6 6),Z4526,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1646 96),(R Z6280 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z6998 u6 6),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3528,(R Z7396 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z1029,Z4785,Z1029,Z1029⟩,⟨(R Z1919 u69 69),(R Z6620 u37 37),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2833,(R Z7092 u7 7),Z2833,Z2833⟩,⟨Z3829,(R Z7513 u89 89),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5583,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R Z6777 u75 75),Z2084,Z2084⟩,⟨(R Z3078 u52 52),(R (R Z7199 u13 13) u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4086,Z7602,Z4086,Z4086⟩⟩⟩,⟨⟨⟨Z405,Z4382,Z7778,Z405⟩,⟨(R u32 Z1523 32),(R (R Z6030 u6 6) u7 7),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R Z6925 u6 6) u75 75),Z2332,Z2332⟩,⟨Z3351,(R Z7323 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u75 75),Z4586,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6388,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7020 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7420 u13 13),Z3615,Z3615⟩⟩,⟨⟨(R Z1121 u6 6),Z5028,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1994,Z6696,Z1994,Z1994⟩,⟨(R u113 Z2924 113),(R (R Z7124 u7 7) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3868,(R Z7531 u37 37),Z3868,Z3868⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5681,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2145,Z6805,Z2145,Z2145⟩,⟨Z3132,(R Z7223 u74 74),Z3132,Z3132⟩,⟨Z4146,Z7632,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4222,(R Z7715 u89 89),Z186⟩,⟨(R (R Z1407 u75 75) u89 89),Z5741,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2205,Z6844,Z2205,Z2205⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7257 u37 37) u74 74),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z568,Z4442,(R Z7824 u118 118),Z568⟩,⟨(R u32 Z1574 32),(R (R Z6111 u7 7) u13 13),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R (R Z6954 u6 6) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,(R Z7358 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4662,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1818,(R Z6524 u89 89),Z1818,Z1818⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7055 u7 7) u75 75),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3688,(R (R Z7453 u13 13) u37 37),Z3688,Z3688⟩⟩,⟨⟨(R Z1196 u85 85),Z5309,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2025,(R (R Z6732 u7 7) u75 75),Z2025,Z2025⟩,⟨(R Z2993 u114 114),(R (R Z7150 u7 7) u37 37),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3994,(R Z7559 u118 118),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4278,Z7739,(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5825,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2241 u75 75),Z6883,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3253,(R (R Z7285 u74 74) u118 118),Z3253,Z3253⟩⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R u96 Z1606 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6984 u6 6) u37 37) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3503,(R Z7379 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z997,Z4706,Z997,Z997⟩,⟨(R u116 Z1854 116),(R Z6570 u37 37),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2795,(R (R Z7078 u7 7) u13 13),Z2795,Z2795⟩,⟨Z3760,(R Z7485 u13 13),Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1229 96),Z5508,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3037,(R (R Z7181 u74 74) u75 75),Z3037,Z3037⟩,⟨Z4050,(R Z7587 u89 89),Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z380,Z4338,Z7764,Z380⟩,⟨(R u21 Z1484 21),Z5870,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2279 112),(R (R (R Z6906 u6 6) u74 74) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7307 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),Z4538,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1650 96),(R Z6287 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),(R (R Z7004 u6 6) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3555,(R Z7402 u13 13),Z3555,Z3555⟩⟩,⟨⟨(R u116 Z1035 116),Z4903,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1924,Z6640,Z1924,Z1924⟩,⟨(R Z2838 u115 115),(R (R Z7099 u7 7) u37 37),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3852,(R Z7518 u89 89),Z3852,Z3852⟩⟩,⟨⟨Z1313,Z5605,Z1313,Z1313⟩,⟨Z2110,(R Z6789 u13 13),Z2110,Z2110⟩,⟨(R u116 Z3087 116),(R Z7206 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩,⟨Z4100,(R (R Z7607 u37 37) u118 118),Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z472,Z4396,(R Z7790 u118 118),Z472⟩,⟨(R u32 Z1533 32),(R (R Z6038 u6 6) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2336,(R (R Z6930 u6 6) u75 75),Z2336,Z2336⟩,⟨Z3393,(R Z7328 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4602,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u50 Z1726 50),Z6400,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2519 113),(R (R Z7029 u6 6) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R (R Z7435 u13 13) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5055,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2006,Z6712,Z2006,Z2006⟩,⟨(R u113 Z2936 113),(R (R Z7129 u7 7) u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3874,Z7536,Z3874,Z3874⟩⟩,⟨⟨Z1360,Z5694,Z1360,Z1360⟩,⟨Z2162,(R Z6810 u37 37),Z2162,Z2162⟩,⟨Z3141,(R (R Z7238 u74 74) u89 89),Z3141,Z3141⟩,⟨Z4162,(R (R Z7692 u89 89) u118 118),Z4162,Z4162⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4186,(R (R Z7697 u37 37) u89 89),Z141⟩,⟨Z1371,Z5706,Z1371,Z1371⟩,⟨(R Z2183 u110 110),Z6817,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3155,(R (R Z7244 u74 74) u89 89),Z3155,Z3155⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4406,(R (R Z7798 u37 37) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6066 u6 6),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,(R (R (R Z6938 u6 6) u13 13) u37 37),Z2341,Z2341⟩,⟨Z3412,(R (R Z7344 u75 75) u89 89),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4620,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6440,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7035 u6 6),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3651,(R (R Z7441 u13 13) u89 89),Z3651,Z3651⟩⟩,⟨⟨Z1148,Z5158,Z1148,Z1148⟩,⟨Z2014,(R Z6717 u6 6),Z2014,Z2014⟩,⟨(R u50 Z2960 50),(R Z7135 u7 7),(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3880,(R Z7542 u37 37),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4234,(R (R Z7726 u89 89) u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5748,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2218,Z6855,Z2218,Z2218⟩,⟨Z3211,(R (R Z7265 u37 37) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z611,Z4458,Z7832,Z611⟩,⟨(R u32 Z1579 32),(R Z6134 u7 7),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2373,(R (R Z6960 u6 6) u89 89),Z2373,Z2373⟩,⟨Z3455,(R Z7363 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4674,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,(R Z6538 u37 37),Z1840,Z1840⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7061 u7 7) u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3704,(R (R (R Z7463 u13 13) u37 37) u118 118),Z3704,Z3704⟩⟩,⟨⟨Z1201,Z5432,Z1201,Z1201⟩,⟨Z2030,(R Z6738 u7 7),Z2030,Z2030⟩,⟨Z2999,(R (R Z7164 u7 7) u118 118),Z2999,Z2999⟩,⟨Z4010,Z7564,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4294,(R Z7745 u37 37),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5837,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6890 u6 6) u7 7) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3258,(R Z7291 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R Z668 u69 69),Z4498,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1629 32),(R Z6254 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z6990 u6 6) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,(R (R Z7389 u75 75) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z1018,Z4722,Z1018,Z1018⟩,⟨(R u116 Z1863 116),Z6590,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2815,(R (R Z7084 u7 7) u89 89),Z2815,Z2815⟩,⟨Z3813,Z7494,Z3813,Z3813⟩⟩,⟨⟨(R u96 Z1241 96),Z5538,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u115 115),(R (R Z7187 u74 74) u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4066,Z7593,Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z389,Z4354,(R Z7769 u37 37),Z389⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5987 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6915 u6 6) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R Z7313 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z4556,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨(R u96 Z1655 96),(R (R Z6320 u13 13) u37 37),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z7009 u6 6) u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,(R Z7410 u13 13),Z3564,Z3564⟩⟩,⟨⟨(R u21 (R u5 Z1056 5) 21),Z4960,(R u21 (R u5 Z1056 5) 21),(R u21 (R u5 Z1056 5) 21)⟩,⟨Z1957,(R Z6673 u118 118),Z1957,Z1957⟩,⟨(R Z2865 u52 52),(R Z7105 u7 7),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3859,(R Z7523 u37 37),Z3859,Z3859⟩⟩,⟨⟨Z1327,Z5640,Z1327,Z1327⟩,⟨Z2131,Z6797,Z2131,Z2131⟩,⟨Z3105,(R Z7213 u74 74),Z3105,Z3105⟩,⟨Z4118,Z7615,Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4202,(R (R Z7705 u37 37) u89 89),Z161⟩,⟨Z1377,Z5724,Z1377,Z1377⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6834 u89 89) u118 118),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3163,(R (R Z7249 u37 37) u74 74),Z3163,Z3163⟩⟩,⟨⟨Z531,Z4416,(R (R Z7808 u37 37) u118 118),Z531⟩,⟨(R u96 Z1558 96),(R (R Z6082 u6 6) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2345 u110 110),(R (R Z6945 u6 6) u13 13),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,(R (R Z7349 u75 75) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z883,Z4634,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6495 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),(R (R (R Z7042 u7 7) u74 74) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3656,(R (R Z7445 u13 13) u37 37),Z3656,Z3656⟩⟩,⟨⟨(R Z1173 u7 7),Z5189,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2018,(R Z6722 u6 6),Z2018,Z2018⟩,⟨Z2965,(R (R Z7140 u7 7) u118 118),Z2965,Z2965⟩,⟨Z3885,(R Z7547 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z289,Z4250,(R Z7731 u89 89),Z289⟩,⟨(R u32 Z1419 32),Z5752,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,(R Z6861 u37 37),Z2229,Z2229⟩,⟨Z3235,(R (R Z7270 u37 37) u74 74),Z3235,Z3235⟩⟩,⟨⟨(R Z616 u75 75),Z4466,(R Z7847 u118 118),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),(R Z6156 u7 7),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z6964 u6 6),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R Z7368 u75 75),Z3463,Z3463⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4682,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1845,(R Z6552 u118 118),Z1845,Z1845⟩,⟨Z2749,(R (R Z7068 u7 7) u13 13),Z2749,Z2749⟩,⟨Z3719,(R (R Z7467 u13 13) u37 37),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1210 32),Z5460,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6744 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3018,(R Z7168 u7 7),Z3018,Z3018⟩,⟨Z4026,(R Z7579 u89 89),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4314,Z7751,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5856,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6896 u6 6) u7 7) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3262,(R (R Z7297 u13 13) u75 75),Z3262,Z3262⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z4514,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u96 Z1643 96),(R (R Z6264 u37 37) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),(R Z6994 u6 6),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R Z7393 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u116 Z1025 116),Z4736,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1900,(R Z6604 u37 37),Z1900,Z1900⟩,⟨Z2823,(R Z7088 u7 7),Z2823,Z2823⟩,⟨Z3826,Z7499,Z3826,Z3826⟩⟩,⟨⟨(R u96 Z1247 96),Z5576,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R (R Z6774 u75 75) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3074 u52 52),(R (R Z7192 u13 13) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩,⟨Z4078,(R Z7597 u37 37),Z4078,Z4078⟩⟩⟩,⟨⟨⟨Z401,Z4370,(R Z7774 u37 37),Z401⟩,⟨(R u32 Z1520 32),Z6018,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2307,(R (R Z6922 u6 6) u75 75),Z2307,Z2307⟩,⟨Z3337,(R Z7318 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z766,Z4574,Z766,Z766⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6372 u37 37),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2484 112),(R (R Z7017 u6 6) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3591,(R (R Z7415 u13 13) u37 37),Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1099 21),Z4985,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6684 u118 118),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 Z2885 116),(R (R (R Z7120 u7 7) u37 37) u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3863,Z7528,Z3863,Z3863⟩⟩,⟨⟨Z1351,Z5656,Z1351,Z1351⟩,⟨Z2136,Z6802,Z2136,Z2136⟩,⟨Z3121,(R (R Z7219 u37 37) u74 74),Z3121,Z3121⟩,⟨Z4136,Z7627,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4214,(R (R Z7710 u37 37) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1385,Z5731,Z1385,Z1385⟩,⟨Z2200,(R Z6838 u89 89),Z2200,Z2200⟩,⟨Z3182,(R Z7254 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4430,(R Z7813 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨Z1570,(R (R Z6104 u7 7) u74 74),Z1570,Z1570⟩,⟨(R u48 Z2351 48),(R Z6950 u6 6),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R (R Z7354 u37 37) u75 75),Z3432,Z3432⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4650,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6516 u89 89) u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7050 u7 7) u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3680,(R Z7450 u13 13),Z3680,Z3680⟩⟩,⟨⟨Z1193,Z5252,Z1193,Z1193⟩,⟨Z2022,(R Z6727 u6 6),Z2022,Z2022⟩,⟨Z2985,(R (R (R Z7147 u7 7) u37 37) u118 118),Z2985,Z2985⟩,⟨Z3982,Z7551,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4266,(R Z7736 u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5813,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u75 75),(R Z6877 u118 118),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3250,(R Z7277 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z648,Z4478,Z648,Z648⟩,⟨(R u96 Z1603 96),(R Z6193 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R Z6970 u6 6),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,(R (R Z7374 u37 37) u75 75),Z3488,Z3488⟩⟩,⟨⟨Z990,Z4692,Z990,Z990⟩,⟨(R u116 Z1850 116),Z6561,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2754,(R (R (R Z7074 u7 7) u13 13) u37 37),Z2754,Z2754⟩,⟨Z3756,(R (R Z7481 u13 13) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1218 32),Z5498,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),(R Z6751 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R (R Z7177 u74 74) u75 75) u89 89),Z3031,Z3031⟩,⟨Z4038,(R Z7584 u89 89),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z4326,(R Z7761 u118 118),(R (R Z377 u6 6) u7 7)⟩,⟨(R u21 Z1475 21),Z5864,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2273 112),(R (R (R Z6901 u6 6) u74 74) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7304 u13 13) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨(R u96 Z1647 96),(R Z6282 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R Z6999 u6 6),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3536,(R Z7397 u75 75),Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1030 116),Z4843,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1920 u69 69),(R Z6624 u37 37),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2834 u115 115),(R (R Z7096 u7 7) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3830,(R (R Z7514 u37 37) u89 89),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5585,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6778 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3080 116),(R (R Z7201 u13 13) u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩,⟨Z4090,Z7603,Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4386,Z7780,(R u65 Z450 65)⟩,⟨(R u32 Z1530 32),(R (R Z6034 u6 6) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R (R (R Z6927 u6 6) u75 75) u118 118),Z2333,Z2333⟩,⟨Z3352,(R (R Z7324 u37 37) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z774,Z4594,Z774,Z774⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z7021 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R Z7421 u13 13),Z3616,Z3616⟩⟩,⟨⟨Z1133,Z5041,Z1133,Z1133⟩,⟨(R (R Z2001 u7 7) u37 37),Z6700,(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,⟨(R u113 Z2927 113),(R (R Z7125 u7 7) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3869,Z7532,Z3869,Z3869⟩⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z5684,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2146,(R Z6807 u89 89),Z2146,Z2146⟩,⟨Z3133,(R Z7224 u74 74),Z3133,Z3133⟩,⟨Z4150,(R Z7688 u89 89),Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4226,(R Z7716 u89 89),Z187⟩,⟨(R Z1408 u89 89),Z5742,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2206,Z6847,Z2206,Z2206⟩,⟨(R Z3206 u118 118),(R Z7258 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z586,Z4444,(R Z7825 u118 118),Z586⟩,⟨(R u32 Z1575 32),(R Z6116 u7 7),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6955 u6 6),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,(R Z7359 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4664,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1820,(R Z6525 u89 89),Z1820,Z1820⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R (R Z7057 u7 7) u75 75) u89 89),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3697,(R (R Z7456 u13 13) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R Z1197 u85 85),Z5312,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2026,(R (R Z6733 u7 7) u13 13),Z2026,Z2026⟩,⟨(R Z2994 u114 114),(R (R Z7153 u7 7) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3996,(R Z7560 u118 118),Z3996,Z3996⟩⟩⟩,⟨⟨⟨Z334,Z4282,Z7740,Z334⟩,⟨(R u96 Z1440 96),Z5827,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,(R (R (R Z6884 u6 6) u7 7) u74 74),Z2242,Z2242⟩,⟨Z3254,(R (R Z7286 u74 74) u118 118),Z3254,Z3254⟩⟩,⟨⟨Z657,Z4488,Z657,Z657⟩,⟨(R u96 Z1607 96),(R Z6221 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z6985 u6 6) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,(R Z7380 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z1001,Z4710,Z1001,Z1001⟩,⟨(R u116 Z1856 116),(R Z6572 u37 37),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2796,(R (R Z7079 u7 7) u13 13),Z2796,Z2796⟩,⟨Z3761,(R Z7490 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1232 96),Z5526,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),(R Z6760 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3041,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3041,Z3041⟩,⟨Z4054,Z7588,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z382,Z4342,Z7765,Z382⟩,⟨(R Z1489 u13 13),Z5871,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2280 112),(R (R Z6908 u6 6) u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7309 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4542,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),(R Z6288 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R Z7005 u6 6),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,(R (R Z7403 u13 13) u37 37),Z3557,Z3557⟩⟩,⟨⟨Z1036,Z4924,Z1036,Z1036⟩,⟨(R (R Z1946 u6 6) u37 37),Z6641,(R (R Z1946 u6 6) u37 37),(R (R Z1946 u6 6) u37 37)⟩,⟨(R Z2839 u115 115),(R Z7100 u7 7),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3854,(R Z7519 u89 89),Z3854,Z3854⟩⟩,⟨⟨Z1314,Z5606,Z1314,Z1314⟩,⟨Z2113,(R Z6792 u13 13),Z2113,Z2113⟩,⟨(R u116 Z3092 116),(R (R Z7207 u37 37) u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4102,(R Z7609 u37 37),Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z475,Z4398,Z7791,Z475⟩,⟨(R u32 Z1534 32),(R (R Z6039 u6 6) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2337,(R (R Z6931 u6 6) u75 75),Z2337,Z2337⟩,⟨Z3394,(R Z7329 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4606,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,(R Z6418 u37 37),Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R (R Z7030 u6 6) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,(R (R (R Z7436 u13 13) u37 37) u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5056,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2007,(R (R Z6713 u6 6) u7 7),Z2007,Z2007⟩,⟨Z2946,(R Z7130 u7 7),Z2946,Z2946⟩,⟨Z3875,Z7537,Z3875,Z3875⟩⟩,⟨⟨Z1362,Z5696,Z1362,Z1362⟩,⟨Z2164,Z6811,Z2164,Z2164⟩,⟨Z3147,(R (R Z7239 u74 74) u89 89),Z3147,Z3147⟩,⟨Z4166,(R Z7693 u89 89),Z4166,Z4166⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41527 ok41527)
