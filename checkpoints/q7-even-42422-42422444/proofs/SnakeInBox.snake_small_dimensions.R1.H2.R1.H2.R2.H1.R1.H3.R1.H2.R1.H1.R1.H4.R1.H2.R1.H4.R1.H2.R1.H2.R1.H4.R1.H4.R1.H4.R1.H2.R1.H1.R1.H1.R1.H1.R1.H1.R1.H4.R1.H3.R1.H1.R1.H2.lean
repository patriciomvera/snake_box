import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40242 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3277079) (lf 134149546344456) (lf 2113602)) (node (lf 1315079681447624741) (lf 7822122127965194256400) (lf 9002749782979330211866) (lf 1315079681447624741)) (node (lf 1056825) (lf 8043600158137004769310) (lf 1056825) (lf 1056825)) (node (lf 138003676356763) (lf 1098966829160628236) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 1206988891270283277) (lf 3293509) (lf 8560235083095773691916) (lf 1206988891270283277)) (node (lf 163834346553390) (lf 6862891440528599253016) (lf 134151425392676) (lf 163834346553390)) (node (lf 119310502125765) (lf 7896134297435675148328) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 801725404724740122) (lf 1810641) (lf 1810641))) (node (node (lf 12013723795) (lf 3342709) (lf 8560235084195285319694) (lf 12013723795)) (node (lf 64324987412501) (lf 6198817663272125448220) (lf 9224416979728653418564) (lf 64324987412501)) (node (lf 5436448841) (lf 7822320306140008218676) (lf 5436448841) (lf 5436448841)) (node (lf 138555110105268) (lf 891820487016497220) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 120407060603019) (lf 981871586225709086) (lf 1044950569250865172) (lf 120407060603019)) (node (lf 4228341787) (lf 9371783744745506291740) (lf 4228341787) (lf 4228341787)) (node (lf 65426780905495) (lf 9150548947436481200212) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599005) (lf 5682236760618164142088) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 9076437672385918910476) (lf 10134560903)) (node (lf 161631296618535) (lf 7895963147455695224848) (lf 9076680874462378754074) (lf 161631296618535)) (node (lf 2105521) (lf 7822320294045380313118) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 945844441963970574) (lf 8389369885) (lf 8389369885))) (node (node (lf 7527046286980976582794) (lf 3490127) (lf 891790796242714638) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 9371657641756916432920) (lf 9002956955159259398182) (lf 97318524477583)) (node (lf 8560262142083443753096) (lf 9372062974519473537064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1630375) (lf 747687708901818404) (lf 1630375) (lf 1630375))) (node (node (lf 47830836387863) (lf 3277179) (lf 882787994900283412) (lf 47830836387863)) (node (lf 1098981675319574692) (lf 6346436651858344083484) (lf 9076897071433748742214) (lf 1098981675319574692)) (node (lf 50033618231379) (lf 9298113876334496874550) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 13288128545) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 954858784151855150) (lf 7748326147769501958166) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 8855392004271011168284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804653068487) (lf 2105377) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153061708849987774) (lf 9126969352) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1188989886728896521) (lf 3457321) (lf 6567734521552385032204) (lf 1188989886728896521)) (node (lf 57727649128487) (lf 7379517363785671557136) (lf 9224470999834437779482) (lf 57727649128487)) (node (lf 116561924391109) (lf 6715398561528040243240) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376054863) (lf 97867339808788) (lf 6376054863) (lf 6376054863))) (node (node (lf 113810124972175) (lf 3539287) (lf 6567734522651896659982) (lf 113810124972175)) (node (lf 7583703081) (lf 7896017195049270280216) (lf 8560181060790966075442) (lf 7583703081)) (node (lf 14027432133) (lf 9371765740242601426990) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803273) (lf 1157562554194542628) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782210711) (lf 684626312694005776) (lf 882795691481792532) (lf 118209782210711)) (node (lf 105015642841239) (lf 8043555121041219354652) (lf 137455329034356) (lf 105015642841239)) (node (lf 48933972369477) (lf 9150512904345811009594) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854497302812360888) (lf 1108000967859552338) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 981886979388497978) (lf 91269531746326) (lf 52228882915343)) (node (lf 12685058221) (lf 6862945487022662680606) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 1157532865501102088) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7379382255801213173892) (lf 3391797) (lf 7305712370893166362636) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 7896125277042280857616) (lf 7748515306650433257508) (lf 128105521160357)) (node (lf 13893165191) (lf 9371765736944066543656) (lf 13893165191) (lf 13893165191)) (node (lf 778333) (lf 747686058896179222) (lf 778333) (lf 778333))) (node (node (lf 44531361898505) (lf 3309923) (lf 9224119712466432475150) (lf 44531361898505)) (node (lf 168229171789875) (lf 9298059816646293913624) (lf 9224471013028577312818) (lf 168229171789875)) (node (lf 1504253957957607494) (lf 8855392014166615818286) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 13577380161131920359472) (lf 1157560355305472038) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972865490711134344) (lf 900803493190197272) (lf 1044932977064558612) (lf 972865490711134344)) (node (lf 8120639541) (lf 6863008536317934354460) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 9150512912042392404040) (lf 134704470319301) (lf 134704470319301)) (node (lf 13946306040904549089338) (lf 16778272890) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 7010483411371519295630) (lf 6862873421732043227152) (lf 108861718052886) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 51133398278171) (lf 725162012774154252) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 7748515291257270468616) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 9224470989938833129480) (lf 1138823)) (node (lf 160532187676709) (lf 6198817656675055681552) (lf 7231925402294775332890) (lf 160532187676709)) (node (lf 1564857) (lf 9371765731446508404766) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 88520215658510) (lf 16846119067) (lf 16846119067))) (node (node (lf 112711552835723) (lf 3260743) (lf 127552744914956) (lf 112711552835723)) (node (lf 11068316686594672459788) (lf 8043483061248158040088) (lf 8560090982201348735014) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 9371873823335123632168) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 945844442769276954) (lf 2105561) (lf 2105561))) (node (node (lf 14161436819) (lf 3309943) (lf 9224317870850037137422) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 6715326497336932417564) (lf 9076897070334237114436) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 7896044233139708969014) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1157552660737228868) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 819747495654899752) (lf 15570108436) (lf 120409073901723)) (node (lf 8254873627) (lf 8043681221830785957916) (lf 8254873627) (lf 8254873627)) (node (lf 103367511432038389123694614) (lf 9372026969911710318676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827243728991) (lf 7748272096877392019464) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 801717702841499660) (lf 11208351879)) (node (lf 96218610196615) (lf 7600833256674315042832) (lf 9076689881661633511450) (lf 96218610196615)) (node (lf 581699) (lf 7600977379558972555294) (lf 581699) (lf 581699)) (node (lf 14832853149) (lf 17248141326) (lf 14832853149) (lf 14832853149))) (node (node (lf 25840603766799) (lf 3277139) (lf 1098956382188765198) (lf 25840603766799)) (node (lf 96768768655502) (lf 7895963151853741735960) (lf 135251071254566) (lf 96768768655502)) (node (lf 14698537099) (lf 7895990184446622285868) (lf 14698537099) (lf 14698537099)) (node (lf 66528037642281) (lf 1157533966891794468) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1252047979033067543) (lf 3391869) (lf 10066509844) (lf 1252047979033067543)) (node (lf 65425170161715) (lf 7379454319987958022172) (lf 9076843034835289964626) (lf 65425170161715)) (node (lf 1522266157712302146) (lf 9150548930943806783542) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204310192311) (lf 1098987171535028294) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 1116988373153112110) (lf 9224065673668950442006) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 8855401011470265925660) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 1157502079175065608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056889) (lf 7231799291609604079624) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261111943) (lf 3244331) (lf 8559982881516640485388) (lf 110512261111943)) (node (lf 89464347826477860678582280) (lf 7379535378184181071888) (lf 7305658340891777351716) (lf 89464347826477860678582280)) (node (lf 116561924366468) (lf 7895990182247599030312) (lf 116561924366468) (lf 116561924366468)) (node (lf 6375989279) (lf 115459526115348) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198828687) (lf 3318163) (lf 9076491716680959082510) (lf 113811198828687)) (node (lf 11879702673) (lf 7896026202248525037592) (lf 9224263847445717893170) (lf 11879702673)) (node (lf 1679557) (lf 9150422825756193669166) (lf 1679557) (lf 1679557)) (node (lf 1117024664621220008) (lf 1157532867514368038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7896026205551489900690) (lf 810727102260609040) (lf 11006148628) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 7527055294175667142684) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 9150548933142830039098) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 15570313320) (lf 2056315) (lf 2056315))) (node (node (lf 86440483642843358226989070) (lf 1080973869248479299) (lf 7748434234160559046678) (lf 86440483642843358226989070)) (node (lf 16980091053) (lf 7895963155152276619294) (lf 16980091053) (lf 16980091053)) (node (lf 14564384981) (lf 1157540562082611208) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 9002749773083725561864) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7379454317793767399556) (lf 3350935) (lf 9002812825677532119052) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 7896161305839299887120) (lf 9076680879959936892964) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 8855274917277769089064) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 1157540563022135318) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072140) (lf 3342697) (lf 8560090969007209201678) (lf 82209907429036952849072140)) (node (lf 102816485367955) (lf 7896134288639582126104) (lf 108864805060676) (lf 102816485367955)) (node (lf 14027448519) (lf 9150548926545760272430) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011328954544) (lf 945853789087875122) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1269787) (lf 810733699330375708) (lf 1125997771565187092) (lf 1269787)) (node (lf 12416639157) (lf 8043600157037493141532) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 9298113886230101524552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139654890217658) (lf 1157562559563251828) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 8191210140627843072142) (lf 7822104113566684741648) (lf 9076743922658138800150) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 9297942726354516951070) (lf 17114325179) (lf 17114325179)) (node (lf 12765696389844770185298) (lf 738678858970333196) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3244303) (lf 7748524298456525225992) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 9463472261) (lf 3244315) (lf 6051171644292049518604) (lf 9463472261)) (node (lf 99517413499013) (lf 7379409277394614468624) (lf 97866870046746) (lf 99517413499013)) (node (lf 1548473) (lf 7822257243650597011486) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 738668406630522894) (lf 6241869901) (lf 6241869901))) (node (node (lf 112710479126669) (lf 3457353) (lf 135249326424076) (lf 112710479126669)) (node (lf 11611185293) (lf 6420178589958019465240) (lf 8560172046994641551398) (lf 11611185293)) (node (lf 119310502109321) (lf 9371900844932887904296) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 10805788698) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46732801155093) (lf 3424633) (lf 135249460641806) (lf 46732801155093)) (node (lf 134702859460787) (lf 7600770212876601507868) (lf 115462009143366) (lf 134702859460787)) (node (lf 14027448465) (lf 9371783759039157452854) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 17248583748) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8043618172539944263826) (lf 1116985074618228776) (lf 16375513108) (lf 8043618172539944263826)) (node (lf 138001528610995) (lf 7822338307344378200092) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415303) (lf 9372062999808240975958) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002893577273406) (lf 9076437670186895654920) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 9395404812) (lf 13356032135)) (node (lf 100617059360903) (lf 7379481334988652527632) (lf 9076743924857162055706) (lf 100617059360903)) (node (lf 11953868503918762827842) (lf 8043735266125826129950) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16980353229) (lf 88520752545812) (lf 16980353229) (lf 16980353229))) (node (node (lf 1215997190170869775) (lf 3391829) (lf 6124994650483552600078) (lf 1215997190170869775)) (node (lf 1450033) (lf 7895981166252251250712) (lf 7305793456577180106802) (lf 1450033)) (node (lf 14631403658) (lf 7896161321232462676012) (lf 14631403658) (lf 14631403658)) (node (lf 1621357445551554600) (lf 1157552658589745188) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 118207768879251) (lf 3506557) (lf 882790193923571732) (lf 118207768879251)) (node (lf 65425170161703) (lf 8043537106642709839900) (lf 9224471030620763357266) (lf 65425170161703)) (node (lf 120410819158163) (lf 9372026953419035902006) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440393833) (lf 1044950569250865185) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224602) (lf 900818886352986164) (lf 7305649325995941199894) (lf 990895282853224602)) (node (lf 8389107765) (lf 9150566931048665137180) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 141296371138568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105593) (lf 9076473698983914684424) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001325701) (lf 3506477) (lf 8560027917512914272268) (lf 92919001325701)) (node (lf 92919941079177) (lf 7600959357463881646096) (lf 7231925407792333471780) (lf 92919941079177)) (node (lf 1468220762355195970) (lf 9371729708147047514152) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 17114587355) (lf 2105364) (lf 17114587355) (lf 17114587355))) (node (node (lf 7600842271574581174410) (lf 3473761) (lf 7305649321597894688782) (lf 7600842271574581174410)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 9224317890641246437426) (lf 16174686381)) (node (lf 1679501) (lf 7822320302841473335342) (lf 1679501) (lf 1679501)) (node (lf 16174915757) (lf 1157552658723962918) (lf 16174915757) (lf 16174915757))) (node (node (lf 1253401) (lf 927820693310562320) (lf 945847186716147732) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8855220867485170778140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 9298140900131284402234) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732002907) (lf 1157560359734657128) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 86441664369572614550765582) (lf 1117024657037197379) (lf 9224173760060007530518) (lf 86441664369572614550765582)) (node (lf 4228341807) (lf 6420241643651337650206) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 17248092168) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 91268592222216) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403045515) (lf 3473729) (lf 107761535320076) (lf 10403045515)) (node (lf 8560118009301034107016) (lf 9298122862643030704144) (lf 9002902910864219226148) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 7822320299542938452008) (lf 57729796874311) (lf 57729796874311)) (node (lf 663585) (lf 17248206870) (lf 663585) (lf 663585))) (node (node (lf 97316511015049) (lf 3441009) (lf 7748515294555805351950) (lf 97316511015049)) (node (lf 102266662445202) (lf 9298113859841822457880) (lf 8560235113882099269700) (lf 102266662445202)) (node (lf 14966972559) (lf 9298239972726016966702) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 17248436274) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 981870486714081308) (lf 13153894420) (lf 50031738740763)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 9298239987019668127816) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2072701) (lf 630578715964833800) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 9297843639466133225488) (lf 134150485868566) (lf 270361)) (node (lf 12819226783) (lf 7822230222052832739358) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 882794047046451212) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 8560235080896750436360) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 13221601413) (lf 3391773) (lf 7748272099076415275020) (lf 13221601413)) (node (lf 98967590576260) (lf 8043492064049366286352) (lf 7748515301152875118618) (lf 98967590576260)) (node (lf 1515697) (lf 9150422816960100646942) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 801729253887852558) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552966797) (lf 3490125) (lf 675618010907705358) (lf 112711552966797)) (node (lf 4228243495) (lf 7600770210677578252312) (lf 9224254833649393369126) (lf 4228243495)) (node (lf 7969930299079227113608) (lf 9371909852132142661672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908935) (lf 1107974029354909722) (lf 1908935) (lf 1908935))) (node (node (lf 1243039680132481045) (lf 3539321) (lf 9224480000436622770190) (lf 1243039680132481045)) (node (lf 846777897163571364) (lf 8855148809891132719132) (lf 9003056051943247773766) (lf 846777897163571364)) (node (lf 16174948553) (lf 9371846809433940754486) (lf 16174948553) (lf 16174948553)) (node (lf 17114800375) (lf 945864784204152902) (lf 17114800375) (lf 17114800375))) (node (node (lf 1286173) (lf 837765192699297838) (lf 1126034055449444372) (lf 1286173)) (node (lf 1126004373065261234) (lf 8855364982673246896156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578693311) (lf 747672307484491784) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 40134926016521) (lf 3260711) (lf 7231799293808627335180) (lf 40134926016521)) (node (lf 26940786663461) (lf 7895990169053459496976) (lf 9076843004048964386842) (lf 26940786663461)) (node (lf 117111747322053) (lf 9150566932148176764958) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 90170758299668) (lf 6376087639) (lf 6376087639))) (node (node (lf 87420906365063) (lf 3359063) (lf 7748308128972945932302) (lf 87420906365063)) (node (lf 7583703087) (lf 8855220865286147522584) (lf 9002893911361545863218) (lf 7583703087)) (node (lf 51132458639373) (lf 6863008546213539004462) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175145129) (lf 1157559255659610148) (lf 16175145129) (lf 16175145129))) (node (node (lf 100615985488019) (lf 3408255) (lf 1098962979258581012) (lf 100615985488019)) (node (lf 101717107957927) (lf 6862963500321660567580) (lf 137454523727976) (lf 101717107957927)) (node (lf 117661972979858) (lf 9150485882748046737466) (lf 117661972979858) (lf 117661972979858)) (node (lf 136905775554793) (lf 14093918290) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 17044242358287) (lf 900822184887869498) (lf 9076536757075279380502) (lf 17044242358287)) (node (lf 12685107381) (lf 9372026939125384740892) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 738678858701897736) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 8559982879317617229832) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110511187435657) (lf 3227955) (lf 7748380185467472363532) (lf 110511187435657)) (node (lf 128104447402121) (lf 8855337954478412857360) (lf 97867541135396) (lf 128104447402121)) (node (lf 113812943986823) (lf 7896026211044618059816) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 141303753916436) (lf 14967038111) (lf 14967038111))) (node (node (lf 9346855575561) (lf 3162467) (lf 6567788565847425204238) (lf 9346855575561)) (node (lf 1466419) (lf 7822320290746845429784) (lf 9224416969833048768562) (lf 1466419)) (node (lf 13758931085) (lf 7822347324439237607470) (lf 13758931085) (lf 13758931085)) (node (lf 16107798700) (lf 17248337958) (lf 16107798700) (lf 16107798700))) (node (node (lf 84628054252200188107194376) (lf 711652308504789016) (lf 1125991174495322132) (lf 84628054252200188107194376)) (node (lf 3825655849) (lf 7379508363183486566428) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 9372062984415078187066) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243630651) (lf 16510099574) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 122606218076303) (lf 6198790635077291409424) (lf 107762206408726) (lf 122606218076303)) (node (lf 4228309023) (lf 8043555122140730982430) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 725157614727577612) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 9002812823478508863496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 24740957921293) (lf 3178821) (lf 8560181039900245147660) (lf 24740957921293)) (node (lf 7181131823) (lf 6198808653873847435288) (lf 9002956954059747770404) (lf 7181131823)) (node (lf 57729259970569) (lf 9150485872852442087464) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 738678859909857306) (lf 1827025) (lf 1827025))) (node (node (lf 7674638256168252850316) (lf 3539313) (lf 9076680867865308987406) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 9224317900536851087428) (lf 31339638579221)) (node (lf 5436465229) (lf 9371765743541136310324) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 1125997774183022642) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270064576834289691) (lf 837756396606275614) (lf 13288128532) (lf 1270064576834289691)) (node (lf 16711622825) (lf 8043618171436002656284) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 9150666037728258162766) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020102025499227422780) (lf 76974940848136) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319065) (lf 6420169578360718196752) (lf 6567779565245240213530) (lf 1319065)) (node (lf 516145) (lf 7379517371482252951582) (lf 516145) (lf 516145)) (node (lf 14967070931) (lf 1157540562351046668) (lf 14967070931) (lf 14967070931)) (node (lf 3277077) (lf 9224317867551502254088) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1106053) (lf 3326231) (lf 135249057988616) (lf 1106053)) (node (lf 1315079681447624741) (lf 7895909104260166680592) (lf 7748380193164053757978) (lf 1315079681447624741)) (node (lf 1056817) (lf 8855256897381701435422) (lf 1056817) (lf 1056817)) (node (lf 16846119123) (lf 1157559254048997388) (lf 16846119123) (lf 16846119123))) (node (node (lf 1207006483456327693) (lf 3342661) (lf 115458116829196) (lf 1207006483456327693)) (node (lf 1417261) (lf 7379400274593406222360) (lf 135250937036836) (lf 1417261)) (node (lf 128106595147973) (lf 8855364989270316662824) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 1157522971104264218) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 3211639) (lf 115458251046926) (lf 14161207443)) (node (lf 31339638464533) (lf 6346391615862070296604) (lf 134153572876356) (lf 31339638464533)) (node (lf 5436448785) (lf 7822338320538517733428) (lf 5436448785) (lf 5436448785)) (node (lf 136355885252788) (lf 1157533969039278148) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120409073885339) (lf 1080950779504255006) (lf 14093533204) (lf 120409073885339)) (node (lf 3959840795) (lf 7600959364060951412764) (lf 3959840795) (lf 3959840795)) (node (lf 103366625961301253300994070) (lf 9298122900026426048596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598973) (lf 6051171642093026263048) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 675616911396077580) (lf 11208302727)) (node (lf 161631833489447) (lf 8855193839290336739344) (lf 9224254827052323602458) (lf 161631833489447)) (node (lf 2105505) (lf 7896107270340352737310) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 1044923633766301710) (lf 14832853205) (lf 14832853205))) (node (node (lf 7527046286980775231620) (lf 3162451) (lf 945833992576466958) (lf 7527046286980775231620)) (node (lf 105015105872015) (lf 6420223625954293252120) (lf 9076743931454231822374) (lf 105015105872015)) (node (lf 14698537165) (lf 9372080988917983051816) (lf 14698537165) (lf 14698537165)) (node (lf 135255501095078) (lf 801730904430362660) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 47832447000599) (lf 3309947) (lf 891795194289242132) (lf 47832447000599)) (node (lf 1098981675520925860) (lf 6420223628153316507676) (lf 9224480031222948347974) (lf 1098981675520925860)) (node (lf 12470404365078758056002) (lf 9371900852629469298742) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905775308983) (lf 13288874054) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069837) (lf 963865983540813870) (lf 8559982887014198624278) (lf 51129237069837)) (node (lf 1548349) (lf 9150539909450900865052) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 134151224172660) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105473) (lf 1098953083653881864) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989886728962057) (lf 3522857) (lf 7231817308207136849932) (lf 1188989886728962057)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 9224480007033692536858) (lf 57727112241161)) (node (lf 954875284611965060) (lf 7379481348182792060968) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523604055) (lf 141299189956628) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198713999) (lf 3359067) (lf 7305604285601620901902) (lf 113811198713999)) (node (lf 7583703057) (lf 7379517368183718068248) (lf 108863597101106) (lf 7583703057)) (node (lf 1712333) (lf 7822257252446690033710) (lf 1712333) (lf 1712333)) (node (lf 136905372803241) (lf 801732003941990438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782145159) (lf 702640711203520528) (lf 891802890870751252) (lf 118209782145159)) (node (lf 100617327796375) (lf 9297933718055750565916) (lf 137455463252086) (lf 100617327796375)) (node (lf 48933972369429) (lf 8043735281518988918842) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812229816) (lf 1157560358258262098) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431771) (lf 1116994970222878778) (lf 9002758787979561713686) (lf 52231030431771)) (node (lf 12685058205) (lf 7379454321087469649950) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 891801246032773128) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 7305649318299359805448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7748434228663000907788) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7822347307946563190800) (lf 8560172045895129923620) (lf 128104447385737)) (node (lf 14430036103) (lf 7379535391378320605224) (lf 14430036103) (lf 14430036103)) (node (lf 778329) (lf 1157516373765963798) (lf 778329) (lf 778329))) (node (node (lf 44531361882121) (lf 3342691) (lf 7231925395697705566222) (lf 44531361882121)) (node (lf 168229171806259) (lf 9371846792941266337816) (lf 9224480020227832070194) (lf 168229171806259)) (node (lf 12322848423588720590862) (lf 9150539919346505515054) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161131920359472) (lf 1125991177113255974) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454294) (lf 927825091357073432) (lf 11945787412) (lf 972878685320454294)) (node (lf 3825541145) (lf 7379517370382741323804) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 9298086864632337252424) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067032763) (lf 17249026170) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191075032088930599054) (lf 7379382255796850196496) (lf 8560235088593331830806) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 7822203200455068467230) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 1157507577001721868) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244301) (lf 8560172030501967134728) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 9224479997138087886856) (lf 1204359)) (node (lf 99517413531813) (lf 6346391609265000529936) (lf 7305712378589747757082) (lf 99517413531813)) (node (lf 1564849) (lf 7379535385880762466334) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 141296773791758) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 86321394720901) (lf 3293511) (lf 9003056020057410568204) (lf 86321394720901)) (node (lf 11879686309) (lf 9297861658262689251352) (lf 97867675353126) (lf 11879686309)) (node (lf 128107132035269) (lf 7896161319033439420456) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 1157540563290570778) (lf 1777825) (lf 1777825))) (node (node (lf 945853788618670227) (lf 3342711) (lf 127552879132686) (lf 945853788618670227)) (node (lf 101716973740197) (lf 6862900449926877265948) (lf 9224471022924181962820) (lf 101716973740197)) (node (lf 14027448525) (lf 8043618185729653817398) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 13153894433) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073868947) (lf 837761894164414504) (lf 1099005860212703252) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 8855337961075482624028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243728959) (lf 8559928836122088685576) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 882782497342128140) (lf 13355835527)) (node (lf 11745435815) (lf 7822194185559232315408) (lf 9224263834251578359834) (lf 11745435815)) (node (lf 680003) (lf 8043699237328807100446) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 1157559254183215118) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789811215) (lf 3293523) (lf 1107963581577723918) (lf 43432789811215)) (node (lf 104465417232526) (lf 8855193843688383250456) (lf 137450094542886) (lf 104465417232526)) (node (lf 14631420108) (lf 9371765739143089799212) (lf 14631420108) (lf 14631420108)) (node (lf 62129453998121) (lf 945846092506480676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1252047979033116695) (lf 3416479) (lf 1098960780235292692) (lf 1252047979033116695)) (node (lf 30239992635415) (lf 7600815248872875294748) (lf 134154512400466) (lf 30239992635415)) (node (lf 1522266157846519874) (lf 9298122883533751631926) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16577650871) (lf 1107994370789785670) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 1135002771931029550) (lf 6125057705276382412822) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 9298122869240100470812) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571222) (lf 725157614459142152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056881) (lf 7748308125674411048968) (lf 1056881) (lf 1056881)))) (node (node (node (lf 84122371432581) (lf 3260715) (lf 84671790792716) (lf 84122371432581)) (node (lf 89464347826477860678565896) (lf 7822257235954015617040) (lf 7748380198661611896868) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 127554154201108) (lf 8523603999) (lf 8523603999))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 9224065669270903930894) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 8855256894083166552088) (lf 8560235103986494619698) (lf 16174686383)) (node (lf 13758931085) (lf 9297996778346138517550) (lf 13758931085) (lf 13758931085)) (node (lf 1007723) (lf 891803996489564198) (lf 1007723) (lf 1007723))) (node (node (lf 7896026202252887867526) (lf 819734301515366416) (lf 1098968476816801812) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 7600842270470639566876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 9371909862027747311674) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827377979499) (lf 17248878696) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664234464075638292494) (lf 1117002666804314179) (lf 8560090973405255712790) (lf 86441664234464075638292494)) (node (lf 16980091037) (lf 8043537107742221467678) (lf 16980091037) (lf 16980091037)) (node (lf 14564384969) (lf 1044923633363648520) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 9076536749378697986056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 7305793435686459179020) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 8855391997673941401616) (lf 7748524313849688014884) (lf 8560081976655523119240)) (node (lf 48933166964805) (lf 9150422822457658785832) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 1044923634303172630) (lf 729169) (lf 729169))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 97866064740366) (lf 82209907429036952849072136)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 9002902928456405270596) (lf 102816619585683)) (node (lf 14027448463) (lf 9298122879135705120814) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 11945787425) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 837755297094647836) (lf 891820483057057812) (lf 32437673631771)) (node (lf 12416639145) (lf 8855256896282189807644) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 8855401035659521736776) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144052860663316666) (lf 1126035157578367094) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1318945) (lf 7895891089861657165840) (lf 9224317875248083648534) (lf 1318945)) (node (lf 12819292335) (lf 6715425577628246376478) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 1157515273583230988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375377) (lf 8560181037701221892104) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 11074084997) (lf 3277083) (lf 6567680478356856487948) (lf 11074084997)) (node (lf 98967590600869) (lf 7526983229984559317008) (lf 9002812833374113513498) (lf 98967590600869)) (node (lf 1548465) (lf 7896044219945569435678) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 738678859104550926) (lf 8389369947) (lf 8389369947))) (node (node (lf 112711552868493) (lf 3490121) (lf 137448349712396) (lf 112711552868493)) (node (lf 12684992653) (lf 6641539518842936737816) (lf 107763280150566) (lf 12684992653)) (node (lf 128106595131529) (lf 8855401018067335692328) (lf 128106595131529) (lf 128106595131529)) (node (lf 876611) (lf 17248239642) (lf 876611) (lf 876611))) (node (node (lf 46732801187861) (lf 3449251) (lf 137448483930126) (lf 46732801187861)) (node (lf 134702322573477) (lf 7822131141761518780444) (lf 9002956972751445442630) (lf 134702322573477)) (node (lf 14027432137) (lf 7896107283534492270646) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 1098986072023400516) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 8043618172539944263818) (lf 783720897659125804) (lf 16509747220) (lf 8043618172539944263818)) (node (lf 138001528610971) (lf 8043699236229295472668) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441649815) (lf 9372026973210245202010) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889002893308837950) (lf 9224011622776840503304) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1098955282677137420) (lf 1122313)) (node (lf 12282355879) (lf 7527055287578597376016) (lf 9224317877447106904090) (lf 12282355879)) (node (lf 1459208065542299714) (lf 8043744273325080887326) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 14832738461) (lf 141297310679060) (lf 14832738461) (lf 14832738461))) (node (node (lf 1216014782356914191) (lf 3424597) (lf 6567716508253387145230) (lf 1216014782356914191)) (node (lf 3288719405) (lf 7379481339386699038744) (lf 7748515314347014651954) (lf 3288719405)) (node (lf 14631420042) (lf 9298122878036193493036) (lf 14631420042) (lf 14631420042)) (node (lf 1621361843598065704) (lf 11007172644) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 100615985504407) (lf 3539325) (lf 891797393312530452) (lf 100615985504407)) (node (lf 65424633159703) (lf 9297915703657241051164) (lf 9224480037820018114642) (lf 65424633159703)) (node (lf 120410953375891) (lf 9372062982216054931510) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 1044950573076250706) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 954862082686738484) (lf 7748371183765775745046) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 9298140883638609985564) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 725162012505718792) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 6567734519353361776648) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187370117) (lf 3522863) (lf 90169349013516) (lf 110511187370117)) (node (lf 128104447402149) (lf 7822320286348798918672) (lf 7305712384087305895972) (lf 128104447402149)) (node (lf 1468220762757849154) (lf 7379508369780556333096) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070879) (lf 134151224066068) (lf 14967070879) (lf 14967070879))) (node (node (lf 7600842271574581174406) (lf 3490145) (lf 7748371179367729233934) (lf 7600842271574581174406)) (node (lf 11879653521) (lf 7379535382582227583000) (lf 127555295051826) (lf 11879653521)) (node (lf 14027432133) (lf 7896107279136445759534) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 11140382753) (lf 16980222125) (lf 16980222125))) (node (node (lf 13745439023113) (lf 963849490866397200) (lf 1044926379994693652) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 9297942725255005323292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 9371927876426256826426) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732002875) (lf 1126027460996972648) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 87421577519247) (lf 1144046255204073539) (lf 7305793441184017317910) (lf 87421577519247)) (node (lf 4228341791) (lf 6862963501421172195358) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 1098966828892192776) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7748434226463977652232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171595) (lf 3506497) (lf 9002893890470824935436) (lf 1171595)) (node (lf 3959808045) (lf 9298239956233342550032) (lf 9076689887159191650340) (lf 3959808045)) (node (lf 57730333745223) (lf 7896107275837910876200) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194915959185433296928) (lf 1157559254720086038) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697043081) (lf 3457393) (lf 8560172033800502018062) (lf 114908697043081)) (node (lf 102266796662930) (lf 9371900836136794882072) (lf 115461874925636) (lf 102266796662930)) (node (lf 122609439662223) (lf 9372026949020989390894) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 1098976176418750514) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270046982769180699) (lf 1116978477548462108) (lf 1107993268392067092) (lf 1270046982769180699)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619420) (lf 6567671468958578475016) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 135249997512726) (lf 270353)) (node (lf 17114325167) (lf 7896017198347805163550) (lf 17114325167) (lf 17114325167)) (node (lf 16846135515) (lf 1157532865769537548) (lf 16846135515) (lf 16846135515)) (node (lf 3490065) (lf 115457848393736) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13221798021) (lf 3440925) (lf 8559928838321111941132) (lf 13221798021)) (node (lf 1368103) (lf 6420223621556246741008) (lf 8560172040397571784730) (lf 1368103)) (node (lf 1515681) (lf 9297996769550045495326) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 882794047180668942) (lf 6241820701) (lf 6241820701))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 738668406630416398) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 8043492068447412797464) (lf 108862791794726) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 9150566937645734903848) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908903) (lf 1157560354500165658) (lf 1908903) (lf 1908903))) (node (node (lf 1243039680132513813) (lf 3187075) (lf 738672804676943892) (lf 1243039680132513813)) (node (lf 9002857885867424759972) (lf 9150296715071022415900) (lf 134153707094086) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 9298086854736732602422) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 1157540566243360838) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 900815587818102830) (lf 6125012669280108625942) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 9298086840443081441308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116164807) (lf 88520082333708) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118619870) (lf 801715503818244104) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 7748308127873434304524) (lf 40134926082057)) (node (lf 31338833174565) (lf 9297942718657935556624) (lf 134150754304026) (lf 31338833174565)) (node (lf 112713432342661) (lf 9298140884738121613342) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 141298250317844) (lf 6376087631) (lf 6376087631))) (node (node (lf 96216999387271) (lf 3424599) (lf 82472901722126) (lf 96216999387271)) (node (lf 3288703017) (lf 6715425574329711493144) (lf 9076680887656518287410) (lf 3288703017)) (node (lf 1495245659191222340) (lf 7600878309163263246382) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 16712016073) (lf 1107975679092113444) (lf 16712016073) (lf 16712016073))) (node (node (lf 118208171532435) (lf 3441023) (lf 1107970178647539732) (lf 118208171532435)) (node (lf 101717107957911) (lf 7379472334386467536924) (lf 9224471042715391262824) (lf 101717107957911)) (node (lf 119860996235410) (lf 9371846811632964010042) (lf 119860996235410) (lf 119860996235410)) (node (lf 136905775554777) (lf 17248698450) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 34636696870935) (lf 918836583665786938) (lf 6567788570245471715350) (lf 34636696870935)) (node (lf 12685107373) (lf 9372080982320913285148) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 747686057956655112) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 84671522357256) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 3277107) (lf 91268860657676) (lf 110512261177481)) (node (lf 97318121808009) (lf 9150485859658302554128) (lf 9002812838871671652388) (lf 97318121808009)) (node (lf 14430052551) (lf 8855256902879259574312) (lf 14430052551) (lf 14430052551)) (node (lf 17114587343) (lf 137449758998548) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854093) (lf 3195235) (lf 7231871352502177021966) (lf 26939175854093)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 134152364916786) (lf 32439284441139)) (node (lf 1695823) (lf 7896134300734210031662) (lf 1695823) (lf 1695823)) (node (lf 16913105068) (lf 1098969579348983846) (lf 16913105068) (lf 16913105068))) (node (node (lf 119307280507017) (lf 783709902542848024) (lf 882803388063301652) (lf 119307280507017)) (node (lf 3825655833) (lf 7822230220953321111580) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 9372080998813587701818) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243499579) (lf 17248993398) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 105014031999119) (lf 6346364587667236257808) (lf 9002893895968383074326) (lf 105014031999119)) (node (lf 8523341879) (lf 9150359766565317345310) (lf 8523341879) (lf 8523341879)) (node (lf 16711884953) (lf 88520081440780) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 9076599799773481287688) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3195205) (lf 108861046964236) (lf 42333143965709)) (node (lf 163831125229612) (lf 6346382606463792283672) (lf 9076743930354720194596) (lf 163831125229612)) (node (lf 99135754527527676485877828) (lf 9298059825442386935848) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105567) (lf 747686059164614682) (lf 2105567) (lf 2105567))) (node (node (lf 7674638256168252850312) (lf 3178869) (lf 9224254820455253835790) (lf 7674638256168252850312)) (node (lf 33538661834789) (lf 9298140881439586730008) (lf 127556503011396) (lf 33538661834789)) (node (lf 5436465225) (lf 7822257255745224917044) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 1157562555134066738) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 900806791725080606) (lf 1098987168514752532) (lf 102814874558611)) (node (lf 16711622809) (lf 8855274910680699322396) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 9298239990318203011150) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498824769596) (lf 9076428662987640897544) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319057) (lf 6862891436130552741904) (lf 7231862351899992031258) (lf 1319057)) (node (lf 499769) (lf 7600878300367170224158) (lf 499769) (lf 499769)) (node (lf 138003676356819) (lf 1044923633632083980) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293461) (lf 127552476479496) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1138821) (lf 3375385) (lf 137448081276936) (lf 1138821)) (node (lf 160531650773029) (lf 8043483056850111528976) (lf 91269800181786) (lf 160531650773029)) (node (lf 96718788214909369626001440) (lf 9150404802561591132190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14698569883) (lf 1107974028415385612) (lf 14698569883) (lf 14698569883))) (node (node (lf 1207006484530069517) (lf 3162439) (lf 9076743917160580661260) (lf 1207006484530069517)) (node (lf 3020201997) (lf 7822122132363240767512) (lf 137449960325156) (lf 3020201997)) (node (lf 110514274869385) (lf 9150512894450206359592) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 882794047985975322) (lf 1810593) (lf 1810593))) (node (node (lf 12013756563) (lf 3252619) (lf 9002956941965119864846) (lf 12013756563)) (node (lf 64325524299797) (lf 6420178592157042720796) (lf 135253084520516) (lf 64325524299797)) (node (lf 7583965257) (lf 9372026952319524274228) (lf 7583965257) (lf 7583965257)) (node (lf 138554908508340) (lf 945863684692525124) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 120407194820755) (lf 1116979577060089886) (lf 1098993765584617492) (lf 120407194820755)) (node (lf 8254873651) (lf 7822320292945868685340) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151126) (lf 9371909876321398472788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549821) (lf 6567680476157833232392) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 738667307118788620) (lf 13355786375)) (node (lf 161631833538599) (lf 9297915697060171284496) (lf 8560181047596826542106) (lf 161631833538599)) (node (lf 9445588753034933305504) (lf 8043681222930297585694) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 1157552657113350158) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046286980976582788) (lf 3195219) (lf 1044913185855012878) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 6715371531134182948888) (lf 127554489745446) (lf 855780697969049742)) (node (lf 13893214347) (lf 7527055302971760164908) (lf 13893214347) (lf 13893214347)) (node (lf 1908841) (lf 882795697723179044) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3342715) (lf 945838390622994452) (lf 47832447049751)) (node (lf 1499191) (lf 6715371533333206204444) (lf 127557442535506) (lf 1499191)) (node (lf 12470404365078758056002) (lf 8043744286519220420662) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 17114783959) (lf 13288611910) (lf 17114783959) (lf 17114783959))) (node (node (lf 85837127537679366701088780) (lf 981880382318731310) (lf 84672461881366) (lf 85837127537679366701088780)) (node (lf 4094124085) (lf 9371900838335818137628) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 137449759055994) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056895) (lf 1107960283042840584) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92918464454791) (lf 3162411) (lf 7305604284502109274124) (lf 92918464454791)) (node (lf 57727112224777) (lf 9297978747454954586128) (lf 6567788577942053109796) (lf 57727112224777)) (node (lf 112163609419908) (lf 7600842277067709333544) (lf 112163609419908) (lf 112163609419908)) (node (lf 6376054815) (lf 107762944606228) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911367) (lf 3473755) (lf 7748326143371455447054) (lf 96217938911367)) (node (lf 11879702701) (lf 7600878297068635340824) (lf 9002902918560800620594) (lf 11879702701)) (node (lf 14027432077) (lf 7896044228741662457902) (lf 14027432077) (lf 14027432077)) (node (lf 132506789159081) (lf 1157522971909570598) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6715326495144419672198) (lf 711647910458277904) (lf 945846087204503572) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 6862972507520915324956) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995625029) (lf 8043744288718243676218) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302006923448) (lf 1126015366369067090) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696838159) (lf 1144016568389754938) (lf 7231925400095752077334) (lf 34636696838159)) (node (lf 16980091061) (lf 7600815249972386922526) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 1157533965012746248) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 7748371176069194350600) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7379454317793297612932) (lf 3522871) (lf 8560090967907697573900) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7896134284241535614992) (lf 107763145932836) (lf 128105521160329)) (node (lf 963883583378350214) (lf 7600896320263237877800) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 778321) (lf 1157522970835828758) (lf 778321) (lf 778321))) (node (node (lf 44533509398537) (lf 3211625) (lf 7305712371992677990414) (lf 44533509398537)) (node (lf 102816619602099) (lf 7822338305145354944536) (lf 7748524331441874059332) (lf 102816619602099)) (node (lf 1504253957957607438) (lf 9298113871936450363438) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16175145169) (lf 882803394304573490) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969822190145161576584) (lf 711654507528044572) (lf 1098976173398310932) (lf 7969822190145161576584)) (node (lf 8120639529) (lf 7822239228152575868956) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 7896161336625625464904) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204578660539) (lf 1157560360539963508) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843104918) (lf 7526956208386795044880) (lf 115458787917846) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 7895990176750040891422) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 725164211797442572) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 107761266884616) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 639588114242846732) (lf 1204363)) (node (lf 95119098552453) (lf 6420178585559972954128) (lf 7748434236359582302234) (lf 95119098552453)) (node (lf 1564833) (lf 7527109338470707314718) (lf 1564833) (lf 1564833)) (node (lf 1810525) (lf 725164211931660302) (lf 1810525) (lf 1810525))) (node (node (lf 95117487743109) (lf 3342663) (lf 9224416948942327840780) (lf 95117487743109)) (node (lf 11879686285) (lf 9371648634557661675544) (lf 7305793449980110340134) (lf 11879686285)) (node (lf 114912455598217) (lf 8855392010868080934952) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 1044923634571608090) (lf 2105553) (lf 2105553))) (node (node (lf 29139004497941) (lf 3375481) (lf 9003056021156922195982) (lf 29139004497941)) (node (lf 134702591025331) (lf 7379409283991684235292) (lf 9224480030123436720196) (lf 134702591025331)) (node (lf 14027448521) (lf 8855274924974350483510) (lf 14027448521) (lf 14027448521)) (node (lf 69827109511223) (lf 13154656324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6862900449933387776138) (lf 900812289283219496) (lf 1108013059601661972) (lf 6862900449933387776138)) (node (lf 138001394393267) (lf 9298059818845317169180) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804250415315) (lf 9298239994716249522262) (lf 135804250415315) (lf 135804250415315)) (node (lf 14093889002893577470014) (lf 78074452492296) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 945832893064839180) (lf 11208417415)) (node (lf 12282306727) (lf 7895981161854204739600) (lf 8560235090792355086362) (lf 12282306727)) (node (lf 1613893) (lf 7822347315643144585246) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1107974028549603342) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863553039) (lf 3342675) (lf 1125977980355641358) (lf 43433863553039)) (node (lf 855780697969049742) (lf 9297915701458217795608) (lf 9076897053841562697766) (lf 855780697969049742)) (node (lf 119860593524874) (lf 7379535393577343860780) (lf 119860593524874) (lf 119860593524874)) (node (lf 66527500509225) (lf 1044925284308811812) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87421443301523) (lf 3441021) (lf 1107967979624251412) (lf 87421443301523)) (node (lf 65424633258023) (lf 7822176177757792567324) (lf 135254024044626) (lf 65424633258023)) (node (lf 120410953392339) (lf 9371909859828724056118) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371592886) (lf 1157560357452955718) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 846764701413228684) (lf 1144009971319988270) (lf 6567779563046216957974) (lf 846764701413228684)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 1157503178686709768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105599) (lf 8559964864919107715080) (lf 2105599) (lf 2105599)))) (node (node (node (lf 92918464454789) (lf 3309867) (lf 6567779557548658819084) (lf 92918464454789)) (node (lf 97318121824421) (lf 7896044212248988041232) (lf 91270471270436) (lf 97318121824421)) (node (lf 47834058006599) (lf 9150368779262130241576) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 141302814277652) (lf 14967070935) (lf 14967070935))) (node (node (lf 7600770206283894702214) (lf 3408225) (lf 6567779558648170446862) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 9150404799263056248856) (lf 115460666966066) (lf 11879686313)) (node (lf 1810637) (lf 9371783754641110941742) (lf 1810637) (lf 1810637)) (node (lf 16980517069) (lf 945847192018108454) (lf 16980517069) (lf 16980517069))) (node (node (lf 7896026205551489900678) (lf 837748700024881168) (lf 1107975676205760532) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 8855419042361449857082) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 1099005863232700520) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798358) (lf 963883575726948419) (lf 97866601611286) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 8855193846986918133790) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 1157552656710696968) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 7231871349203642138632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403029131) (lf 3408193) (lf 7748515293456293724172) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 9298113855443775946768) (lf 8560181053094384680996) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9371783751342576058408) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 1157552657650221078) (lf 1056857) (lf 1056857))) (node (node (lf 82209907429036952849055752) (lf 3375473) (lf 9076599803072016171022) (lf 82209907429036952849055752)) (node (lf 102266796671155) (lf 7896161310237346398232) (lf 9076689904751377694788) (lf 102266796671155)) (node (lf 14966972615) (lf 9371909855430677545006) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867093) (lf 11946696754) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 927827290380328988) (lf 945863679390810132) (lf 50029859676187)) (node (lf 12416639129) (lf 9297978754052024352796) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 9150548940839411433544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 138555311210682) (lf 1157562559697469558) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 270367) (lf 8043465042451602014224) (lf 127553416003606) (lf 270367)) (node (lf 12819292319) (lf 6862999530218191224862) (lf 12819292319) (lf 12819292319)) (node (lf 12765696389844770185242) (lf 747686058225090572) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3408145) (lf 108860778528776) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 13221568645) (lf 3293467) (lf 7231763265011608305676) (lf 13221568645)) (node (lf 94569275629700) (lf 7822131135164449013776) (lf 9076599809669085937690) (lf 94569275629700)) (node (lf 1548449) (lf 8043618172535514284062) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 738668412871671822) (lf 6241869853) (lf 6241869853))) (node (node (lf 95118293049477) (lf 3391821) (lf 9076897039547911536652) (lf 95118293049477)) (node (lf 846773498580074636) (lf 6862900447727854010392) (lf 9002893904764476096550) (lf 846773498580074636)) (node (lf 128107668906121) (lf 9150548923247225389096) (lf 128107668906121) (lf 128107668906121)) (node (lf 23757406274) (lf 1098966830100152346) (lf 23757406274) (lf 23757406274))) (node (node (lf 1243022086335823893) (lf 3473785) (lf 9076897040647423164430) (lf 1243022086335823893)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 9224317901636362715206) (lf 134702591025317)) (node (lf 16174948557) (lf 8855337975369133785142) (lf 16174948557) (lf 16174948557)) (node (lf 1684412239320891446) (lf 1157559257807093828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8043618171440365453450) (lf 927836086473351212) (lf 16778215444) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 7896134290838605381660) (lf 138001260109979) (lf 138001260109979)) (node (lf 122609976631495) (lf 9372081016405773746266) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578889951) (lf 675614712372822024) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3162407) (lf 1107962482066096140) (lf 22541666230281)) (node (lf 819750800968704134) (lf 7600842263873569800208) (lf 127553684439066) (lf 819750800968704134)) (node (lf 1459212463588810818) (lf 8855401012569777553438) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16980353181) (lf 88521021014036) (lf 16980353181) (lf 16980353181))) (node (node (lf 1216014783430656015) (lf 3473749) (lf 7231799294908138962958) (lf 1216014783430656015)) (node (lf 3288719401) (lf 7600842268271616311320) (lf 8560172053591711318066) (lf 3288719401)) (node (lf 1679437) (lf 9372026947921477763116) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 17248321572) (lf 16712081641) (lf 16712081641))) (node (node (lf 118208171548823) (lf 3359103) (lf 1044919782924828692) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 9371702679952213475356) (lf 134155988795496) (lf 93694038668630720082395158)) (node (lf 119861130461395) (lf 9372080996614564446262) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445145505848) (lf 1044950570928767058) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224588) (lf 837769590745808950) (lf 8560027923010472411158) (lf 990895282853224588)) (node (lf 8389107757) (lf 9371927859933582409756) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 675614719553486856) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 7231817306008113594376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111941) (lf 3162419) (lf 9002749775282748817420) (lf 110512261111941)) (node (lf 97318121824393) (lf 7896107262643771342864) (lf 7748434241857140441124) (lf 97318121824393)) (node (lf 118211393167559) (lf 7379517376979811090472) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 141303619682324) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 8560027918612425900046) (lf 7600842271574514024582)) (node (lf 16174686377) (lf 8043618169236979400728) (lf 9003056040948131495986) (lf 16174686377)) (node (lf 14027432077) (lf 8855337970971087274030) (lf 14027432077) (lf 14027432077)) (node (lf 16913400012) (lf 11141390374) (lf 16913400012) (lf 16913400012))) (node (node (lf 84628054252200188107210772) (lf 981863889644314640) (lf 11140382740) (lf 84628054252200188107210772)) (node (lf 9076653868811560468630) (lf 9371729701549977747484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 9150666026733141884986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727731871803) (lf 16375881844) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122606218076311) (lf 5756068777307456864272) (lf 7748515298953851863062) (lf 122606218076311)) (node (lf 8523341883) (lf 7379472335485979164702) (lf 8523341883) (lf 8523341883)) (node (lf 14564368537) (lf 1107974028146950152) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 8560090965708674318344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 3522881) (lf 9076680866765797359628) (lf 1269899)) (node (lf 7181033517) (lf 9372026932528314974224) (lf 8560235096289913225252) (lf 7181033517)) (node (lf 57729259986953) (lf 8043681228427855724584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 1157560354231730198) (lf 1827037) (lf 1827037))) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 107761669537806) (lf 6493974569610265067656)) (node (lf 1482805) (lf 8855401009271242670104) (lf 9002956971651933814852) (lf 1482805)) (node (lf 999913480378695822) (lf 9372062977818008420398) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 1157559256599134258) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064574955225115) (lf 1144000075715338268) (lf 1126007667169984532) (lf 1270064574955225115)) (node (lf 16711622837) (lf 7822257242551085383708) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 9372062992111659581512) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227619388) (lf 7748263089678137262088) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1319071) (lf 6198808649475800924176) (lf 137449020801046) (lf 1319071)) (node (lf 17114325151) (lf 8043591150937750011934) (lf 17114325151) (lf 17114325151)) (node (lf 14832853147) (lf 891801246301208588) (lf 14832853147) (lf 14832853147)) (node (lf 3522833) (lf 9002956938666584981512) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 882795696314450053) (lf 3473693) (lf 78074720927756) (lf 882795696314450053)) (node (lf 30239724216359) (lf 7379454313390888255504) (lf 107762474844186) (lf 30239724216359)) (node (lf 2105529) (lf 9371783745845017919518) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 1157532865903755278) (lf 8389369933) (lf 8389369933))) (node (node (lf 7526974222789667537028) (lf 3440975) (lf 801718802353127438) (lf 7526974222789667537028)) (node (lf 34637770711055) (lf 8855148807692109463576) (lf 9224263840848648126502) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 9298239969427482083368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023623) (lf 1125988427864424474) (lf 2023623) (lf 2023623))) (node (node (lf 1237015) (lf 3219847) (lf 747680004065902612) (lf 1237015)) (node (lf 1098981675520925874) (lf 9297870667660967264284) (lf 135253218738246) (lf 1098981675520925874)) (node (lf 16174948497) (lf 7896161326730020814902) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672183) (lf 1044943976006484038) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 918829986596020270) (lf 6567734527049943171094) (lf 33537051025429)) (node (lf 1126004373065261210) (lf 7896161312436369653788) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 10805583892) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099733975230) (lf 945830694041583624) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1188972293469110281) (lf 3326247) (lf 8559964867118130970636) (lf 1188972293469110281)) (node (lf 22542605918217) (lf 6862999522521609830416) (lf 135250265948186) (lf 22542605918217)) (node (lf 117111478853765) (lf 9371927861033094037534) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604059) (lf 91270269943828) (lf 8523604059) (lf 8523604059))) (node (node (lf 113809185431687) (lf 3473751) (lf 9224047654872394416142) (lf 113809185431687)) (node (lf 3288702993) (lf 6862999526919656341528) (lf 9224254840246463135794) (lf 3288702993)) (node (lf 1495245659191222284) (lf 7896026214343152943150) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16712016041) (lf 1157560355171254308) (lf 16712016041) (lf 16712016041))) (node (node (lf 118209782145171) (lf 3506559) (lf 747687700647411732) (lf 118209782145171)) (node (lf 101717107859607) (lf 7822194192156302082076) (lf 9224480049914646020200) (lf 101717107859607)) (node (lf 119861130453138) (lf 7822338323837052616762) (lf 119861130453138) (lf 119861130453138)) (node (lf 136905641238745) (lf 1098993768604794962) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 52228882915351) (lf 927843783054745658) (lf 7231871356900223533078) (lf 52228882915351)) (node (lf 12685107357) (lf 6420223629252828135454) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 801729253485199368) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 9224065665972369047560) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110512261243017) (lf 3309875) (lf 9224119711366920847372) (lf 110512261243017)) (node (lf 128104984289445) (lf 9298059812248247402512) (lf 9076599815166644076580) (lf 128104984289445)) (node (lf 13490512007) (lf 9150404808059149271080) (lf 13490512007) (lf 13490512007)) (node (lf 14966972575) (lf 725164212468531222) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361898509) (lf 3228003) (lf 7748380186566983991310) (lf 44531361898509)) (node (lf 1378133375436881971) (lf 8043681219631762702360) (lf 135251876560946) (lf 1378133375436881971)) (node (lf 44535523106831) (lf 9298086850338686091310) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554572898476) (lf 1157559255793827878) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 119309428007063) (lf 810731500307120152) (lf 891810587452260372) (lf 119309428007063)) (node (lf 8120639543) (lf 8043591149838238384156) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 7822347338732888768584) (lf 121510330785989) (lf 121510330785989)) (node (lf 67627146502203) (lf 16778215457) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 122606218043535) (lf 6420151563962208682000) (lf 9076680872263355498518) (lf 122606218043535)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 9150562459341049888920) (lf 76974471151628) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293449) (lf 9224173752363426136072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217707533) (lf 3227973) (lf 9002902897670079692812) (lf 42334217707533)) (node (lf 163834346455084) (lf 6420169582758764707864) (lf 127554355527716) (lf 163834346455084)) (node (lf 99135754527527676485877768) (lf 9371846801737359360040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 801725399423000602) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252833928) (lf 3277173) (lf 108861181181966) (lf 7674638256168252833928)) (node (lf 29140480991253) (lf 9298239960631389061144) (lf 9003056050843736145988) (lf 29140480991253)) (node (lf 7583965263) (lf 7896044232040197341236) (lf 7583965263) (lf 7583965263)) (node (lf 139104664330421) (lf 891820483057057825) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 927828389891956766) (lf 1107994367903711252) (lf 120407060603027)) (node (lf 1531963) (lf 9150422815860589019164) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 9372026966613175435342) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599029) (lf 639585915219591176) (lf 16980599029) (lf 16980599029))) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 8560027925209495666714) (lf 1351717)) (node (lf 499761) (lf 7822239229252087496734) (lf 499761) (lf 499761)) (node (lf 16846151899) (lf 1157552656979132428) (lf 16846151899) (lf 16846151899)) (node (lf 3326229) (lf 9076842994153359736840) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 1204357) (lf 3408153) (lf 9076897037348888281096) (lf 1204357)) (node (lf 160532187643941) (lf 8855139796094808195088) (lf 9224119719063502241818) (lf 160532187643941)) (node (lf 1564861) (lf 9297978755151535980574) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 1125988426924900364) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 1207006484530167821) (lf 3211591) (lf 9224317869750525509644) (lf 1207006484530167821)) (node (lf 26941055082509) (lf 7895909108658213191704) (lf 7748434242956652068902) (lf 26941055082509)) (node (lf 114912455614601) (lf 9298086847040151207976) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 891801247240732698) (lf 1777873) (lf 1777873))) (node (node (lf 14161240211) (lf 3277175) (lf 9076743918260092289038) (lf 14161240211)) (node (lf 64324987297813) (lf 6641539521041959993372) (lf 137452107808836) (lf 64324987297813)) (node (lf 5436416017) (lf 7379535399074901999670) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 1044942876494856260) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194820747) (lf 783718698635870248) (lf 1108000964973576212) (lf 120407194820747)) (node (lf 67623924949019) (lf 7896107269240841109532) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 9298239993616737894484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872513900345000124) (lf 7231763262812585050120) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 747674506507747340) (lf 10134610055)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 108861986488346) (lf 100617059377319)) (node (lf 565315) (lf 8855337962174994251806) (lf 565315) (lf 565315)) (node (lf 16980353243) (lf 10805690382) (lf 16980353243) (lf 16980353243))) (node (node (lf 1171471) (lf 3227987) (lf 9529622542) (lf 1171471)) (node (lf 104465417232550) (lf 7379454317788934766616) (lf 134151559610406) (lf 104465417232550)) (node (lf 14698520715) (lf 7822203208151649861676) (lf 14698520715) (lf 14698520715)) (node (lf 66528037642313) (lf 891802896977936420) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1252047977422454807) (lf 3375485) (lf 1044917583901540372) (lf 1252047977422454807)) (node (lf 65424767508519) (lf 6862945485923151052828) (lf 9003056058540317540434) (lf 65424767508519)) (node (lf 1522263958689046594) (lf 8855401025763917086774) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 17114783927) (lf 17248600134) (lf 17114783927) (lf 17114783927))) (node (node (lf 85837127663781805736280084) (lf 1080959575597277230) (lf 9076491721079005593622) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 8043744272225569259548) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 725156514947497992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056893) (lf 1125974681820758024) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499207) (lf 3195179) (lf 7748326142271943819276) (lf 110510650499207)) (node (lf 57727649128457) (lf 9371765723749927010320) (lf 7231871364596804927524) (lf 57727649128457)) (node (lf 116561655931012) (lf 7822203205952626606120) (lf 116561655931012) (lf 116561655931012)) (node (lf 8523604047) (lf 108862456250388) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124955783) (lf 3490139) (lf 84671925010446) (lf 113810124955783)) (node (lf 11879702697) (lf 7822239225953552613400) (lf 9076689894855773044786) (lf 11879702697)) (node (lf 14832738501) (lf 8043618181331607306286) (lf 14832738501) (lf 14832738501)) (node (lf 136904835670185) (lf 882796797234806822) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7895918115861830975622) (lf 783705504496336912) (lf 1044925280483049492) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7379481341585722294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 51132995624981) (lf 8855401027962940342330) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854496202495295672) (lf 15570575464) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 927851479636181059) (lf 7305712376390724501526) (lf 52228882882575)) (node (lf 12684992669) (lf 7822176178857304195102) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 945844441561317384) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767399558) (lf 3391803) (lf 97865930522636) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 9298086833846011674640) (lf 9002893903664964468772) (lf 6789194545579406164104)) (node (lf 1646665) (lf 8043618178033072422952) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 882794047717539862) (lf 761945) (lf 761945))) (node (node (lf 82208726765350394861289480) (lf 3309929) (lf 7748434229762512535566) (lf 82208726765350394861289480)) (node (lf 100617462112403) (lf 7822347312344609701912) (lf 8560181070686570725444) (lf 100617462112403)) (node (lf 1504253957890424846) (lf 8855401021365870575662) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 16175145137) (lf 891810593559330866) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878685320454280) (lf 783712101566103580) (lf 1107983372787269652) (lf 972878685320454280)) (node (lf 8120639513) (lf 7896026204447548293148) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 8855392028460266979400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654890217690) (lf 1126034058066739316) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 8191210140627843104910) (lf 7600743184681767469072) (lf 9002956946363166375958) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8043564129339985739806) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 1157509776025010188) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211535) (lf 9076680864566774104072) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 80273610948740) (lf 3162395) (lf 5534662810227242549260) (lf 80273610948740)) (node (lf 99517145063557) (lf 6862900443329807499280) (lf 8560090975604278968346) (lf 99517145063557)) (node (lf 2105535) (lf 7600896314765679738910) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 1157509776159227918) (lf 6241869909) (lf 6241869909))) (node (node (lf 112709673787525) (lf 3424585) (lf 134149814779916) (lf 112709673787525)) (node (lf 12684992677) (lf 6198817661073102192664) (lf 7748515307749944885286) (lf 12684992677)) (node (lf 128107668906181) (lf 9298113868637915480104) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 1157552657918656538) (lf 1712289) (lf 1712289))) (node (node (lf 46731190542357) (lf 3408249) (lf 134149948997646) (lf 46731190542357)) (node (lf 103915996995749) (lf 7526983236581629083676) (lf 8560235114981610897478) (lf 103915996995749)) (node (lf 16174948559) (lf 9150422830154240180278) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 13154394180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8043492070650799079562) (lf 1080956277062393896) (lf 1126027458379579412) (lf 8043492070650799079562)) (node (lf 138001394393243) (lf 9371846795140289593372) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634616894) (lf 9002650693891923230728) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 1044912086343385100) (lf 13355901063)) (node (lf 11342766215) (lf 6715398548333900709904) (lf 115459056353306) (lf 11342766215)) (node (lf 46734412161093) (lf 7896161313535881281566) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 1125988427059118094) (lf 14832803997) (lf 14832803997))) (node (node (lf 43433863667727) (lf 3375445) (lf 6051207674188580175886) (lf 43433863667727)) (node (lf 104465350049934) (lf 6420241640352802766872) (lf 9224480013630762303526) (lf 104465350049934)) (node (lf 13826097290) (lf 8043618180232095678508) (lf 13826097290) (lf 13826097290)) (node (lf 1621361844068098120) (lf 1044925282161328164) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 100615582834835) (lf 3473789) (lf 801725399422943252) (lf 100615582834835)) (node (lf 65424633258007) (lf 7895963154052764991516) (lf 137453047332946) (lf 65424633258007)) (node (lf 118211795902611) (lf 9150666024534118629430) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 1126008769299300422) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084556) (lf 837768491234181172) (lf 7231862349700968775702) (lf 990879889489084556)) (node (lf 4094074909) (lf 8855419025868775440412) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 88519813005320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105597) (lf 82472499068936) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110510650499205) (lf 3326251) (lf 7305649320498383061004) (lf 110510650499205)) (node (lf 101716168335525) (lf 8043618164838932889616) (lf 9076545771971115532324) (lf 101716168335525)) (node (lf 1468216364308684866) (lf 9297942731852075089960) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070927) (lf 1318932) (lf 14967070927) (lf 14967070927))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 7231862345302922264590) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 9297978751853001097240) (lf 9002956961756329164850) (lf 11879686289)) (node (lf 14832738445) (lf 7600959373956556062766) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 1044926383820439590) (lf 16980517037) (lf 16980517037))) (node (node (lf 7896026205551422750854) (lf 900799095143686160) (lf 882796790993436692) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 8043564128240474112028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 9150566947541339553850) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827377979451) (lf 1108013062487457896) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798350) (lf 1117005965339246659) (lf 9002812831175090257942) (lf 86441664369572614550798350)) (node (lf 4228341815) (lf 9297915704756752678942) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 10805641224) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 7748380183268449107976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 3440961) (lf 8560172032700990390284) (lf 1155211)) (node (lf 8560118009301034123400) (lf 9371900831738748370960) (lf 108862657576996) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 7600959370658021179432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056849) (lf 10805755926) (lf 1056849) (lf 1056849))) (node (node (lf 79724190736521) (lf 3408241) (lf 7305793436785970806798) (lf 79724190736521)) (node (lf 100067639189650) (lf 8855392002071987912728) (lf 9224263857341322543172) (lf 100067639189650)) (node (lf 13893165199) (lf 9150666020136072118318) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 11946434610) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 963856087936163868) (lf 1044942872669356052) (lf 50031738724379)) (node (lf 16711622839) (lf 9371765730346996776988) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 9298122893429356281928) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139654822838458) (lf 5239505895649074839560) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 270365) (lf 8855121781696298680336) (lf 9076843001849941131286) (lf 270365)) (node (lf 17114325175) (lf 7379508364282998194206) (lf 17114325175) (lf 17114325175)) (node (lf 14832853203) (lf 801729253753634828) (lf 14832853203) (lf 14832853203)) (node (lf 3440913) (lf 9002902895471056437256) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 11074117765) (lf 3375389) (lf 7305550241306580729868) (lf 11074117765)) (node (lf 98967322140804) (lf 7895918111459421437968) (lf 7305793443383040573466) (lf 98967322140804)) (node (lf 2105533) (lf 8855274911780210950174) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 747686058359308302) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479093893) (lf 3457357) (lf 9224470992137856385036) (lf 112710479093893)) (node (lf 1433647) (lf 7379409281792660979736) (lf 9076680881059448520742) (lf 1433647)) (node (lf 8560262142083443769540) (lf 9298122875837170237480) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2023657) (lf 1157559254988521498) (lf 2023657) (lf 2023657))) (node (node (lf 1243039678521868309) (lf 3506553) (lf 9224470993237368012814) (lf 1243039678521868309)) (node (lf 134702859460773) (lf 8043492070646436053020) (lf 127556637229126) (lf 134702859460773)) (node (lf 14027432081) (lf 9150485880549023481910) (lf 14027432081) (lf 14027432081)) (node (lf 1684415537855774774) (lf 1126007669787672644) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8043618172539877081226) (lf 819750794189783086) (lf 1108019656671526932) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 8043708243428550230044) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804653068499) (lf 9372063014101892137072) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578889919) (lf 738665108095533064) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133852274697) (lf 3211559) (lf 6124994649384040972300) (lf 40133852274697)) (node (lf 1384489) (lf 7822203192758487072784) (lf 9003056027753991962650) (lf 1384489)) (node (lf 1459212463857246274) (lf 8855419026968287068190) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1826911) (lf 141297579147284) (lf 1826911) (lf 1826911))) (node (node (lf 1216014783430770703) (lf 3539285) (lf 7305586271203111387150) (lf 1216014783430770703)) (node (lf 3288719377) (lf 7895990173451506008088) (lf 107764085456946) (lf 3288719377)) (node (lf 44535388872717) (lf 7379508373079091216430) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 1098968479837356068) (lf 16175145161) (lf 16175145161))) (node (node (lf 118209782161559) (lf 3383707) (lf 10334978068) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 6420241642551826022428) (lf 135255500439656) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 8043681238323460374586) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 113643749955257345633878072) (lf 14094180434) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 1144014369366499382) (lf 90170020102166) (lf 1302559)) (node (lf 8389107741) (lf 9298239962830412316700) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 725164211529007112) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 7305604282303086018568) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001391241) (lf 3195187) (lf 6567788564747913576460) (lf 92919001391241)) (node (lf 101716168335497) (lf 8043681215233716191248) (lf 8560090981101837107236) (lf 101716168335497)) (node (lf 13893181639) (lf 7822239234749645635624) (lf 13893181639) (lf 13893181639)) (node (lf 17114587351) (lf 135250735710228) (lf 17114587351) (lf 17114587351))) (node (node (lf 1187857) (lf 3539297) (lf 90169483231246) (lf 1187857)) (node (lf 16174686353) (lf 7600959361861928157208) (lf 9076843017243103920178) (lf 16174686353)) (node (lf 14832738501) (lf 9150485876150976970798) (lf 14832738501) (lf 14832738501)) (node (lf 16913399980) (lf 11141128230) (lf 16913399980) (lf 16913399980))) (node (node (lf 84628054252200188107210760) (lf 702645109250031640) (lf 1098969576328445972) (lf 84628054252200188107210760)) (node (lf 3825655861) (lf 6862999529118679597084) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 9372026955618059157562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827243630683) (lf 17248977012) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 105014032031887) (lf 5829855753602429288464) (lf 8560172038198548529174) (lf 105014032031887)) (node (lf 4228309039) (lf 7527046288075924013086) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 1125988426656464904) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 97865662087176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155085) (lf 3547567) (lf 9224254819355742208012) (lf 1155085)) (node (lf 7181131821) (lf 5829873772398985314328) (lf 115459727441956) (lf 7181131821)) (node (lf 57730333745221) (lf 8855337967672552390696) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827033) (lf 1125988427595989014) (lf 1827033) (lf 1827033))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 9002893891570336563214) (lf 7674566190327676371080)) (node (lf 31339638579237) (lf 9298122867041077215256) (lf 9076743947946906239044) (lf 31339638579237)) (node (lf 1712209) (lf 7896026217641687826484) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 1157560356110778418) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064576834273307) (lf 783713201077731358) (lf 945864778902454292) (lf 1270064576834273307)) (node (lf 12416524441) (lf 7896044218846057807900) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 8855392031758801862734) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852675792889672658288700) (lf 8559919828922833928200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 6346382602065745772560) (lf 9076897045045469675542) (lf 1319069)) (node (lf 516153) (lf 6863008537417445982238) (lf 516153) (lf 516153)) (node (lf 138003542139035) (lf 945844441829752844) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178773) (lf 9076743914961557405704) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9597689991) (lf 3490077) (lf 9002650696090946486284) (lf 9597689991)) (node (lf 1324087980348211239) (lf 7600815242275805528080) (lf 9002893898167406329882) (lf 1324087980348211239)) (node (lf 1450145) (lf 7600959365160463040542) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 891801246435426318) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 882783596853755918) (lf 7527046280383705464964)) (node (lf 11142112670088899641358) (lf 9297870665461944008728) (lf 115459861659686) (lf 11142112670088899641358)) (node (lf 8560262142083443769480) (lf 9372026945722454507560) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023591) (lf 1157562553523453978) (lf 2023591) (lf 2023591))) (node (node (lf 30238650343447) (lf 3244411) (lf 801723200399654932) (lf 30238650343447)) (node (lf 1098979476296319140) (lf 9371657643955939688476) (lf 137452242026566) (lf 1098979476296319140)) (node (lf 1728595) (lf 8855392018564662329398) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1157552660871446598) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069845) (lf 927837185984978990) (lf 7231817313704694988822) (lf 51129237069845)) (node (lf 1126003273486450842) (lf 8043735265026314502172) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804116164759) (lf 88521021857818) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153061709118423230) (lf 1044909887320129544) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1188989885655154697) (lf 3424553) (lf 82472767504396) (lf 1188989885655154697)) (node (lf 57727112241189) (lf 7379508356586416799760) (lf 137449289236506) (lf 57727112241189)) (node (lf 117111747289221) (lf 9372026940224896368670) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087583) (lf 141298384551956) (lf 6376087583) (lf 6376087583))) (node (node (lf 96217938927759) (lf 3490135) (lf 6125012664882062114830) (lf 96217938927759)) (node (lf 3288670225) (lf 7379508360984463310872) (lf 7748524321546269409330) (lf 3288670225)) (node (lf 12249052440094493409292) (lf 9150404811357684154414) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15638012073) (lf 1125990077601628196) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615985488007) (lf 3539327) (lf 801730896981164052) (lf 100615985488007)) (node (lf 105015642841255) (lf 7895981168451274506268) (lf 135256305746036) (lf 105015642841255)) (node (lf 1744981) (lf 8043699252721969889338) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360920) (lf 1157559258746617938) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 34636696870927) (lf 963872580610580538) (lf 7748380190965030502422) (lf 34636696870927)) (node (lf 16980091067) (lf 6715371534432717832222) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 882794046778015752) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 6567779555349635563528) (lf 3252619) (lf 3252619)))) (node (node (node (lf 6198790635083801870468) (lf 3326259) (lf 7231925394598193938444) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 7600977371862391160848) (lf 7305793448880598712356) (lf 101716168319113)) (node (lf 14430101703) (lf 9297978760649094119464) (lf 14430101703) (lf 14430101703)) (node (lf 17114587295) (lf 738678859641421846) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854089) (lf 3260771) (lf 91268994875406) (lf 26939175854089)) (node (lf 168228903354419) (lf 8855337958876459368472) (lf 137450899849266) (lf 168228903354419)) (node (lf 52232104501263) (lf 7896161322331974303790) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657395039200477232) (lf 1107976778603741222) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 828750302635278472) (lf 837753098071392280) (lf 945853783786012692) (lf 828750302635278472)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 8855365006862502707272) (lf 134705007206611) (lf 134705007206611)) (node (lf 13946297033705294348346) (lf 16778535034) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 122608365592719) (lf 6715299469142098378768) (lf 9224254824853300346902) (lf 122608365592719)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 141296639574028) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3260741) (lf 9224263826554996965388) (lf 42334217805837)) (node (lf 163834346553388) (lf 6715317487938654404632) (lf 9224416962136467374116) (lf 163834346553388)) (node (lf 114912455614661) (lf 7822347321140702724136) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 801729254693158938) (lf 1810649) (lf 1810649))) (node (node (lf 10403111059) (lf 3309941) (lf 9224263827654508593166) (lf 10403111059)) (node (lf 64324987412517) (lf 9372026936926361485336) (lf 9076843027138708570180) (lf 64324987412517)) (node (lf 5436465169) (lf 8043618184630142189620) (lf 5436465169) (lf 5436465169)) (node (lf 138555110105300) (lf 891820489163980868) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 102814874558603) (lf 963857187447791646) (lf 1126008766681628692) (lf 102814874558603)) (node (lf 34638576115739) (lf 9297996768450533867548) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426781003799) (lf 8855401042256591503444) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 5534662808028219293704) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29140078370853) (lf 7600761199080276983824) (lf 90170288537626) (lf 29140078370853)) (node (lf 466993) (lf 7896026205547059920926) (lf 466993) (lf 466993)) (node (lf 14967070875) (lf 10805673996) (lf 14967070875) (lf 14967070875)) (node (lf 3211543) (lf 9224416946743304585224) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p40242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1477a4e038866330634a887912362362655c7af0f66108420b93cc90931ecc3d786d68f7b1eb420b8683084606d45b78e031caa066c74b8cab19821ef43dfc075001d1ef672a87ad082e1a0c21181b516de32ac6608e0303363a5c4db868d08421074a308ad1021a33e4000831d0f7a516c3df8f6905e62124365837d04fe0a0c03c8215148e011407e54618d12108c20e81630042059a715ce030f5a51847158b6ea8c31a0c211841703694e860da8b6e9c5738ac3d686890846107420b810501fe0c740b18e5519f204345684e2b9d2e066c72a4cc18f5a1a24211841d2742004c6918167021e2b42655ce030f5a108420b8eb9052a0a14655431b8636517c6608107001d330676e87ad0842103c0388e2b054a0a6c660545f882e103c9d8839a86371eb434486830846107420b831b00264e8400b81671caa06d46918ad1021e2dba18dcef50f5a107420b8eb9063633e4a2ec2fd1ca9516e1ca810505e551660388196a8af1ecc3d786d4915314ac3e0c001115223ac3e05455872a0632a29c1d3031d514634686890032004425047b58002010c3ec87b4a89f20d43ecc91b0fb1513600380050d06108c20b818f2897022c0da53ef8f5e1eb43018766907b20f49f78450a89301c40075447860e0822a22c7ad0cb61a42a21c6c30e8d2d0ea2183ab074e2d0aa21cb39076a2dfaa20c7a90b7218e433954398a2650e2a15d42b035505fe207867b03cd05ee0bf817b001d50fe0fb81b091a719cc4698556a87b0f0c0fb817d036150ee05680ab152150e621c8498832717442b54191832600340c854378a1a193c9a68691094650d62e884489be737c46f98424a69b188c31284489c7738ec71c8424999f2a640548ab4983f21b4202427d8d2a4d3413e4be1983e02b40558be0983f307c0548ccea867099c34d827090d721ac2025431841609c222cc459001d50be3ea88d6a85b1f3c488542b8ce6206449588cc988331841ef8c40a85307dc31980990365234e46688b1925622c23e9c7d311a619ca44cc3b50c3a0a2425f885111aa2262435c86b126b24dc49a47ff923a1ffaa13c26f0062127aa12c5d70e8920464828810a8470e4419f82ec9bd70e4419f82f28d8f1b1c3a34de99bd637a42124ec1859a0f0410582949d7f3afc7608424a84307e4a0986890849507e10583c10635507640f82890fa62142a0dc3c1059a10920afc1f902bd07860fa81e0a833174428994178872128271fce3d1c7e1092a0ac8eb1095504e0fc8164a8230f941ce540f83ea0f9c0f0540d920a1fa23c9c7a50c861e4aa05c1092289502634c927ca80f1e943c9540592562062a01c6e1080a23cc47a88709b2b241448f48b9926e22e244dc9371135236e46d86949ab720e4400c8eb10010616341867b0846103c0c2860b02060792635c6830cf60424082860a8ebb179c9ef47538d1a108c210809301f11d463d787ad0ea21d4c3ac875d1b2931a63d987b118d6318c3538c688ea31ebc3d694031aa61d446ad54038eae1d2c6a8488b9192222a3e5c83d0a561f2c456540185360a029ffc01f01994ff69c88834a7f74e1c40853a580d64e926c5c7b30f62362a9fcc7cb109d4fde3e58882a7eb1f1442653f38f9620f29f8c83d08a64fbe3e5888ca7bb10ac9ee47e7923a1f9a9f6c59d005e053a9f5c01304291eee3dd8224a7d3222c464883aa7cf005422247c390b61f0c9f2c7c100014f8e00a800e9a5f1ecc3d886ab0d5a34ba9efc42b27bd4f869ed84529b171aac3568d8aa7bf15ec9eec4530a564f6e443891d11494ec63d787ad27621d9a9ecc43727af21e43db93d58f6a00029e9c56b1a4520b642482050f7e20b29e8c42b0a924efa9e7c7cb10654ec630193b11e754f2e3d987af27654ede00c84cb08914ec63d793b10d06180c3d987b10d12108420b93b70dfe4df42b493cb279b0a5436b53cb8f661ebc26586d4a78710ac2944845a72221129dbc42b0bbe3d5c9e1852911461edc43c93b6a7934dd4451536980024da4104480f833605dc08d880f0fef246c3fb53c7833605da9e2c021001d4f0e2a68e50a783232445548df91be1a529dfc6950a52237e46f93bd91d622a29ddc7b30f5e4ee625186d4a76f10ac3d987af0daa12d42648f110a9210da9dac695106e247446d53b389921b529d8c7af0f5a105c20793af872e1da29d6c42b0a560b8c9d5c8ab119221729d4c23f04454e9e196938b8d2a4e2c17153a58032003a3ddc8370f76215c17153a3822239529d0c6890d06006c2b8539f8336046a9ced34910ad4e6e1958e74a733158437f5397865a0b8a9cac8df0d294e4e42a9391923620a29c7d38d27161a529c6c2ff05c11f8648d87e0a717237c9c4c8eb10b54e1e48287bca70b0a0c9a7827ea70703bc00f938180d6033a9bfc6971eb533d63888cf4a6f701ac9bd537d8f621ebc1898700a6f700ac00753798f7620dc10f53778f7a00029bac91b10f14dce112935da6ba20da9b8c69511c21f163e387c500014dbe013800ea6db081c9b5c00126d320a448d87b4a6cf066c043536580d64d8e00f800ea6c3114c9afc88726bb1eec3dcc7b900014d6e46d9359923a221a9abc695269a0a029aac90510914d4e3df88dd91ba1a529a8c59d0a794d3e34a934d9092241446e534b908e4d2648e88368a4b10ac29253478a0a4d1616086ab0dc1) (ReplayFast.packedGroup 6 0x1eb43d98a7528de2bfc0738d73006e3742a3bc22f04dd039e02480e68063108420e80310d3209ba073c7ad0f6629d40058009000651bc57f81f100ee327c01a82bf29023734a4187cf0fde03b407384ff014e35f422c9476a9070afc01a87ad0f621ecc6cb83670b8e07c43d1868d0d12202441f891102ae04746d6849f0d4a092439a821b0e1251e26d6c00b0012000c3d987ad0cf6108c2078459005635f46d681e9015630faa40c7ad0f6629d464f82bf28de2bfc01a800b0012000c3d88d9706ce171c0f880770f5e36643d1868d0d121a0c33d8423083a105c207801f00420094011806903d230fca4080ed0fde1f3c404891102ae51e4090811f0e12363c02a87350e6616a41a586a50dda1bbc24b8d891a0a10e429682e5013a065c0d854818f5a1ecc346867b09fe13d46be40498d7e0122a3fc1f102b203b4a3ec80912261fbaa3dc68d0d12108420e826f093e3732a3cc7b30f5a1a2433d841d081e16bc1a98d8f02460152a3bc7ad0f661a34210842301f629d434485071ae6515c2658498a8df51849fb94770f661eb43d88d97025a51bc098812f020203fc61f8bb91b1e0154396870f1d3605aca2f8d5690cb246419b87d510c951dea38947580de003aa39c93710c551c63448423083a00440b3546f8d06108c20b93f701fe06c29fbc423083a1a240b14e0f8f661eb434686830846108420b84a700e601d42528d9301f206cc0bf8d7d14ea2ee461f80ab02da383a9cdc57d1b1d202e46a880a8dc70ae43714f099e223c9c2368f4a9e0701cc014800e9deb0f642024edd876e06aa414c6ef105132ae9cd8cab1e0611d47844eb19dea3b7420e840f1ce60d2c7584c7d8f661eb463e86a727ed31f63d987ad18fa35caa36d469119551ae33987f19012244c46747d18fa21fc2476c8ed28d324dc410546782b234b40d5546390ae240e48e8902a8bb4eac16f542780da05fa9cdccab08f24e6aa0fc0fd14e94fde3568c9e98fb1aa463e53d38e1e363a9cdc46f1e3d37363d987b10d921eb46cb8aff193e35cc356803b1b993b8677b939b1dc14e8e210841d0d36099a9d0c70f1ce94d8e37793a2a6b7124c2224f15886e3b2671582069d630cac02a4e97809a013c36447f58faa1fd269ad35b0d29012634686890842107402494269a671a34211842100b603f2698ccc1086d236646c86949a5b2064495880691e71f444794d238dd60c8a68cc295109133e600893cc995737146e0846d1b99224647a889098c31ec43d7870096bf04440878b5e96df01140074a4788421074134826f00264d8a421c7d5108526de3448423083a058ca3089158202003a478c0ff001d220621c857081134dd444240558f5a1ec469987b30f5e1a2434186d5011201542df85c31a46346421c856890830b0c28486e290530ec43bd405581121ecc3d786d50dae1eb43418423082e20a402a8b6f013206d202ac0550f5a1ec469987b31a621ebc69a87a30d12108c20e8621076e1dec125892907fe0d941b387cd18c22b4447781670dc601742828d1890531eb43d88d330f5e34d434486830dd61bb49e9424b876e188439b877b121e0806495892881131ecc3d786d50dae01543d687b11a6634c469a87a30d06108c20b820118c20d94160884101121cdc48789110f9a1f3c49488f10dc619a4284877b148e0edc04993a08113092c0fe87b30f5e1b5436b87ad0f6234cc3448423083a16e42df85c30b8e34b46918d1915a214bc0b3946100a6003c0448caa849721043d687b31a62080463082c10f6234cc1b280550f461a24211841d10521cdc33585c70dc62b4447881670f9e00cc41f824a90831ecc3d786d50f5a1ec46998d350d121a0c37586ed1a4620ce264857090531eb43d98d3105821ec469983650f5e1b5436b80550f461a342118421122224543e787d111e22104371824b0a1200cc523809301f91f1e44193cf041108063d987af0daa12d436b828300aa1eb44db87b1046e33e437f87010a7e158417a820b10661a6c75a8201105220c43db87c7106a220421b82231d9120ce7588f0910660802715c8311a2323244404cf98f5a1ecc3d786d7083a105c6888f3f19f120ce41993f7086d34463d687b11a661ebc69a86ef1ead01563d687b11a661ecc69887af0d1a1a2435286a90d4e318468c80550dae1b5437f94670872125a02ac7ad0f6634c43d88d330d4e34643548c610d4a1a343448421083a01543dec26f06371a8424f405580aa1eb43d88d330f5e34d43d98d310d52318420e86d7283e33e43778ef50f7a1a9c68c80491c56094418d93ef1d2e3442715c7ad0f6234cc3d78d3519f21bbc7154eb99dea38aea2e8eb880ab1ef43d687b31a621ec469986a71a321aa463086a502120bbc3d987af0842107436b86d5041609c40248055001e022476047bd8f5a1ecc69887b11a661a9c68c87af28c61b5c36a8f1509b210e43d787ad1a6a1ec46998d230dda38ac3de4f158f5a1ecc69887b11a661aa4630841d082e3c5479fc20b064520363ea880c9e2b1eb43d88d330f5e34d467c86ef1e7e1a2434185671e2a348c2a58e54a8c71eb43d98d310f6234cc3538d190d52318435287af0d1a1a2436b9463092e519e3d887af0842107438086a128cb082c13454638f661ebc36a87ad1a621ec469986a71a3210e437f4f699cb21cc47264e979ed2)) (q (ReplayFast.packedGroup 6 0x1ebc3d687b31b321ec46cb813b1a0a1bbc05c8095187e0114a378aff06ce171c03b87a3083a103c08e811f00aa091c1a787090e66243c3e688190ea62ee4173806d001e041c38080468ea707c4310810d1db90b9e3418423082e06c2123c7b30f5a51bc57f8095187e04846c7811d0276341405c8247008a1a24341867b0846105c34f85ab0212003c035806d290e043471b81b91c1504ee3d687b301720114a378aff0276091c34f875326fa51d4080810905ce520448680548ea704ec05c87ad0f66025461f804528de2bfc3a9806f001e040417393631ce51d4e09d80b90f5a1ecc02287af1b321ec46cb86890d061bb46c4856b021251d218dcf691ca904ee123869b048e04ec34688090d120c6c09d80b9008a51bc20e841700be03bc18c813b017208543a9945690c707c4a33480981720114a3780651b9904ee3d687b3048e107420b8319063a1a6c128820b0dd632d409d880910c524363d687b10f66365c344867b1cea16ac9e948638f5a1ecc04a8c3f28de2bfc02a811f048e01143d88d970f5e1a2433d86a10d3e1bfc2b085a71b1e05349d048098f5e1eb43d98d99076a02e404a8c3f048e01143d88d9728de2bfc1b385c703e21e8c20e8417081e089c67983dd0566101443787cf12221ccc13987091aae0d3c1cb80ff07a301b4007413b8f5a1ecc123868d0d1212846b986a1195504e6489880881731eb43d9946f15fe107420b8017003202e463083190f5a1ec43d98d9728de2bfc00b801901721bac1b385c70f461084008841d027209c4352873712221f3c437890d0fae218c6308095187e091c10d82d90276015408f83d9066902e63d787ad0f6636643d88d970d121a0c20e84170171025674d80450f5a1ecc04a8b5f001e006400b946f15fe1ebc6cc87b11b2e1a24341841d082e0f4405c4b5f8cf6108c2078101020a07921e8c09526fa108420e801102724e8c138413b848e1eb43d887b31b2e51bc57f836703e21ebc6cc87a305ca089c6ab8cf307560f4420282b7056629d40468cb482730064008946f0d1a1a2471240959d3601143d987ad0f5e36643d88d97083a105c207809502760d3c09c800f002e0c6468286ef18c23ae209dc69f048d0256123869f0129011e3d787ad0f6636643d88d970d121a0c20e8417063a15ac023409580aa3a6c12380450f5a1ec43d98d9728de2bfc1b385c703e201dc3d78d990d06108c20e84170276003c00b8b5f06321c3c6828d8f1d62047404a81b106532ee4310810d1dba34b40aa4095823a1ebc3d687b31b32105c74d80450276003c20e8017063234141d88b5f00221ec46cb946f15fe0d9c2e381f10f461a34211842103a603ec53a809502aa390c7058db110120ca406f87cf1d7b21bc20240958f661eb474d80450276003c20b841d002e0c64682946f15fe1ebc0868bb9012a025c36e4eb18d1219ec19bc6a10b5d04ee3d687b10f66365c344867b0846103c19b870f1b1e04ec2d5810703c93a6e211806b284d0cde3d687b328de2bfc344867b066e03fc0838e750b56520a19bc67b0846103c19b81e496bf3bdc3d987ad083a105c00b83191d7a396417e8d04866f0474123821b0f5a1ec43d98d9728de2bfc1b385c70f5e36643d186830846105c2078b5f03621bac5dc87330c420edc486890f0fae1f344318929066e1ddc1e787490736355a123c0450f661eb43d88d971da23ac4037800f020203fc1238c3f027204ec02a8d8f0e5a1c3c74d8ef72762517c7b683871aad091e3d787ad0f66366420b8eb11da20114037800f01fe1a0c21181b117720edca378aff16be1bac080811d0f62365c1b385c703e21e8c210841d081e51e43e6880710da243c0ab87370e6600cc352870904de0d3464f8055048e3bd2a3cc7af0f5a1ecc6cc84171d623b44022806f001e03fc341842303622ee41db862128de2bfc5af86eb020607c403b87a30cf6206449481a90eee05b43a4860b1b252d7e3d787ad0f6636643d88d970d121a0c211841d082e040408180ff063a15ac0d88d051b122d7c3778e549d633b4402287ad0f6651bc57f867b0846107420b840f1ce201bc00794851d625224a3c831ca9131ecc3d887af0f5a1a2433d841d081e4df41a586ff00aa048c6c7852f0b521a742d54eb18f661ec43d787ad1a0a1c043d787ad0f6636643d88d970dde1a0c21184171d6152163d687b328de2bfc738806f008a3b4400787af1b321ec46cb86830846105ca408d050dde5214758ce551d620434082948783622ee2a42d46f1ce21eb43d98aff00de0114768800f29023182a41c1231b1d52063d987ad0cf6108c20e8417081e0c64a3cc2e7020a01540f2811f187d4d8e08f80549da351bc34686890842107400b80110032099c712cdcd28a2039e34c8498817315c419180479b124d8c682404581ce01140138e710f5a1ecc073946f15fe011405c8c3f017a35f432480bb19e60f74015801f005251ec3528027014e1ec46cb83670b8e07c403b87af1b321e8c3418423083a105c2079479023e1c2402a87350696243448787d70f9a208440c81cf02d206c45dc862102d63b746ab810d05ca3412022c7ad0f621ecc6cb868d0846108420780fb0046011c0228c7d0d92389476882a5053633ca073c7ad0f6629d4073867b003e103c211802103d230fc0118421054a33cc0548e2881cf) (q (ReplayFast.packedGroup 6 0x15c43f78aff0dd61f3c1b389110e6501b62ef805900ea06643d787ad0f6636640368d57032a1d5408280de80db177c02c807502d2011c08e80450f661eb43d786890d06108c210841d082e0374097816300da2bfc0878d89096213242b8937d279904be20b840f073101b6023811d008a1ecc3d68689084610740b18ddf00da2bfa073c41d081e0d2c34f834e81bf01640b487af0f5a1ecc6cc83b70c421ec46cb87a3083a105c2f688c30fae249c3bb86eb0dde0c7468240dd8bbe1ebc3d6876680b3011c08e80450f661ebc3d6867b0846103c0f28c3f00b2364c0b6863f1bce037457f811f00aa01b40868d0501be1d9c74f40df8f5e1eb43d98d99082e103c3a487551aae02e6172839a80db1eb43d887b31b2e0d9c2e387af1b320edc31081ef008a1e8c34684230842069c40c87cd100e23340ac86730066038ca0f4059808e04743d687b30d12108c20e80950f5a1ecc02c806d1b12043c71b40598f5a1ecc207867b008e047421181e5187e105c0de816b1aae02e46c480dd15fe043c02c874907390376023811d27ed02e63d687b3008e04742118689083a01b404ac16315fd01b63d687b3081e19ec023811d0846079461f86890242047c6c780550a5a1cac2d540598f5e1eb43d98d99076e18840f780450f62365c3d1868d0846108437685bf0eee24a43e68807119a19cca2b84a31afa13fc27d8a751ae603f469980590066327c57f836502b10176296856880a71ecc3d68015087610fc6b98d8900da0372023c7af0f5a1ecc6cc83b70c421ec46cb87a3083a105c02387cd1252014c414877b1a463412029c05328ad015e084800e80a71ecc3d687af1b321ec46cb83b7008e1f3449486210f461dec3768d890dd6014c34486831101014e02387cd12521ebc3d687b31b320edc31087b11b2e1e8c02980b91b11014e02387cd12521ebc3d687b31b3218843d88d970f46017402b809500a5015e02b8013008a1ecc3d687b11b2e1a34211842118fa1b247368dfd0042066c0318e8f01f201c447840958416212202ec05703fa011c3e688610f5e1eb43d98d99076e1ec46cb805d1a0a039c375809504c61ec43d686890d06107420b8e33063a15ac18d859f068e1cb204ac7b30f6231f43648e4c80bb1bbc1b0830880af011c3e687ad0f66039c375805701be1eb43d9868d008e1f34a2b80db1b121a2402e941680af1ecc3d680db1b121a24341809500ae15c2073c7b30f5a011c3e689290f5e36641db86210f461dea04ac7ad0f66108c20e868902ce2bfc0868d050d1a108402280fd14ea35cc6e68095041601e465a40df9ae603763d687b30d1a1084211804501fa29d4344841d02ce36c401b8afe81b71eb43d989290f5e36641db86210f62365c3d180b98dda1dea036c7b30f5a1a24211841d021e01b204ac7ad0f661a342108423008a03f453a8689083a36a401b806d82ce2bfa02ec0570d1a1a24073405390523412023c7ad0f6607bc02287b11b2e1e8c34686890d06108c2108807121e011c57f85c706ce055c0aa8033021e03f46c48a75006e35cc02b84a100a615c202bc43928ad014e37586a50e6d011e3448423083a058c48780450f5a1ec43d98d970f461a34211842101b6363c2dc804714ea03f405c805700b2327c36483651bfa393439a819b0129011e3d687b10f66365c06d8d8f008e341406f805306ca017464f40538f5a1ecc0238d0501b6363c3d687b30f46243c3d88d970b721a24211841d082e059c036801300a60c8c375873680db518420e87ad0f621ecc6cb85b90f46105c06e800f136e01b418e86eb0e650176211841d0d12059c01994610f5a1ec43d98d970b7223343f687af1b3218840f787a300ba01446b985070ce6510407586451b26029c61f812d02fe061c00740db8f5a1ecc43687af1b320edc0f787b11b2e1e8c09a8137187e01541ae83d9080a1eb43d980471a0a208c0f780450f62365c34686890846108420e816701b6037c53a805701f202e436480a71c9a37f40cd81c881bf01143d987ad057e0af464f8ec11969036e3d987ad00b2017453a82bf193d011e4368823100e1ebc3d687b31b320edc0f780450f62365c3d1868d084610841b0804715fe04bc33185b90b86363c6b993f7026a04dc61f805507b210140e880a701f229d406f87b30f5a1a2420e83f9057e036c64f81d100ba30fc09a941281bf1eb43d987b11b2e04bc2e18d730b72363c3318807008e2bfc1b0886d10461ebc6cc83b703de01143d18de3026a04dc61f805507b210140e882bf01be327c02e8da8825f1eb43d987b11b2e201c0238aff06c21ebc6cc86ef121e1e8c3448423083a1ccc39b816728c2058c029806d001e03760228e0f28ad02e602b805918f9025646688230f5e1eb43d98d990c4207bc02287b11b2e1e8c346842308421c3c02a8133187e191433981cb014e037407c8a7480db1eb43d887b31b2e04c40978d8f0e1e0152029c05300a231f2023c36103de171c0868154808b1ebc3d687b31b321ec46cb807728de2bfc0f885c706ce04ec68280470652011c05c87ad0f66025461f804528de2bfc0f886830846105c0d8816900da05ec123800f1aae249c0be83d30fae364c410863f0399091e3d787ad0f6636643d88d970276341437783b1017201143d1806d02f6003c6ab817d1b26184c3aa8776808f) (ReplayFast.packedGroup 6 0x32f63d987b10d1219ec6aa870d0e1634346a383430b5d31266748c490d52339a65ac4db195716046304ca18f661ec46aa870d2715321662e8ca10d3a3d8c6558417081e0e746428823068e1cac7938e291d2639c465a8c6b02123cec2f3857d1a8932d676c86a50ea2291c4248a5f18d132ae0368ca11ec61b2c34e8f27085232ac192938b1de132ae650869d1e4e3d8c3d687b10e5a15cc21486cb0ea21a0c33d8e931466167c3058f3b0966179c29584db27c1321634e87b10f5a1a2433d872d190a0bca650c421081e0a9c62e86a50d4638a43a884230d1a1a0c33d8421081e13bc01584b3095e033c06a860b03ca06142ce804f801e1194047804e98bb317434d8f4a98db0c949c5484f909e1d84434892498bb317434b8f4a98bb108420782a71c52105c1ce8c5d1ec63d2c34c8c6d1e4e3d6c26d8e930eba3cec08493bb0a7a15cc6304c85820204242d44c6d8ea21ecc3d884230d1a108420e840f096612bc63582f306a6009c067800f011e3a5c07e4c5d80da3d2c34c8f6318ba3b62630c42926c131763658f5b1e4e10a49d38ef0987f1ec43d68ccd199232e43868f5a91bf237c2954c3da8e2012c07e4bb58f661ec45da8d2f1a2a1aa468b4c1d850210a49a74bb99dc20cb41998e64976b1ecc3d88c5b18ba1a9c62a4b818026091a58fc751001e108c344841d028a012c0b3408b804e074c04583b095ff320c64286a718dd29d63d887ad18fa328252fc4230d12107411f82431d6a374400f801302c60192519ced91ce23bc41c2832b2715022e07f87510d06105c007818d01161cca3ebc7b10f5a1f5a4e9c7af192e362c6b749b79e4e39c47788581070a0cbc68447d78fae26dc386870b197926de3d687b10fae01543878cec9253009c0e980d4922b4fc411248618ea203540c4886092231a9c64a490d8ea21a2433d81070a7a065c0e985ae90c31d442118683083a105c20782f306a6009c0e9800f10c20332471c8e30d2923c6009800e90db009c0e983b1001e2186a25818c90931d443468689092e127c41ec01f27c5209e00c84448ea31ecc3d787ad0ea220f43b3475180ea1ecc3d786d70f661ebc4138849095613244248283082e103c1ce8f6310463c443a8827f084e4d3a424c7b30f5e20f625386d484fb0a6c13e4827894a1b52411ce9307123d8a410ca3314be02bc50947e997c22942034c1b9016e00049c387e880cf01a40018066903f07bc087836302b1206601b82bd00f251fa404c7ab26891fce16780f88fe319443d047ef8cae169a3ebccbf19ea33a224ec51d05ae03ea24dc49b0d0e12723eac5130c4a1a42370c7ab0dc11f3e28d80f88f9b0ae436f47b78dfa18b43c347558f5e0dd437c87428e6707dc0da4665884a0c2c14a45c3829e0524010837302cd16fe084853c8b730edc3bc45298cbe0fd434b87a087f300549ad43d18b961954286869081bb106420480dc8763009c06543658ce651b40e8436183e601ec30f81aa869707bc1d9807903550ca617f830722b90c6e00093fb02e50c261b385c705cf19cc3f88154848f008448a41cd8d2e0d4a0e5c83d0445072626581b180de02720d3c10707a1061e087861b10c505ee46a87f281d30b0c28480e88263188476e81310ef504ee2ce8146826f00542428444826324c4097c8d5103d037e34c84a0809301245da8b8102e22c7a024c049183a05b46a9404f809e03f206ec6a10549036e27784b28183040c9a8406d80da0e241c18efa812b1f54413406d9d3e0e147414059890a018a029c0310f621eb46ac86a918d901260b7816b187901161c4827e80631ecc3d686830846105c0228031036a2ee2023c0e7046900c6023811d0f5e1eb43d98d99076e18843d88d970d12108c20e805902d200c401980491b1202542df81ef06ce043c0ac8d2d034d012601880590f661eb40368d930c0a01d402386890d0601242b4811d0f661eb4344867b084610742078015001e007c01281e90b5230fc6c7812101290126304811d0f661eb43448423083a31ac0c28163187e012457f403180b21ecc3d6806d1b261824023811d0842107420b840f28422bfc0188c6b030a30fc024c11f01ce0152018c7b30f5a01640b4804900623622024c7ad0f621ecc6cb8421081e105c20e8047023a508457f83670b8e1a34211804501fa29d43d78d99076e18840f787a30d121bb408780db034e1f3440d8807121e1f3c0ac8737116600dc35285571ae610b425040318f5a1ecc210840f082e1074023811d28422bfc3468423008a03f453a805900da364c302807500a6003c01880c1006a012464f40c18f5a1ecc34684210846011407e8a75008e04743448dad2872515a018c7ad0f6610842078417083a0474a108aff0d1a108c02280fd14ea1a2433d8d731b9a00dc0188dc90b524e6c6e240538a7e1eb43d98421081e105c20e8047023a508457f868d0846011407e8a7500b201b46c9860513a603046b980371b52372403d852928ae228c02987b71b8221e421b40c18d121a0c21e856880db016403a8047023a1eb43d986890cf6108c210841d082e103c2ef806d0cc6199431d863f0c7235f461f8d8f03d2029c06080c9018e13bc53a8cf30b5216bc15b81070e12003c29d869f01ba508434b947a81bb011c08e81ef0f5a1ec43d98d970f461a243418423083a00cc00a80eb02c6)))) (q (q (ReplayFast.packedGroup 6 0x3522175c7ad0f5e1da463582f2836b19ec341868d009e029c07384f50ea21a2434f85a709661eb43d781650ed2182c257869b1e961ec40da8497093e10ec21c8f5b0046003c37f80ff0a5d059602780e70cf6029c344869f0b4e108420782ab0d361ec43d78a4705d608bc116875d02c90bae3a8867b0d1a013c05384f5095e1a6c7a58689036a127c21d8023001e0bac11a484991be3d6a21dc68d0d1210ec24b4523815a02bc50b40e78f5e1eb442480e7148e1da2073c04f0a462444053840f08420ab442480e70d2e29d407f891f13a62bfe14c8f4a94eb013c053867b0d1a13d43a886830c1612ca14cc7b10531297e3d987b115fd291e3d787ad082e103c1cc83970c121d9a519cc650d5235024e9c75108421074134826f00264f1248fc7510d1a1a2424b849f122b00549e24849809e1a2433d85230d2e244442485730b523b6433d868d009e029c27a87510966177c48a8f1f1e3610ac3e58221048608fc6e28b811d5124563a884291e763d2c3e58221048608fc6e88b811d69212602785231222029c2078421055a19ec34684f50d2e1ec43d684230e5a0d1c0f4805b10923c9a02dc0a70f661ec4211868d0842336c6738ce917ca02ac7a58a390f461a9c07d805b19a5148e2918f5a85734d3ca00429985320ae462686a7188522ae64d86a718e9148e344867b0b4e013c0538421081e0a9448888df0fae0c9433d868d009e029c27a87510f621ebc4d18ceb19d23b6479d82251076232425988ab0bbe148c29f86ed0dfe3d5a488c29b1db1221e3a88421083a09a45c0826e836b1ec40da8886921b1ecc3d78421082e0a5426886d491bf3c9c2bd8f3a836b1ec40da8d8b1221231e214844e910f06d46b686a918e521e634e840f083a0d3434c845b0b3a01545da8f4a90db0bd43804861918e235449e485388522452424cf3b0afa39c23e6d34910f51d863b09353123d039e3d887ad0d1219ec07342998f661ec414c478b804e1e2a028c05102cd013e02787cd0f5a1ebc3b4839527611f3620787ad0f5e013c3b48767082e1e26304839681cf039c2d4872c8ebb0ba45af81010e021d74297c6890d0615ac3d88f4b1e4e3cec7288f570a5e15343988d808ebb1a24341856b084610740b1867b0b4e3cb47a18e591cea3d942a6857d185e347408f8aec8a5f15ec2c08e68836b1ecc0da41658ea2003c3d887af0d121a0c210841d082e0bbc11a820f02c90a7e214857b115108ae1a1814e830b15f4630408b8fae3d4202acbb91cc63b841978ec4809f1a2433d829f009e041402a869b0d421a7c0458343045a16bc0c28e2910923d8c365867b0d1216bc7938f4b1eb63cec21480310af614ba0dacc931b1635aa045c0550d3e1a8434d829f009e04143a88e2900522124007808b045606d40c2875c80631ec43d6803118fa29d43558d748ebb1ec47938f4b1eb63cec5da857b0eba1c3464a8d8b1ad906d621186890d0619ec20b85a70b5e18140e98145031e51c40da408b820a1d44014800f05de1a7c35087b10f5e1a24341867b0842107420b808b046a16bc107818502cb50cc00a85690dfe0c8a02ac04f053e108420782a700aa38a434e81050ea213bc01588610965015614f804f020a01547148165068e1cac0c287888f471ecc3d88c488f131a5c7a58f271ec63cec36584290d2e21243a88a471ce215f43ae852f93a61d3446f4165820a1a5c3a88421081e0a9c3d887ad0d1219ec396808b0ae616a430284b30962059429d42b98d521aac66b41659e963c9c21484db020a21243a88a4708461a2420e8ed91ce2297c2298885123621e415c800f003e05946e884751ca2054c55342b99e4e10a425a843f1e223c24219429999de312c3568cd480ab108420782a7053e013c082875108461a34344867b083a01541a98e2903a6009c1d8800f0532169c61e814685331814a2640558842103c153829f009e04141798f631c52022c02a41858c0a14f202ac67b0d1216bc0b487b30f5e1e8c6d08f271db23d6c2148e710fae1604199829900aa349c69587890e9a349430281891e762ffc29581cf114a209448e88d5110e20dc47b8451268e088a045c1050ea2074c0138b1f0761013e14f875108461a34344867b0842103c04586a10d3a0a9c71484ef005612cc257892901aa033c30281850b56013a045c417081e0e6414f841d01161a7c15c8233069e14bc71442b9853e105c207839901163d8c34f86890cf638a438780290572169c3c5c0ff03a6053a3aec7b10f5a00c46c886a91931022e20b840f07320a7c21082a7011514be07f875108461a0c20b886c85731814486408b9c523d8c79384290d961d440458a32853f105c207839d18ba32147b1829f0d3e1a8435287b10d1219ec7148e931e4e3d6c41182b910920bcc1a1822d0b5e39c40298c690b0232f43548d4885731d44635810909663cec26d875c853f3d8c3658c850d4201b414f8c1d1e4d0a7e6428f6300da1b2c3508f271de210a46368ef1190a1a8479384291c521a7c7ad806d1ec61b2c10d8c5d0d4a105c207839d0d1a1a24297878b19420ae414f885310ee23e43e689b7a796125a3e6c7b10f4626dc3868d3908e21f324dbcd0f0d4e341a387cf5b0d1219ec2d789b68a5f3d6c35287b10f5e1eb4344867b0062356402a86a70e621c3c69d8f571a96212437f852f0b4d) (q (ReplayFast.packedGroup 6 0x1cd20d4c1ef035106960f781a4835707bc0d5478f8f4a1e3a3c8c7a50f211e363d2878c8863109c2184435884e10d2219c42708651dd63d3877488a310a422840ed83e603b20acc1f102b105560f8815482af07c40ab47778f4e1dda3bdc7a70ef51dce3d387728ef31e9c3bc46df8f561b7a424c8d5117d210646a88a0907f2354449482591aa2092000c869000120de434885e900721a440147fd90d21ff23efc8690fbd205646488148ff723243fd47e591921f923eec8c90fb9208e47a889e902723d444b4809922622ea3fcc91311651fce489888e8fe324ac44a47e39256219a3edc93711851f5e47588fc8f9f23ac40947c991d61fe23dbc9050fc51ece48e88e48f5f24743ed47a1923623ea34ac8e10d2919ce46b86728f3f2344339479d919e19ca3cdc8cd0ce51e1e4658672880b21cc202475d90e21012000c7c90001149e21585268a5710ac29541cf83da073a075c1f301d5114e214845283a307b40e847518a0a20223a5c7ad0fe11d1e3d787b68e8b1ec4a12474383f61fca3a0c1fb0f9d072600c81c88e7f006c22340e983e603a2387c7ab10811c362e8943881fb07ec07e40f783f603da07ac1fb01e903ee0fd80fa81f307ec07c41af83ee06ba0d6c1f7035906ce0fb81b283d307d40f441e583ea0792374c7b30dd1059e0fc816682c307e40b0416383f2058a346c7b10e8d1a263d687a08d071ec43a2467b8f621d0a24ec7b10e81113e3d8873e83c707d40f141e783ea079a21ec7ad0f3d10ee3d6879c88471eb43cd44218f5e1e1a20ec1fb0939105e314943c881f0f1ca1442eb849210144378913107d0abe171822b04fd0aa62028673285e21d214cc40510ee21d2117c2e3050208aea0a885a839701ac077809e82ff03fc0e9945881cf01c4494408b8552102c157406d8852072a02dd3591055015600a849e80a700b41154051a6be113a027c0210875011e2c084528063108420e8417081e1d4402780a700b600c402380510d321a8434e82ad04d209bc029834d004a004c02a800f020e1c34488839700da32e2028c67b0d1a013c05384f50ea2016c2978417081e011c3868399009e029c0458031045a08bc34f805b0ea2108c344841d02fe3d8c3878103028a0144007408b808e00c411b805b009e029c3a8868d0cf61c3427a89111db214bc14c822080a700c402d810313a5011e018805b0ea21ecc3d78421083a105c08480470d3608bc116800f05de083c67c8270808f016c08480310ea2108420e80470d3209a4137802511e1011e027867b0d1a029c27a805b0ea214bc3d787b30dae016c0848417081e0bac1ce82f10062082c4864031809e029c210840f01161a6c15580530062212457f403180621084207804f014e022c155805b0016011a029c08b0d363d2c04586a10cf61a3402780a709ea016c3a8852f082e103c018870d0732022c350867b0d1a013c05384f50d3e1ec4211817f00da014c7b18f5b1e4e3bc43658429194228cc0578c190d522f02018c2eb0116016c08488490842103c02780a705561a6c57f808b0d363d2c045805b02122124350867b0d1a013c05384f50d3e1d442118417081e00c43ae80af0a5e208c7ad817f073a32f463486ab1815022e02d804f014e108420e840f054a039c341870d087a1a6434e887912220d34045470d80b61ebc3d68417081e1da43b38607072d10f6027867b0d1a029c27a805b0ea214bc20b840f0732013c48880a708420a943d887ad00da33246668f4b087a1c349bf468381ce1a0c34c8f4a8d07016c02780a70ea21a3433d84f50a5e016c084840f082e0bac1ce82f3064a10f602789111db2089414cc837123a211c7b18417081e0e7441189110842103c05382a50f5e1eb46658ccd0e960a0209ec32506fa0bca073c421081e013c05382a500b6107420b80e705322444341869d069a3bdc9f78399027a3db214cc6a50842103c02780a7054a016c3a8868d0d12105c084868312220a6422e845b001e14e4a28843d0942004c68c46838d4a1084207804f014e0a94488868281cf1084207804f014e0a9420e870901ce0d3444389110532116c3eb48878e121a9435140e78e121a94210840f009e029c152805b0ea21ecc3d7868d0d12105c08489110d460a6422e845b001e14e4a28843d01cd011e081804690931a8434d87510d1a1a2424b849f00464f8a3d1c7310e291d763d98a5f0eba1ab43548d5e8ebb1ecc3d88d790d563582341caff0d1a1a244db452f8c0a12ca21dc103029d0bae9f7805a836b23ac483416591d6248209ec385187d039e25080132799016e02780e70d42244402d8573014e103c21082ad0d3a3d6c76c8f3b0fae10ac192937280b7013c05380e70d42103c21082ad0d3a1a643a887af0f5a1a2433d841d082e24440b2826904de0094009800f05d6016c2d5813d110e03fc1cb876900da30fa02dc04f0d422444053840f08420ab434c81b500b50bae211867b081e079c07f81e8836b013c05386a1081e108415689110f6233a43d98ce70d32115c66986a71e95059602780e70d422444053840f08420ab434c816508b62bfa0b2c04f014e1a842078421055a1a643d18f4a81cf039c34f884901ce013c05386890cf61a7c2d3868d09ea1d443d787ad0966177c0b28769036a08b417587b10f5a3d6c79d8f631de20e149d68d4b0e1a) (ReplayFast.packedGroup 6 0xf1ca1f53ab80e612c29d3c7211a114e8e3918d08a7431734341539b8b9214b42d553878206167c29c46c786f21b1a9bfc10d0b7605521abc3cf06ae307a9bec621040250143bc838903514d8e26484aea6c3176c1bd8166a6b70b5c07e53538b9617640a553518bb6058a0a6c6b70dd105260a4800b0299355e30184b1001a14ea413c4d9104d216e312862b0a751f56051809d059e03ea018c0311aad17ee01885fa871f00c41c7469180621f521e8c03107a119960188664884b00c4a1b44118062216a1d0c0310d210e7e018842486430e7c20383a0863f0c84208831ea69f0044013815b1e854d1e03a8396a68b4f5c21a521f8e2214aa3c4c7670f121da28a5c5df09b612ca7b6c4b509b612ba5d9cbb318752dfe0b68b7e91ff344447f4f698dea4f0c7b2d3c111fd23ae47593c29ec720dc1704f5b9d9210d27abc5df01b53d46213937090f3152443c4f4b86023b72584cb15023e2a1a53fcb09024229fa5eccb93185605ac69f4607820e181c0c74bd396062f640b78bd29e8703bc0304f3b84860882796c01b04293c9e1c4828099032f2464080ab14413c7e19582de9e374fe413f4f11a6d631b2784c5a506992ece6a8816b17653bee3f380b49def0d0c0a241cb8022072a77ac259054d3bc635684329dc3152421a4edda72a4e2416f4ed99a2210d2768c4b50bbe12aa762c42926e13ae603a860509613ad603784cb095d3ac61c2938a917f0cbc45f4ea98e121e3a74fc023002609440324e9380263a4a74dc7a111b1016601280589d2f08fc1104e9384a20852747c307040d396672c82e09d1708fc10293fd04413a0e1928e7585ea0bba739c2371a8139c62bd852a9cdb13bc7214e6b9116231a427c84f050139a625a84329ccb330421a482d905a09fa731c2010f3537062158dc098072b2c0908c02855f0e141574e59a7564f0a72ad35d0445394617282189c9b04141cc4e4380de13442574e3788da333a719c089118d333e4638ccf1109380e2368e029c530dbc3414e2583e61e7c3ce87d1027203ac1ff81589c3b002400280f901ee0b4c0324e0f877a06ca705c073001d37f600d84449bf30fc40f34de79c3638743484de38c0e041c29d4ddf81aa03346e8c2c901f937362bd84529b930da41a74dc59cda39ac2124dc18afe28ca6d8c5cf02cd36b61008c1e9b5315fc2934da1815a03aa6ccc32d0445365e08191cc9b270ccc1114d918ae6363e29f85389b1715cc29f85349b13181c083853c9b0318b42b84b5f85062d7a6bec8c304fd35e61cb876e9aeb104c20c831c9ae70ee41cb4d6d865e0b8a6b0d3e50f9e05d26acc1e501a9355e1e082c5084935566fc8df70849354e7458e890849352e37e876c9a930cb416f4d478a92455a187c30f072535162ea81629a830bd410b4d3b865a088c664c2371992085a69cc1450b9e169a699c325044534be2378fb89a5b0c2c1a94d2b8af61142435c86b0f21349695b810123b1348e18982ee84c3098418ac315042d34662ef93c29a2f145c3a14d15909a21744654c6b82120bca052c49318d5028605280050141343e9b582049a1b1db43b483ef0e9534261b7867a9a0f04241784d0584fe0d5611582e086a30d54204835099f30e0c9cb4cf588da10ca2bbc46b0aee1142679c297044933be121822299db120c2224ceb8a7e4f62674c333065a42ca669ccd30a7517ee2f885fb0d21339e947829b21e1336e2b08cd78a72334e0038448999f4dd42194ccba7ae10ca664c2f505bd32fe2338440997b487c2a69130997319ec3644ca18a9a149a64dc01500c532561978c3c990b14fc9e14c7d802a12142234c7586ce0aa2636c23d040931ae00a844698d30a6c632c33304491ffe3ff812a98bb20942024c4d89b606dc06a4c4b85360892193c331064e0aa2624c8230f3d30fe2ef852a987b0bfc16f4c1d88ce14fc2234bff85ea0df41764bb988da1142389c7150e261e941ed88b391661e425dac47508a12e0629f844896bf08dc10a4b1f88f23eda57fc7310de5225644a869494eb1114224846714bf14fc2288a47a7b6149a519c15313a704a440093e4936f1f1442e82de87270e34178438f871e0e4a49bc315049e085a495c30105bd0e4e1c98424925318d41e5873292431bcc3d08854923f0fb40f4491d81b2021248dc2f505c1244e0a9811492230bd4381490d88de1142483c57b0afe46c2482c5490a9a450247ed2670a96452a47dc245040923d611b820491e34ddc9ea9355272209fc104887186fa21c2475d3c110612396a2e852691c308dc03248df8a9621e246bc0d926ee1edc04248d585fe234616f88cfa7260822466c10106860bca465c38311930b8413f82f511870a0c10c48bf91b6240c38a48bb8a92149a459c7d31279228600d8448913f10ac0004897872a04141784895a782149a449c01b0431223e03880ff26dd221e3dc935908a121e62938877a79210da43ac485004a0182439c10105e521c617a82f090df1b7c434c8f30f3d1f2e21587ca8ccb0f04332481983de50aa3d6c50710310c260f88308826307bc098424b8f4e092a0c3c5c1030d14a63d6852890cf50ec667452f80ea14ba40fc5c1103d016600a80588b731e9c2dc48298f5220a2371c7ab0dc5217e0f78edc8f631ec4a21485b86e2506a363c7b10d8d10de21384368e6f1ea439b47358f52))) (q (ReplayFast.packedGroup 6 0x7366ed94e129b237c420d8415083e103468094e3287237b40e694dd16b20c946d3821f002620d4a6dd4e51bd150e6a7094e31bb653646f8841b03f6105420f840d03f250e46d3942b00ce37a4a6f94db044e5372a1cc21b1bb65384a6c8df1084e2d64a2787c32871539e3e182e2a873001c001815305ba50e46f754e5a6ea4e4421a8111040d0b7608682dca9c707ec0fc8237006a019c6d354e183f607d40fb81f913c62a0c54b81cd289e340456182331565531e003800503ea07dc1be816b031a3792a48c3e115c5513e0e6800700061a2c33e81fb03ea07e419281451bc2513c11b80671b4e1a7c3508e050b5e37d42c094c7006a2b6aa27c003000e07e40fa8325028a3784a2781cd29b237c4a708251041e369c6ed815300862afc3d7811329215386001800703f207d419281451bc253646f884270836105420f840d1bd2376ca6f8a9729ca049456d805d15b2044c9b654df821e04347ad544f83ea07e45e1811f154d07360e68dda9a03000c00281fb03ea537a0e6c1fb03f234040338da71bda536420d840d003a513c62a94e3154e090c6fd81cd29c6539468081fb03f2019c6d38ded29b20074a278c551be2001c001841b03ea10340a3805d15b2154c2a581131c0237dc55f938729c10176345868500b953960fc81f5152e001c00281f7031e2b740b68de4a9c734040fd81f900ce369c6f694d9003a513c62a800700061a2c0fa8685021e04340a98de1028e15cca71803518e201b42b4859d1be9538e345841b03f61a142068a53147e15a42b8859f29c30c4c1a64c5583f607e462a8ac3006a2902a27d4d91be2001c001868b03ea1a140fc8325028a378419581531bde0bbc18985711c02154c56c4d019bda001c001841b03ea107c0fc8ddb1a020c940a28de106560ccc6f78e0505de083c34b82689a0308dc001800503f607d40fc8d0113c62a5ca2794df852e02a40658dd8a89f53646f8841b082a107c206944f1b4e004c6f4821f107620d46889391086a044c103544f8086513c10f4d01846e53646f8800700061a2c20d81f5082a1a1420f840d03f2043c0868f5b1bd2004c1078da71a02054c2b48de1028e15cc2ce806d1be92d6601994d91be2106c0fd81f7083e07e44fe8a83006a2ca4a6d829729ba0c9411382671bda083c10f8ddb16b220ec0888ed8a9bb07e40fb8a8303ea2c340038003028a2d8c08f8de0a9b707dc0fa8b0d03f627f400180050196536aa6cc0070006001420d81fb03ea07dc20f81f90036005400c8ddb1b4e53644fe8b0d1506054c01a8de11652051413382270762536ea6f8b46a9b3005400c8da7081a107c20d8415003637a4a6d8237047a53646f654db802a00646d38ddb0036001c0018005083607ec0fa8415083e07e4a6d8153021a37840a294dd063228fc5f78c5304ce089c1d88cb729bf02a46ec54dd8006001c0fc81f5003237840a28325002a006c20d841f1dee50e4133898d1ca9536e00a80191b4e07e44b087b4a9b30064206841f0836105400d8de90436001c00194d9048a1a6c6fd54d99bb6106c20a81f9154e054c08694390632314aa6bc2e50631535623c846d1b851b76268806f0dba1d8c258549f8a22527aa69c4270f89034e00b829104310346068800901a553462f3852aa99f0a8c1cb54cd80e2074c0bf80ff299706343148732a993017c032851b0e85531e50b811f13d553161b48216a987019402f85cb0a360e82a3ec3670b8e055c2d8d47d01d516b62d886770b5953062e585a6a97f02a41ee81d0a97b0dac163822704dd52ee32f81e8a96f00840a754438212510c179940f07ce079c2cc94b6a88704241f694432973079ca5bc6530a7952d6147828b073d52ce2a493c98a4e4f2421a54b187de195ca57c7290d111d1e1e28746a95b01cc27784aea9571f6402054a98afa149aa53c511294b193c27a54a3802e1344148809e8e83008c009874106e6085a3a0c05f0e823a7aa50c3f50cbe079a667c46f199d527e16480c301f152762a49420a93719443b2843aa8db0fcca365499803611242588dfd0ba2193c311850d0741515e3269456a92f19646fc549582a20452a49c6330e65524643d8434a91f08641b88214a91b4f0c7b2cf6515fd522e009825f042d522623c8432a90f17242d7548581b20102a41c5190dd151ee009825128f55206960846f256951ee10a83c1042d51e62d2814aa8e3196c21e47df8fbe220aa37c46f086551b632d8688a8cf008c12b8234a8c3054c021545f88da10d2a2ec6030a79515e2e58690a8a30ef40c1943ea89b131c24083a0a8970daca20544387da050432c81e8a8830b341dd839ea87b154c21a543ba7861ff4456542b83f607e4011942aa87337b477b8de0a86f39ec0cd8e3ca857004ca15542f833636ba77bc1f503f23bdaa15c25100bd5086a108436a85322b42935427896a10daa12c7c10a4d50869e493c2a83f119c033541b8afa4f72a0ac39903194fee4158c6ca7ef006c1e286cd0e8e1122318c6d70db20f143188420a7e3143c16586e8a7df1b6c36b93e38a2a1ba29f0c65903c54f4e2e493cd8caa0e82758c6cb1d611cb608083470e5a1d9417953cb800e000c9ac87af2692114402182230ae60544192814aa78b180c25853bb87ce194c0c481e485db0c4c17641cb86563952035c06b01de00440e5809d2763) (q (ReplayFast.packedGroup 6 0xdc28394f582b253ce0cd80ec839f00d415f81cf02b153c608482f30e5216faa77c6fb173d53b63ce88090b0953ae0fd81f5141e0b0c60b4b7d83ea07dc60c816d16f92dfe0fa81f716fd53a60fa81f703f22a040b68a94987303a40cd815497632ec40b58c38a9cb05ac3108c3a953707d40fb81f9153605ac5444c5d823e0d6c62e81d0a9c307d40fb875b0e9e2eca60dc1f503ee1d345bfcb7f1835537e26580191d6a12c42128444a9bb0bcc17883ef29b70da41a954d98af63282a6bc113086d452e8a593c2920b1a7c34448fd920a23f29d8c62927611f063e093c2a98f10ac2138fe0a9230a1410254718856109c978545583de07cc040545386e617540b3544f8c5206ca04cc0992925512e1ba86fb0d1950e616780fca867158c2b283a0a85b1324258540589d212ca0b0c1610b9e175429a53ff87820c629fbc3c9058a0a529e9c4b10a1612ca9dfc77d0ed94eb628786e8a6cb1b649fb86daa68b001c00294529e13197c21d4ed986261c1275ec4cb0959037e33b867901be1192733c3e30432512c10b4e618a16216c29e93d30a75397e2ac84469c77152c9e14de7850a4e7c10487c9105d371600893649a63109c6984db9a6c6193c2584d9d88564efa693c10528a93406003809c996f07ec0fb80170139318e20d81f5081a07e401781451e12051a629c313042d30d62a58e4a97df106c0fd841f03f2119c23684791bea369c350802516b3019c030801304d12d1e342868f0cfa1a2c6f38077002212846d5847900b92b8e0fd81f5083e103406880cd00520a9a56ec1f503f2349c61a811f15e92b4e2bf93ac957f05140a4802f0b4d2a0e01480cc94b707ec0fa93fe902f205c78c4a499b8e11d47994a41a7d2231a51fc68b03f61a3c0fc805f00ce005424b49b183f607d44b0c02b09de033242fce210c0a3832427c46700c1205e3028e868de3106c20a841f081a35543028de4843f3a1c2378db6841f233c17041cd88de01720d4c2fd05c104ee0fa81f9020604ea0d2c1fb03ea07dc06580d10006128c04e40e18836105420f840d1aaa152c6f8405d8d1607ec0fa81f70d0a07e40028003000e53640e68017002203844fe89e314220694087810d14a628fc2b886fb0dfa1bac52d8a5d06ce171c1db8621041e01740c78a5702da06a47428db71cf2206ca6f942d048a1cda107c1fb03ea28440fc89e303ee27f420d8415083e10340a38a550242397c6d98e6716b2537a0e7c1391d79069620d81cd082a103420f80171c7600446d794d91c8a073c11e8e3f048a1a6c72540e1839a00441078daf01c200d420a841b002e107c2068e3b29b2069472241cf882a106c20f840d1c76069621381fb03ee4f546659391096a292410240e1a9b2083c0fb81f91506069430d80e0834b3914213934481c3073410794d91c8a03840fc81f5152e07dc541816d02d62b4c56e8017039e087c3b181a515c224c4097885e843f07e40fb8a8303ea2a5c070816902d62b4c20a840d0739073e20d84150d0a07e437585490646392455f86030de2108457040e183ee083c003800503ea38d40c7860501c106963a4876315c20edc3bb40e1841e07e40fb8a8329b2073434586850ad22b6430d81a5280a39247228541000a001c0fa8e35031a0df40c785df152e36740088daf03d6182472d86cb039e02a4070884f0c961e6a0e7c1f503ee001c002820f1c6a063c304818d03f22a5c001867d03f6103470480cd039e10f4a48420f839a5364107821e839f07e40fa8a97081a205ca3481cf0c962b8c3b29470843f07e40fa8a9703ee2a0c4b08011002e001c00289b1043e0634569816b1481087e0028003000e005c00889b103f207d454b81f71506258410f818f15ba05b4520ce7917de2d1a10fc9b103f207dc5418961043e29045f7c1132689290620d8415083e07e455f831905ca290472f8db32866106c20a841f081a07e45538b59848a08f46e2869b1cc129060fc8ac303ea2a5c4b0812515b64f543ec939114822d1c6dc83371d42090c1998ead0d2e3aea5a3d3d5272207ec0fb8ccb041212d4524c2830141290602182071b710cde345867d0d3e0cda4d8c1f912c236fc75293d50fb2010c11e824505bb3b1c34d8f06843f07e40fb8a83083607d420a8147028a017456c811329ae2afa107c1cd0022005ca6c8007000600140fa81f9041e087c6df8153006a399c0a38145064a26c477b82dd05fa3b924d8c5731b7e054c733868b083607dc342841f1d8e099c0368b291dfe043c2ce856918e10b760fc81f5028a0c9420d84151dee3b9418c89b1136d087e0028003000e073400b8011041e109c0fd81f700024f546658883272212d421a80a102220a0c104420f883607ec0fa81f7083e07e46dc8153006a397c0a2820f161a2ca413382270196087c5a3420f83f207d46dc81531cbe051401a841b03f6107c086820f18a62fbc1338227019632dc10fc0a91c25083e0fc81f5028a106c0fb8415083e0c6477b82e504ce06346318bc302d639e20e6d4d9083607ec0fa81f7082a107c2068df129c207345088b0d29c62f0c6ed810d29be2fbc1078de8839b5384a6c8df1084e106c0fd81f7082a107c2068ddb039a531c4fe8b5929c6369c00994db27a907366ed94e129b237c40fd81f7039a27f4524944f021e04345208a3f05ca37bc16e8ed910b9) (ReplayFast.packedGroup 6 0x4bc0d081fb149e07e456a95050d16106c0f594fd029a368c34686a5280635343d886c118ce019c01a8dd2829b5414a7e8131025e06840fd8a4f03f22b540fa8c1503d607dc9df951300921e94a918d4d058603a414c86670b8224cc6a1877b0dee3542098c12f034207ec52781f915aa07d460a950503d607dc200835b06ce0d7c5b08bb119fe1c74024864b029a1be437d8bb31a8618842e0810f0ef604c4498807900f61f4c6578bd90a121b446a6414d83f22b541b38bb106b62d8434593a6825f07e456a868b0dd604bc1ad836716c24e9c5d8412f882a1a1437582891aa210840fc8ad50d1619f420d840d025e043c0868d4319fe15ac18e810918d614f4a57876e825f07ec527814d195e0af40d081f915aa54140f583090cda199c2e3834b176204bca7e8404861307ec527814d195e01e415e81f915aa541434581f503ee1a3c3d68d37061219a430f861b28fe2f646a18033006a10e463386bf09410c260fd8a4f03f22b540a68caf0f5a34dc03c82bd0dd606840fa8c152a0a1a2c0f5834b10c6206c09780350272319c0aa86c703762ec43d4840485130c245d886ed1a861bbc67f81f915aa0d9c1b081fb149e05346578079057a1bac0d095050d16106c20a8685064615c40fe8439051234dca7b885086131bac0fd8a4f029a32bc15e83091a9a1e9c0d081f915aa5414345841b03d61a34a7e87b10d82319c69b836329ee10121b0c6eb03f6293c0a68caf057a0c246a6807903f22b54345841b03ee34fc050836117621a343d886c129c6319a1b0c1fb149e140c0a68caf00f20af4375868b0836105434286ef0dda33fc6a183230ae207f42168898829b1bac0fd8a4f0d16106c20a83af1766053415f82c318ce35343d88bb10dde3cfc67f414d875e2ecc31081fb149e0c246a686d11a7e140c03d814d102612f20a6c1fb149e0ebc5d983091a9a1b4469f807b034207e456a868b083610543478685083e20741b08753021e33fc1918d43042215c40a68444861318843d381a103f6293c0fc8ad503ea3054a82868b083607ac0fb83090a122ec434694fd0d4a1c3c47b88f911e605ec14c952506b6319c5b086c70e3a34dc02485c50c961e7a1d7c1a103f6293c0fc8ad5082a1a1436786d30842353469f82c30a1201ec30f83af103a06ac0878d4307f6043467f43fb8d0a1a2c2b581fb149e07e456a841b082a0c8c18e820b18ce1dbc5fb8337021200d4a7895091762537408e947c875f07ec52785090586542a0d0d50507f60ff41d981a1075e06741db8caf19fe35443678d4d2a5207ec527850903f22b5434580ed28fe05ec2e085c711ee350c5d886e10d4a512aa94ccaf19fe07ec52781f915aa106c20f8033006a00dc6338d3704161afc13855278ef6140c731540385861424a0153a383ee07ec5028b792a0a0af41618b410d9e2eba685c6130ee530de3668c1a90d31424434870e8fe3140c03d879b0fe212f2071c1f503ee54149df8c37116e05b468580490c7a1e940fd8a0f0c2a53a437581eb0dee1be46088bed0b82043c1af80e2916f541461b94e9277e1bac0fd81f503d607dc4fd8b0b1a1618fc02487a527461bdc37c8b7516ae183c2e0835f0222038e72d85e70aaa541c45b88b11bb620343cd80e302b14e8e0fa81f716160f8431f81fb13f653a4345841b03f22dfc60d86130ee6249c497893511e61e3c38486830d4a1c3c5bd86c30d824e8c5934c37a77e1baca82868b083607ec0fa81f703f205bc0b889f314ee342c024875b0c7a0f5461b8b1d07561dd4493892f126a23cc3c787090d061a943878b190d861b049d18b00986f07d40fc81f714ee1bdc37c8b13160e044472d4baf83ea07dc5d7816b186d295ea82868b08361a0c54d81fb03f21b0c36080672a4e373c01a803b14ad549e0fa81f7166205ac5e555239a9e548aa92c03506c603b40d08298aa471a2c20d868303f6293c0fc8ad50d861b0463393a380ce00d46e74d4f8d1e107c39c86e89a1719f4206871908752ec6a828bb11a9d2fde20d868b082a0c742df93a318d52ecea8281f503ee2eca5d8c1f503ee2ec25b0d50503ea07dc6858bf702da2d82a90c4f50955547e369876caa3b07d40fc8003000e051aa8dc06f0961546634586850ad5545e3b789058cfa103448255158b3614f2a89c67d081a10f2a88c41f081a0aaaa87c68f083e1034374869b054d543616186deaa1723cc36f550983ea305420f840d014e02a41558cc690df0b0c284886e98eb171c63a4337821231ac29e8343066d541e03784d1096154160fa81f703223a42a81c71d0e015406189856aa9ff126402e54f584c6085261cc2970195070e40687f529e903a60e1850905860aa4202819f034605ec40580e9037205520e1c2c303850c2616185c706ce0edc18481c3838607040de840502f6202c61c4309876e188428482c30b8e0d9c1548673037e06ec3fa80e903360c22a7ec1f5182a07dc1f083d900921c7468554f7901605ec2e294f6a9f31a2c0fa836306be2f2c5fa86fb0d8d53ce345841b03ea24fc499878f0e1219ec37586f729f11c6e33e840d0e361a22684c71d0091073e1b182bf006a10140e7817b29e51dde0fa816b03f628641d4868b08361d543418d0929ca30ec35286eb0eee24bc479870e8e3b19f4206871d0d1153ee20f840d054d53e63bb8c3aa9ef))))) (q (q (q (ReplayFast.packedGroup 6 0x9ba0dfc1f501d219f4206863918260686392868882631a3c20f86e881c703a4a82868b083607ec0fa81eb03ee07e4098816d0c2a05bc5078a95183206fc07186c70d1a1ec460586a50342305ca7585c50f561c3c47b94f70fa60d6c31e8d0916c1038e0df80e92a0a04c40b681f502de3064347841f01c653ac0e0c6c30dd1038e37581312a0a03a40b7816d03ea30640718b7f076e18543bd892f11e6249c49a81f7277e544c0248c1b0c7a06fc0fd8a0f0d16106c0e083f70f1e1c2434186a50d8606843708c1683831bac098950501d205bc0b681f51832038c5bf83b70c2a1dec49981f7277e544c02487a5037e07ac14c81c107b62d820e0c7a503ea07ac20f840d05320f7c1b08bde837f03a4a82813102da07d40b78c1903f22a540fd8a0f0c2a07dc5e08035037e1bac9df951301c601245bf8c1b076e1dec4968139103e304437d8bed021a396a0dfd50501d204c40b781f502da3064345841b037e19ea0d0c5090a0e305c3608c0a826303a4a8281a1116e04c420d868b037f1a5c34641a183ea07dc5be8171163504c6074868b083622dc33d40e9aa0a1a2c20d81fb03ee03a45bc8a0503420afc1618b31175e04c45d887b10d86353c341413181d20684a8281f716f207ec50282c3175e04c415f8b31056e2d3c1ff81f5162e07e4544841b081a171c0df8157023a047c0908b69174e089c3958352837f03a40d093a3176607dc0fd8a05057a2d04a828b7905862ebc3688b930c3a0ff44038201037e1de20dec1b9038251ac0ab413183ee07ec50282bf166207e4544868f083e00dc0988b88834307d40fb80e90342029c58b81fb140a02a4a888b4e834307dc0748b792a0a07d44b881a10e92544c024875926e106860fc81f701d22a240fd8a05034200d45988037171200cc345841b0d1e107c35f87bc83430ea40e781f701d22de40fa8b1707a607ec502868b083607ac075817b034206f45d8867b075e1d549df8b5d1b4a0e9420241bd83ee07ec0748a05039e07d458b81f915121a2c33e841b081a51f408e811f02422da45d3834f06a60cdc2d541a183ee07ec0748a05039e03ac3f5893502f62de40fa8b1707a607e454495050e1206845d8947d023e04840de8b69174e1e3c394804883430ea40fb80e916f207d458b83d303d60ebc1ec8405074a2d7438c81a087b307dca8281f50f4a1c6402443af83f207dc0748a8906b60d7c5b48b5d0e3a06821d4c1cf03ee03a45bc950503ea2c5c1e981fb140a2ecc1d486610c3a18645ec8b9f075e0f64024876b07f6199c07587eb0c3e24d4754466783f207dc54481fb140a25c401b8b891996198e21c8f168c3f0ebc0fb80e916f22ecc1d587a703ea2c5c1e981f915121a2c20d81eb0fda05ec10084050eea0d9c375867b17610fee1ec876b03ea07dca8283a9075e03a45d98619173e18745ec8b1703f62814345867d0d1e1a1405381b9015639dc5cb84f5005e04ec264856887b307dc0fa80e9162e07ec502867d081a0f640548b4f29f6545c21e43d981d207dc1ec8b9717660ea430c8b9f03ea541430e8bd90cc22de41d587a7039e2c5c1e981f9151207ec50281eb18ba2da438e8bb106ce1d7420287d1104a03ac0e88033006e04845c48ba708aa1c321ecc1f701d22ecc1d48619173e07d4a82861d17b219845bc83ab0f4e073c58b83d303f22a240fd8a0503d602ac62e8b690e3a2ec41b3875d0fa2208c0758033006e2e24386844b09c50ebe0fb80e916f20e24a8243a997660ea40dfc7490cfa10340fa81f72a0a2ecc07481bf16f10ea60fb80e916f20eac3d381cf03ea2c5c1e981f915125414345841b03d61de44938931126624d414c835b06ce0d7c5b48bb116ba1c74024864b0f1e1f4c38485c129de19ea0e7c1f701d22de40fa8b1707a607e454481fb140a54140f5841f0cde19a4281850909fe2f645d78b970da21b345d98b43039e1de4499829906c60d9c5988bb10d864eb20e7d5050cfa07d40fb840d0e9206fe3a7812f887a0122074d50501d206fc0e78381025d0d8611382a6839f07ec0fa950501d205ac50c81f70f561e9c5d78c3b0d9a1b3c61580a100f6366a0dfc1fb03ea5414074816b14320b0c5d782b72a1e2f9a097c1f52a0a03a40b583a9153607ac0fb84150d0a04bc33186670b7617042e385c5186630c45d88c250e3653e4024829929e61d24a7086f7084104be0fa950501d205ac54d81f7025e0d6c1b3835f18022ec45fa871d009206845d994e529c216e44988927126a06fc3218c330e46295c3bb8bae837f07ec0fa950501d205ac50c81eb0fa614243c78baf0e12295a0d0c4150d0a1be40a6c76f084104be0fd81f52a0a03a40b58a1907522a6c0f5875d183e101447994f7025e073ca8280e902d607d45e58c250d1e107c36f8baf02631b14374412f83f607d4a8280e902d628641d481f70a0614245ec8baf0d9a1b445d98bd300f24df2074c1f915aa05345d885c70f5204c40d081fb149e07d460a950503d604bc6a682c30a1203a40df81bb07ba0f64a3e8cc716c200cc01a803718ce34dc35f94bc825f07d460a95050cfa07dc347841f081a04bc1f080490dd20a2634b8688825f07e456a814d1762171c098812f034207ec52781eb0d1e107c144834b8d4a1ba2184c6210ef50a263d4824b0e6e354448c86cf05320af4657414d8262) (ReplayFast.packedGroup 6 0xe9c09786130c22183c58e8b0f16261b3458c94030d4a1a9c586868908721a7424b412f926607d40f581f70ce61de40978b1c837f07dc0fd81f513e607ac0df86730a06142458786d1163106fe0fa81f7038506f6071950501d203940b781f503f207dc0b88a7706ce07ec4f987a903d606fc5e981bd0387184c3088b1d0da62c3a0ded50503ee07d407480e502e207ac07187a902de07ec4f981f914ee0d9c0df8bd3026201242e3867d0836107c20681bd163a04bc3cf88f30d9e2c641618869075e0aa43528b01074a1a24583820b0d3e09a20dfc3a7057a0a620dec0e32a0a03a4072816f03ea07e40fb817114ee0d9c2e381fb13e61ea40f583ab0ef20a6449882c3057a1f4c58c8bd30a061b44587413181c6541407480e502de07d40fc81f702e229dc1b385c703f627cc3d481eb0eb618f41ea8131163a184c1d58779126224cc3e982990a06142415e8b0f16321b445e9413181ca0f54074863d0eb6038ca82816f03ea07e40fb817114ee0d9c0fd89f30f5207ac0988611161e1b343698b1917a60b0c1d3886a8263541407480e502de05c409783d50c7a1d6c07181f503f207dc53b85c70f5207ac459412f83ee07ec0fa89f30a06142458786cd1631039607187a901d254140fd81f503d607dca7485c706ce04bc37593bf01ca05b430a8a0f2a26012431e8131006e141c19b81bd0fa60ff415e89310ef62f4c3678b7e826303a40fa81f72a0a04bc9df80e502da544c024863d03f6283c30a80e329d2171c3d481eb0fe203a4a8280e502da07d40fb812f277e544c024863d0c2a1bac07194e906ce171c3d4868f083e303409881bd0d9a2dfc1a5824a837b07d40fd8a0f03d6305ca758509039d06ee087818782b2155c0a6c8b1100d04c60fa8c0d181625e40fd8a0f0b8e1ea4345868f006600d45e087c51996089c09884a1121e10e44588c11021e155a072c12f277e541407494e903f607dc4fd896b029a00dc5b880e50c22183c2f18b731996198c5ba40e581d254140fa81f7161607ec4fd94e9029a25ac3e28037006a04bc9df951300920f8431f86eb01c60d9c2e387a903d60394098891712321f4c14c85030a122dcc5bd86d10d9a2d0a098c8e706ce171c3d481eb0e6e21bc35840e583ee07ec4fd950501d253a40a6803716e200d459381f5161604bc9df951300920f8431f80e30b8e1ea40f582c3057a0adc0728b7b16722d143c387d30d8a1b3ca39893116fe20a4098414d83ea07dca82812f277e544c02480e9161618fc0fd89fb0dd6038ca7483670b8e1ea40f5814d03762dec0c383fd057a2ce436886cf16e6549c5bf418783ee07aca7481fb13f607d4585863f03762dec1f081bd0a06061c61b8b7283770b0c28481bc829b07dca82812f277e03a44b586110c1e178c5b984c927b23c5a097c1fb03ee03a4a82814d02da27eca7481bb0c22183c5ba812f006a06fc593412faa0a03a40dd814d02da07dc3088b730c1e2dd40fd89fb025e2dec07181c3014e02a4a888b44837f07dc5b981fb13f600dc0df86bf16e1070e0fd81f713f61424161868b0d0a03ac0bd88f70e1e1a9c2b8843916e106fe0fd81f713f61a2c3478033006e505c5b841bb83f607dc0749505029a05b44fd812f16f618fc07194e90b8e1ea40f5886e826307dc074950502da25ac07194e906ce106c20f803304de52f43e2821b16c2217408f82e1066904be0fb80e92a0a05340b6863f01c653a42e387a90cfa07d40f5840d038606ec59381310ce61e7c3e987f5102624c41e98b3907522dcc36681bf025e2dfa1e9c1c303ee106c20a86cf16fe20a479f8b56875307ec0fb89fb0d161a3c15e807d01da12fc0198037085a2dc436284a0837f070c0fb86d10d9a2d0c3bc8b7e826303a4a82814d02da07dc0dd8b2703f627ec2838b710d8a04c20ddd50501d205b40e181fb03ee27ec31f80e329d20d9c2e387a90cfa07d40f5840d037e140c5b986cd16fe06ec097c7490e9a04ba0ddc16d03ee07ec4fd81eb29d218fc0e181bf0a062dcc3668b7f0da22d0c01a82bf030e1de40dd892d0272055a0e1c1f70c2618445bf86cd16e506fe01a82bf037b06f433987f501d5061e0fd81f713f607ac334850316e61b443668b4316fe0a644998778829b038ca8280e929d20d9c34581fb03ea07dc3428a0f161606fc5e08035038601240a683a90a0614246068c170da21b345e9876b076601e4703818709b215c460841c383ea06fc5e081fb141e038c07495050cfa10340e185030a12303460b843d0d9a1db20e1d4e903ea07ec5078035057e07dc58583670b8e19f420681c311f20ebc60b828902610ebe354870e837f1a3c20f81bf29d61ae437441bf81d207d40fb8b0b0c2a07ec50780e32a0a53a41b385c70f5207ac0df80490c7a0cdc605822707520534281850909fe303460b8c0f0da21b349f88bd316fe2f7c1d9877907be36b20a6d50501d207d40fb8049075218f4585861501c653a42e387a903d6105434287d3126216e40a68b7e8753105434287490842306a113c1f503f6283c0f586a50d8a089a19bc0370a0e073e0e18672837f03a40fa81f7161618540fd8a0f01c65414a7483670b8e1ea40f581bf039e1a9435c822790d2305a0e7c1f503ee2c2c0fd8a0f0d1e107c0e786e9182d073e33e841b03d6107c20685090ce6070c34480330d3e)) (q (ReplayFast.packedGroup 6 0x3af68e5810325953aa61f381e49a1f08fc6874c159d52040460a4ea9a38a03fc9044d4d9a9a041c081810923393a3e2368dac9cef46bc07f91fa9ccb041c07f91d48f3f204c3cf4e5fa23a040c8a84e33a432040c8cf4e0382d2042a115c383181e08ac9c6497192e20f4ea0783d30edd374e0f781f1022936e62368b469b5b10a49af8b469b4b3cc479a879c9b4710a47014d9b8fca20c26cbd2cb0202478a6bed255020246ca61fc1b9187d35462a993d89a9f0a149b44d4d9a9a03fc080920c9a9b468408291c89a8740b408190229a7f19740f24835981a08fc41a9391186534de69b90410212411a69bc107020a418a69ac23f292134ce14294469a330c1c6f34d098a9252a267fc7f710a90a26030806505a60a221a5c34b00a1304e2a58c1299fb152c2a4903299ef4f6400084b5115a34642584ccb85fe0e0c142820e91f32034499484385fa40ca124c249108623e25d9c46d1765331e2a4945e8ebb220c3ae8e3a8adf15bc9ce8c0c995f1f9c05945578ba217542ab4c7590ba0b82633c30114ad307e2368c1e96ff00345bf84b298bb10a417f87c526d221749c682770d2930fe2c0812a987704048ea4c378c1212ca619c2fd040d03ce07984f4986311b43674c2b85fa295a612c46d111a220c60fc8c71eda33d25f5c55b0a6918a630184b517d502dea0680b6899f001c00684cf2a3618a40514c1b90ba295a60cc4290f89305e911838325793056082919e9053136c4144c0d847e30323ffc7ff10ad304e2a4918a816b035c05a4c11800222b471d4c0f870609fa606c32b0445302e0a880d700c130060068bf78002209644688ad10492fd68fe80ff23692f9e2be8be7168d2fce719946e97df495c121924497db365c9664beb8966136c71b4be7a7b614aa5ecc30102312f4e122936c979711bca1e4bc1a79e3a3a5d9c54b08692d3e2378549169d2ec6237854b169d2ebe2148736974f11bc4634b979a6a2df25c4c54d0f810ade15b806282bf057c02f4b7f801600345c447dd848a2dfc3ee8e8e972711bc7f8480788de201a5c4c0ef16e2194c06647df8a9609140a98479057a1f7c0214b71801600345b84b7f88ea0914a304b7d8afa114a5bdc5490a9645ea414c57d10512de626d880696e74f5c15e4b7181de4e0c0668b6987e207925b0c001115a14921a5c4db06961b3a5aec54b08da2d3e21a8089168f15f4228415f82be058c2ec8062968717242b44b4180de13141d084e9095d2ce61ce82f2966313b4262409b83ee07ec04d4b278b9215c23eec7dd10612c6e257864f0c152c5e11b820696271b2c46c4b0d88da2c1e2138e6495ab042418f4ac180b6231a55dc46f1eb51f1e3e38436882f105c05144d589aa03cc04f4a9b8e961da254ac46f0d9d2a4e213935f12191d6e1f1839e898b13143ad4a898ec60efc2104a5787060b82527c4b327a64f32523c6750cee15c250cc6810d0e15c2502c883086927ee67b8beb02422aea4d8ccfd17da048455e49718ca6078a4b0c7c305c1246648c8bf3023e2b0248cc12502462a4a487c539121e14f248bc2c901f5243e311857085270a4c146839e90a312d442848e78686070a45bc10905dd22ce365911291630df4683489588de10d2376c57b0dd91d762ef875c90df188c31584b090d7174c22747538ea61c7488247538a921d4a434c427000121462ef951a9053177c9ee482588a6207626d8c3f0965206e2368435011234aa403ce3308691fd621a808908a11fc600882468fdb11b419b47eb8c064f143dece6109651ec669982ee8f5b08fc21387ad26e209d468747ada6ba3a5a3bdd39110aa4e322b7c2ff1e3d15b62b7867f0ad91dde9fe82068eeb0e0c3b5c7c327191d76a1384b08eb7133c1d047598c1601223aad45709651d4e2a990a28e9f19dc305474d895e12cc25a85df28411be625786f909651d0630195068e53177c39447378afa5092394c4b509611c8e23386ce8e3b15242a590a88e37152429388a511464d649ba84371eda114a37cc5df096a5272377c1f118e91bb621588948d9f109c66541bb8b8206ea366c7ab10d11b1e0f994028d8b07cc43746c380de537a35cc2510e811ac65f78dfa8cdb00645a34357874a0d5a334c47f2899199ea4c84ae8cc7109c9bb461f884e3c52113c50b044d185621480008c270daca6245c7899236e20d2c06f034916e61af937e8aaf00447a140478852011a136c5092a1909ae136841904d512fe2478e5e887b01cc4b0440580de3af21ffc06f29450ff6326939a87f7040477b43f78c4216e20dec101037902661e3809887c3174ca25413b805e04ea1ecc07313610f561fa8f0887a70fd4a5d43af8a3a4d6a1d5c1090a710ea61bd935087030fa4a4d434b896a12ba19bc549066b34ac2bd8a4685db0c4c17682ef06fa001c6be42bd88f210d215bc37702c50a2628880f88497132409b42278a1a11120e7c007088d070e08082ee837f160422841bd868e0bba0d0c627084105be16282a482630dcc18e412f85aa1ae49d640e9802e0a4410a40e58982111428684ae81c719f42068288809307d40fb95050262012407480e502e205bc09780e30c722c5433e840d034104be3a4951281c75414072838103ea07dca8281310092038c07480e502de07e40b88a7706ce171c0fd89f30f521a2c33e81eb0d1e10340de81bf17a6) (q (ReplayFast.packedGroup 6 0x1b32362c7ab0d891b1e3d586c69ccb10a402842af8d960aba3aac0730ea938ce7328e3289ab004426a46b988321ae2336c6a50cd9011636580449e4f1b2c793555f89fa1b8a43ac01510e93d0e03a8f42986f01d461b43fb805a0feaa5dc02b1c1551ce1be8196a4531a5c914515785364dca747c5df2a0e41ea48dd37126b609e49b94737a8e63a3c21394730e6e152c8ab891b0d3e52ea8abd4731d1e246ca399157084e1cdc2a591528fff0cbc3ff555d87760e5aaabc77d0ecd51cea3986a12aad52eea5d918caaaf555c21394bb2639556e03e8040aab300e404255578d3e51caaa1c19b2a4b1f2408b4cf7884e33daa39d4732a4a109ca5d92a8a8e71a74aab546b8efa1bfa956c4db0955246e34d891b2ab2455c2be842729761cdc1c187c5115214fc2a4885d0bce4ab41709543255d455e21381709237556421391570e6e0e0c3e2853f10ba246ca354171865615f49f288a902e24d6a8abd55922ae109c2a48736a2af109ca39854b26fa455aaacc69b0d32555e213937d25353ace1318013042d2cc67598b3120a5544e16f88d110ba0a0c68895128e5322b44418728aaab0cb46255553a47a03fc8f955518baa0192a14c6150af650a2069c007001a034aa86d52d26350d2ea86834aaa8305440a444178f8633e21a5c4172a82553420b918908da0034213834aa93b4e44192949d040930062bd8c00aa8b1dc4aa255418af65502aa7c40b072d553634b9192aa970c9411a55498d3e465aaa3c8ad11061524394554585061b6aaa1c2f52a092c5e17a8b1682e320040b8812aaa83109c60047ff8ffe35b2a9fc54b22f154f617a939eaa771c1437f82f50e5e0b7ca31d4630e29105e20b9178aa73390c268877d0daa1b6ca9bc2d1275954d63be86da91934d549c488c8aa6707bc0f88116a67b1a6c34f933caa5315ec293550faa0e20a472147398e721bfa9edd38902ca4f6c170549d846e08d29edd3db0ebd51fe6ca949c95a70cbc5694a058c2a281210fc46703f207ec030821ea8e7109c39b546f8d963d429dcc6cb263d1d762a584270eb9105e28f84169eaf512c3be93b89c071df436a4417a8fe105c34e86a1084e0034a948e03084e45548c983330afe003400094a3115a429c7ab852a9c070414213946f0a96543c91e44178d3a51fc08e8cc91c06109ca3992dd0a96543a069d50709a20a4420b80d2aa63144416980faaa5f195c21155298a961d72a77c6cb23e951fe664950d28fd4e763be93bf0ed24fbc951c40b0e953c5618980d2999354a4a77939d1e2a1a6466488352649332678a927729de54a478a821b0d3a4a8c664552d8efa5372a7cc701291653e2a95c53f273d54a6a77939d1e2a1a7400693a3265a0e0c67c832d10ae21749a488151896440ca5684ef09a212cc84195278bbe4f1aa8bc55315fd53be3508f15253d52be26886daa73b1a849ce8f15084e52bc9be929e9993109c0038cc927c94e769ce8f15aa1a3c54a8b94eeaa4b109c9be552387ea1a22a8bc6990f5a4622a77d4ef2291544ea1386daa9bb1c14380886f29b952ee2bf832f27ca22a44009389025605c46b64f15a9de1a7478a95130d42152c92682fd25522396197857f11c93c56a7795130a961a84a5d924d05fa3c52a89c6a122a9543e2bf9424a9df53bca86c54b084e00343aec001115a1d72a25c77d28964efa43bc54b10ee12baa85c54b09de52b443bc4b3096a177c43b5509896a4f62a77c69d0d4253bc8aa54fd870653f2a77d4ef232554163be8704a9fb0cb477b54fba6ba312aa7cc5d30d0521de43b8e3aa9ef08dc11154f3850609ea664d3891992072aa78c153025153be1968427000e51f63e2883b10ba51f2a75c6cb265d53a60dc8178a82712c402484cd07410dde1bb9412a9cf13a427683a1099a53962fa84b0a9c715248c854e18ee21b6a2c3c8b90b0d0ae6365838505711d66317856887371034342841507361d62a6fc6cb232953762e98568a98b1a243b35287846e30ca8dfd1bf02024a1a951c32b065e4a8aa5dd1c101fe4812a57d183020e44daa51c1b9127e4f92a4ec7710ebd526e1c38f1f83723c7c9f25499a2ce0404896547fa25204048b1547d844639cc6a45473a8de458a488c72f122124fe400812a812b501c0e88095127d51be0829136a8d71ce4381475587b213bc3aa94aca8c3054c17a811885db0c94176545f846e314aa26c7c31ad9512e3b3941787d21a2218bc3170431500e38286ff27fb0dd49d048cb91ba238c9aa883711954f6e3b882f50e094f369aa8662a6e70cac9b94f159e2a306a9dac30124e13af642a87a115fd227e2a582bd113e220a6cbcebd0212365a9d3cbed021247929d1d3a301fe040c91753a3a34a041c8f2539da306040c894539b86fa0b8a9c1c32b136d4dfe1999166a6fb0e0c9adc32b29cd43069ad8107021243029add0c5020a439a9a8c29b00d147f61de81aca3f711e436751cb870648ba8e4c4270ee946ce2a9939ea343054c08c511d874217ec2af8534a0830914619447788ee153c21a50238c12541a7add3b518953d0e30484b09e7f20ec1114b31966217f42f98b409e6b109c9ec4f31870a0b8a78fc7cf02f12cc62598b3109613c560068d1127821ca621b872927853bde14d87ba98773bdc0848c3a9e13456c084916c9afb35f4081810923593bde8e281032565) (ReplayFast.packedGroup 6 0x1d140b795110d4257120b7c46303f607d43778005019a10340b78415083e1344347842d052a08343a286d10da61a2c20d8cb909421a3431f8dcf08f23d1a455c03b13d11fa66d58e091c46227c71046ef88c61d14347842d082a1b44369868b0cfa106c206800f0f7e129c0398049073a1d9ca8880e309421a34482863f1b961a74344463f8836107c13786ef0c7d1e2625a86ce88c712d423186ce8ddf10340b786b11c2e388c1218daa8d6307ec0fa87e888c713443c48745085a1a2c25a86d30da233ac00582831b9600ac231890f084e4f543f086b127b21d4c31e891d1b8d1b1e34e91508c7f07ec0fa81f703f231dc5538bc3165231ec63c8a1d18861eac16183670c420edc28483dd0dde1b1c31f86491156128c6374789896a13442168415083e1b4c368874519d60a5465c820b085a32e4129800b0012106c0fd81f5083e103434c869701c60a9c7a6878905de504c1a94789882a10343c48f289e9b107c20682a70d161a1421685710a76128c57195c499731a2c20d868f0d321a5c24c8cb899d7107c20a8295085a1a2c3478ceb1eae3d3422e84989eaf082c35e87009e9b1a5c206867d0d12002c001800903f607d420f821718a61b2434d86990df60a9c7ab8f291e9a504e1d895c49eaf19f420a840d1eae1da461b839699d7000c20f8415052a33ac10b8c53282651de29f8f34a857109c34e8dcb29a9504e005841b082a504c79495990a721c7c9d054138d16106c20a840d0dfe1a0c38c87889e53002c004868b0cfa07d40fb84150d1e1a142068399282606343054ceb8836107ca3b4745885a134420a841f0da60a5421384b51e521d1467581fb03f250acad18066a8570094345868f092e1aec37f47459e52134420a841f052a004c369868f085a1a2c20d81fb03f2018402f820b04c6125c34e87450e013d36345867d0dfe14e438f85ae9e53134425a841f082a0a54a1587230026109c0fd81f900c2019c012826327b200042a988831e5233d47a6542ba856004c213841b03f6105420f840d03f238fc36787c508ce20ec0308067003e08dc7048e31853608825efc41b03ea105420f840d1c1238fc72d8e311c6a0a6c1c481b917bd53569eb84309b9753546e5846f1e395716347867d09ea10b4345849903f607d47918dcf1c4e11bc3f4cbe10fd228c40578a108fd307ec0fa87e8ab87177cae0c37d009156fe14d8ed490cb0e5c024473590ca1cd2a3cc02f28f123fe15e88ff15fd382e00f8e0aab7b1214241826eab7718ac2b555b99b625632adbc24f061656a410b55b586261c0aacac01b04b6565403347f588da1fd2abfc10907ce55faad9c25d2b2956c600d958928820862ad7c5bf2b06172432a85aeab5b01cc06a53a18d064e842e985388e971a243a586570b7d56ae2e785d50a7156a600382eeab4f125c24f80150891569616980fcab47082c38251f987120e148fc55a18b9218b41d0559f87da052c0f15581ab0256760f281e72b37009c0a555998dfe0c726e4c2e51b91565e01081448ef31c9c3444181859e0a520bec18102fa003a0d9c7db124e1de2048c091036555d628e95749ccf0c4c7335595859e0852ac9c55f0a75303e2368e648eb70da43ad435587060d54607546188561f12a1dc54d28764e7a4fdc10914664f9419287c928c20bba48cc91913f5564631186510741563e34d86e8ab1b00b40a2558b821214f45939582ab13006c10b5587867e08d2ac1c1090a7553ce43794f2a9b70c4c10952a1a40a06e48e052958672040401695830385014e0808052a2a331aca6d8d068e9f188c3a7856a9a8f351c94792950a9a453a6a3d2a11a8e4542950c5530a964a82ac2c4db26c5560e19d837302895606082810103c955fe1f682f29a7f032c69f80ceaafb00a411a557b8a3a1ba20d9c633036555e60168343046955de209943eaaeb0b5c07c4e679cce0bc2ab9c2df10ae4d640df55718e0a1bfc2eb83750d0555be36c86d52adb0f24ab5c62d084155a62b085388f7b1ef425854f38b92293a028c47500a1517e31185c90c9a0e82764cec9088d515e9e9944509653bc6a2b84c707a212ca764c44928ae14ea430cec908651e4626584448eaf0a6c94f463d8a92152c8c8429d853a01cc27784b30bbe1a7434c94ad096a17b431e8f350a96464a31ec57f066614ac45288a32692240c9ba82231de21c522f6c87723110a76ab4834b084e55ac14e80050f8a20c441d884d121217b434c869d0c7a0a6c6348c4b1a6a08841929283046e0bcc10a871786fa53ca31ecc69266d17b634c910b1a6a435c34e91110afe0ccc3d1822328be443a14ed56b2ad2109c34c956d0f8a000441d8909115a551cab7857f0666319438b85270a56528c9b8829d0c7a1d5c2a2879110c217b2ab7c4270f8a20ec418811d06961a7499b933f2ade34d4941556f84360c4c17782f1064a0f8c1a98cef2916400aab6c42700021ca42a590a6aad755a408e834b084e407434c90892ad6001400480750f8a4ddc825883b281a06e414d8c4b0162088474b832501ae08dc121905305de3de4185815eaad7109c00087290a9640c2ab4d5612ad201cc21387c5107643ac6349566aad3558421380010e52152c8b155678d3a4b72ab2c4ef186d031e0638196aac7025ca495561884e246aa73c07529cd06ee30d81ba915310ac45446cd83e6)))) (q (q (ReplayFast.packedGroup 6 0x31c6487872716b60e6c16c841b03ea10340fc834d029231c4296844698e31054206886496b70e6c08182d9083607d420681f9000654740a28abd8b3e0d32393c39b020607d40fc802d2b1a003c192801b0e4e297a21fc43f0a75297e16f82e306fa0124301896105fa396c1c38e3492c3106c20a841f081a3afc1c38e78921f0e6c16c8606907311d4767439b94be0b641cd8f3d0d16106c20a86850ad60c747248301157a0e6c52f8f3d1c920c0441c842903ea07dc07f890f001206341be8960921f243c07f81f503f231c25acc1fb03ea07e401080132b2e051c02f83250ae6098c4274abb847a4db2553c5491575297e52f8021004e00b4487839b1072112c001868b0d1e1a1420f840d0d2e1184156849f0ad6111c6a886b10fd31fa470d4a5f94be0e6c16c868b083610543428aa7000e03fc1a5856b063a36cc2a6830116b62d647424db38d0a1a2c2b580071c8a2d662648448954f20e40fa81f9028a0c940a38573085222a43e285df10ba4e6c0244a75883607ec20f81f900422d6252fc39b1ea929262b988a88e4f306442e439b9072112c16c868b0cfa07d40fc839b01fe4d2c1cd80ff03ea07dc3938009031e18241cd80ff05b22c42393c1f503f20e6c07f8c70873720e4553890f03f207d41cd81490ae61c9c0a28a490e3e001c0fd8a5f00c23cdc2288a75111210e49c493bd0e0614ac17a85df2b820b8252fc697000e112c345868f1e6e127c52f84469493001c23384471e6e14fc293861511591c9e0fc81f5073605242b9890f154e20e422584290d1619f43478003005a009c010869709ea127c22387270a7e50945244727883e10347ab439b921e1c9c16c839b082a10343be93ae9b5f136c7324bf19b5611d4711490f85b220e4225868b0cfa07ec0fa81f90b4e2fc40a4802d1b5e003434d822d046628fc065890f1b6629246e7842908ea30047a74db38d1e112c33e84f51e992a9e16c839b1072112c345867d03ea07e45538db3269736bc55f4db39072112c345867d0d1e107c2068697092e36cc01680270042354427a8f57855a3d363588e269b6707d40fc82d907362a9c638cdb302892a9e41c844b05b22a9c34d869717e31a2c33e841b03ea10340fc85a7069a0522553c6850d1615a441c841b154e1a0ca354aa78896002c0fd800703f21a3c345849700c235443428569083607dc20f8f370d3e0d2c1378e451e0e36fc763824316522a9c0878c7090733c8c34e8f2310722fc416c841b03ea10340fc86a1069a05242158573000e3d3422d84470a7e50927a6c34b1e192fc65f88f229b671cac0a34daf8d1619f420d81f5081a07e42d3834d005a051a631ce4505fa3a9262ac54b1b5e11e47254bf185b21a8463147c188561f025adc1f503ee2d6c5f8816d02d6396241cc8391e312af674482d903ee105420681f9072e0e0c55e8cfb021e2d5a588c39b03ea07dc20a840d0732262603a818c90731a8441c439b8cfa0e6a41cc2d9083610346318ecd000e03fc6648e891c923c1434e8f41069a0cb44c48ecd065a07e40fd88751b8e111c29f8b11046e088c41c938919f12c4662a8b1105be215c42e93490ff6088c01d811893133b340fc81fb10ea371c20d841f090656f4799824319de26249ae4b1185ea0bf410b8eaa945307ec0fc805f00c208dc233806c944f07d40fc8db293ff07ec0fa89ff14522c4403f8a0b015e289a588c1fb03ea07dc4fc80af13e528a60fa81f700fa02ac03d8b0293ff27fc03d8b1093ff07ec0fb8a2900fe27fa6f9c41b082a107c2068da71bea11bc6f94d1383ea07e46118ac3152e049456d4c239846344c0908bf89847048c08f8c229e5301c40c74e8b8afa16047a04d519aa2372c77f4de1959a2b243858ad09b670d1c0a24d519b963c1c23a8dbe909f106c0fd841f03f208dc137884f00d9340614d885299d74d2c6254cbb8bbe22a265cc0ff031d2d2e01d803913b92c460fa81f7169602a45884c7980420182622d34918d128be65d8a2f01562f72303c1f503ee105420681070c0e505255ac6990dd1117634e841b03ea10340fc845b08ba051c0a48101069928d60fd81f9156a28d401a8c44921f1a2c34786a10de124160fd81f7001a340247ac1f900c21afc02f4779a9a620c23a2c29b1d151bc634d849e8d1b109c6a84463884e07ec0fc86cf27aa119c9c888f500cd0a766f08df7053a37b2230c67d0d1e118427a420d8cfa1a3c34c84f482df0a0c25a867d03ea07dc20a841f081a134414a86d30e8a118c0b784a3094a0124106818f001e0e741cb821105de1de43b3420d80920df4213841b03f607d420a841f081a0d2c10681071b8e355446b87c51c422134065829704f5083600380490836105420f840d073a0e5c1748767042e038c482826e82df118c3a28415083e13442138283096a106c0fd81f5081a05bc006834b09660334106868d0c06371c71088d71aa91a362ef84270cfa1a14305810902061a347068e2f0ddf4f34022468d8c7e235c6eb8db71b66526c6de463f9bde37846f283831e3d08360b4810710be1bc446b8dc682df118c3a28415083e13443698295096a05bc106800503f607d40668211085a106c38294dd0e0214fc31f942b274118fea8886992b89083620a840d001e1efc2538049073a0e5c3b383132a060bba0b7c46303f607d43778005019a) (q (ReplayFast.packedGroup 6 0x3aac14d8285194e2abc0878b3688c3107c20a82950d0a1a2c2b4841b03f607dc2068ecd1bda3b1c71f8ea10a960a1446f8b3d00f628aa116c0e300da1a2c1fd85df03f607dc34284610392005c2b4822d083e106c133840d054a1ac465d8e491d5608f42d2829b1c4116960fb81f9188e2a8c0878b2288c3038c1fd84610b4a1ac665d8dc68b4b038c036841f081a0fec15281f503f204040018145064a106c0fd8415083e103465d8e211aaa0a6c06c8225128e4d72230c5df045b22a4766406d81c60fec76a80e303f207d4080806d064a565c6e780e307f607e4345867d03ea04040368325157e565c0a485a5028a107c20682a5001205ac11681fb0d1e11846fa829b01b21ac47aa8a308d6307ec20f840d054a07e44ee841b00761a5c1378a1a88c3038c0fc868b0cfa07d4080806d064a2afc230845108ea1a5c7a3446188524d7a116ce1f1d7e1a5c5f8406d81c60fec08081f503f201b41a38a2728f2565c713868b0d1e3d5420f840d054a08b422284a32b7e07ec0fa8a2e845b118435886971aa101b6036806f02d501b620f840d01c60fec15285df00da08b43e5c8a91c4108b620a841f01c604041fd868b0cfa106c0fd81f503ee10340fc822d0f96051c3df85a708ba31e465d8d551b8e3a243ab8e4901b2066c4fc47cb850600240178021095e4d8c25a816f1dfe37c46df842911ad08b60fc868b0cfa07d40718101157e0fec2ef84db0952003c123802f02861f2c68081fb04591f2e76693dd1d9501b60fc868b0cfa07d40718101157e107c20683fb054a07ec0fb806d1c2e37b43e584a30952003c12381431b7603645018a2d00fe29823e5c10107f607ec0fa8821094e003c12381431b7628e406c852314c901b60fc868b0cfa07d40718101157e107c20683fb054a177c036800f094e12a471388210f9637da410c1fb03ea07dc4ff882110a6329403c8b4890a702a40568c2880db107c20680e307f60a940178021028607ec4298e1f1bb236ac51c806d145a09cc1428a4d1ca2384a036c1f916422ac401b803500d92c860fb8273050a01e47098e5116ed28e60fd81f7169a28e403c8ca890a707ec0fa81f705362d345f28a39195202ac03c88531be91f2e3e58c4a94f736ac228890d08ce111c70d49f79d960e6e6759400845b37d46e1829b01b228e2071c0e301fe06c630286091621038e2ef839b03f607dc0d88ee90856038c03781c91dca05aca8e85731c82152c5b041cd8d161a3c22581cc82d707ec0fb84d10139038e1cd81b11dd2177c0fa81f901c63b941a5886929a622b441d852b0ae654740a4814718e20c940168e1918963b0a071c39b1bde39fc0d88ee9085619f4342860b0bbe07ec0fc816b01c63b9c1ec88751c3236f406c93770f6e02040cd8e4082d70a0c1428ea30036132410c88a10db60bd429f87710efa3da477940e3873605ac7518415081a0e5c347841f09922284a8c877d0ed21b5407186e882d70e6c6f78415081a0e5c20f81fd052a07f4225839b1cfe1a2c0fd81f70d1e07e4720819b13ee29ec1168dbd006e00d40b58b210d7e127a116c44b0d1619f420d81fb03ea107c0fc8021002a017c63c86bf04d21a7c11685a7029106c61cd81b11bde0e6c09d8ee71cfe180c77c8389085239fc2ef8b3b9c822af69e3881126ed05ae0fa81f7195a2f540b58b3a836301dc1cd813b1dce1a2c3478abd1b7a06c400c8ee5039b12640e641b19e9a3b94237878903f607dc0d84f4d83f607dc0e44abd873604ec773810303ea07e40108011028e31e42b986f188ce3afa303c415081a180c02483970e4e181a1cdc6f1073604ec79147c3865a24aa378c41b0d1e1a2c378839b02762af424b87c318f23d340168d5108520b640fa840d03f24d1c2b98149064a0d349c3853f0f8a000441d8883086a3b1c7838cef1b7d4d1e347868b0de20e6c09d8abd092e1f0c63c8d511d7d3d36347868b0de20e6c09d8abd092e1f0c63c8d5102063d3263cc1fb03f231e27a6c1f503f23d340a34c7183f607d420f840d1e062d6e03982a707611f0e0fa81f90736040c0018145064a4d1ca8e85730de204ec55e84290c0a1f0c6a888868f8710a43e14abd957a1a6c5ad47c380261f0a55ec39b02060b6420d81f5081a07e463880270de22af49a5802d03f207d49cd81490ae610a475f8dcf08de3c5c76382b91c354e6e01682d90836103434b834c957b0e6c08182d9083607ec0fa840d03f20084acb805f028e096455e534b8736180c9a3c2d9082a103402483970736040c0fa81f7121f01d40c746f18736040c16c841b03f607d420681f90de20084acb801500be051c2cf822d06991c9e20a840d268d1bc61cd81030e4e04ec16c841b03ea10340fc86f1121e14b40a48147005a0d347abc68b0d1e3d5634b849e921f1c9c345839b02761a3c24f810305b2106c0fa8415081a07e402483970732181c6c48009121d1bc616c839b270e1c9c233841b081a1bc41a681f503f205247a6c5731d7f10a444346f18d160e6c09d868f0de21c9a638c147121f05142cf869b06991c9e1cd81030e4e07e40fa8009028e0b6452f8075121d297e0028446921f1054206852d10c91c9e487872716b60e6c08181f503f231c42cf81492ad2051c0108a5e9b6713242224a5f85b2105420d831d064a10a420f869704de085c3e1c7c314bd) (ReplayFast.packedGroup 6 0xfec18e840d07320124299810713fe07d40fc8ee51e263914526830113610fee20a840d07321a2c20d86850ace0a0418e8a351e263c5c7828e45070a15341fd4a3586963cf47a28e4913b30e1435fc55307f70c0467d41cd882a10341cc81cd16220a04342868b0ad201242ef83fb1e2e3c141c286cb085628d21fdc0490bbe109c1a58f45070a1b2c51a428187f63b920e6c2810362105420683990d7e24940fd81f7149a07346f28e851d3a028421386cb270907360fd81f7039a37c478b806f014232dc365828318c60d520e6c0490bbe27fc0fd81f7084e2764703806f013602746eb81cd1e5e3c7c1ec8e2e93b327fc0fd81f70dde0a0c05094d310ba3cc46b6832b1c0a1a7c6f6492583f607dc7728ef91bde39fc491c0a105061bba35fc415081a0e6402485df0d7e3b9477c8e7f084e0e2459d46bf93fe01242ef8a4d0d7e3a1474e84270d964d6c73d89250ee21d7c49186a118323a1a492c9ff084e4d6c73d86cb0d1e107c36d8283055e09fc36a832f109a1ba460c86a124511afe52680490bbe1afc78b86cb13b22494a70875e924b248c492881527f205dc13f807f13761f124ecc283008a2134722884b902a4f1a35fc049084e1afc14186ef14c11afe2138a4d0092177c36d877114c21b2c3af94d312450a060068415081a0e640248531020e241400580070bbe01b40fd81f5095e276435f8def1bca381c1c186cb27b618fc4258dd918720a0235fc0070016241400684af13b210542068399009214cc08389ff03ea07dc0fc86bf1c823be473f819b071228e235fc0490a62041c005800d0bbe07ec0fa841f149a298436593db109609fc1408283052e032c10686be94c329342ef8e9d157a396a526c383070a3a72525c1fb03ee292c03d8b7493b327fc0fd81f90852109c77f83d908ae1a8434c88f500c2276251cca81161604845bb4a35a7b64e52517c7b7010128b61ce804894574f0c463853f197d243e083890e945303644a3409b8022026c0da4a278336250a0d8c1f503ee01d40d8818e921f07d40fb890e821b07dc0fc8d0317220434572409b82de026a50dc01702d5050e08386050285283e30184c927552576087895c93ff01b4737490f8c0a243a4fcc105289127de56681211a5127660fd81f91b7e386c7838ec71be2391406c824302a6276247ac41b03f6107c0fc826f04d20094009806090a707ec47a484f89b6318241cc06d1cba160474c419f8d161a14ac495010e7d06760cf819d055120ce03b868b0d1e0064a7f48178a964f22407c215050602023f4c53f07551e8e11e82068d6310a422ed35d04410fee1a58ee8836b07ec0fb80110139050e0fa81f71e5104ee74380e39c8e066c6fa406d80da19f434780e30276002401784f5096504ee0a1810107f6038c036804903ea07e40a282e50d620014037813b095606d422e820d083e105414a84ab0d7f4eb436c44619886286c01b8aa288bb106c20f820d04de085a0dac06d00921ac409d84ab09b6050c0fa81f9020205140028325028e15cc51383fb01c60df4345867d083607ec347841f18f2017c23384550d7e09a42d384972b06158422e81b51d9627dc625869326b906d642788c71dbe3b3c76d8889036a1e8a22ece1716b2387a09dc06d0092103420a86b100ea0e740a181f503f204040a38a2707f61a2c33e868f101e04ec53a845d0b4e125c21c9582854b3b2c41c8dba8277106c0a183fb083e01b40808a2703f207d40a38049028a1ac403782e5000a103420a8075073a203c13784a50ae6038c15286a30276085c26484610fd21c9e6e781fb03ea1c9c40b829b143602ac5de481783f607d451a8a1f01522f12407c68b0cfa1a1434c85a72b0620cc33e944a8e4f08f41218eac8d6301b40fa8143020212cc0fc814701c619f434785a588be13d20a1c06d009207d40fb8415081a0e5c3938cb881c701b402481fb03ea07dc20a841f081a01cc1d882a707f632e4a67406d83f607d420f840d01c60fec5ad80e302020fec20a840d00da147c09d86050c060e7417983250d62205c2d280090006050c40745a581c60fec036851f0276180c0808605081a10541ce82f3064a1ac440b85a50852177c429885f1c5e0e244fc8dab145200447048abd1bb127e621481fb03ee382455e8ebf1bb211bc0e48e1a90a701b40718101102e0fec28f813b0c0618142068415073a0bcc19286b1085253ea40bc5a501c601b41fd851f0276180c0808605081a10541ce82f3064a1ac470b8e7b1dc60e24214881727ea3c9a40bc1fb03ea205c50780af18c1205e0568c608b4b038c1fd806d0a3e07d409d8603020218142068415073a0bcc19286b11a0e177c0fc85732a3a0eac0a3853f0012203c2d246b1902e387c79783890d61203e1d5853f0852181420684150c060e7417983251a0e0bd428f85df29f6217c71783891c12203c0b58dd88b4b39ec77183890b4a05ac6f645a585ea203c71e406d81c604041fd81f503f201b42b98149028e0d1c01785a51d9a3b7c2bd8eca8b4b07e40fa80e3020201b42b98147005e05241a38f370b4a38b42bd8e1e8d633cbc36589f68b4b07e40fa857302920c94625822da8c220ea036c41f081a038c1fd82a502021a2c33e841b03f607dc20a868503f201b4001951d144e169c1168875002600442b4829508c232ec7108d551c92))) (q (ReplayFast.packedGroup 6 0x18fc00087b90f8a220c9a4883101c219b434b85af0d7e1c8c2338067046e09644108061003e1f7c2c08d931d42385c23181b9016601e450b482183f607e44ff8f0d084e000444688830e46119c03382370f8a20c43dc9349000a1f7c02384db14b6364c70b943701651f7ea488eba8e473c34734805c8d7f004ca7a466d9d2218fc34b89ff1e1a109c3dc9349000222340fd81f5041a1a6c2378dbb1baa31941998581008e0a5ca5184db01a236aa070cf0d00ba134425a80e11be61b3a070cf0d084e0174268863f0f8a20c40008883096a01b4345867d0cda001c6ed84370a7e038434b85af0a7119b602e8f0d02de109c25a841b03f6105420f840d03f253d46f4843308ce019c0308237003e081c6ed8dd929ae02ca31fc05d1e1a109c25a8001110633d43678f0d084e4ddc408805d096a372c9ec853f0c7e30d4799463f8d1e1a2c24b863f00ba27fc29d85df094e128c3018a5b1ea6388c1c494e88c7f07ec0fc800700160182250c72300cd0b762139508843f119c106cf0d0f1201720dac1fb03ea007c065410d9c9a063a04dc4d100bb27fc04d805d1e863a140868283043e386c1068df100de32dc0da93c5095e3a946df8f0509b65184215883100d223ec14d82dc841b27fc02e809b1e863a1410f8e1b037208342ef804906fa19b47228f05033610ac18d420d93fe017404d8f431d0a087c70d81b903ea083421589810c063c12106c05d043e386c04d8f43041a3a1210fc05d0136087c4ff410d80ba026c7a18e8513fe04340dc8e1b043f01cc1ec853327564f1477f84db0bbe506c782420d841a02ca086c05d03f607dc050810d1be108360cd8e44816727fc9f287cf10bd0176250805d13fe087c21380b30956177c31f819b1c9d02ce21389ff0f721f9c0dc80a70cfa1a3c26d820d00d202cc06c84f503f607e4350845711ea0a6c0338fd08cdb026c33e868f0c0e180c2df85a50955087e04d8f430cda181c9e286031aae16fc0028009095614fc2138001110610d422f821e8cdb026c7a184270836105420f840d1aa60004456866d1c6a152c293466d93fe15fc2be8e990d3a3a1a250c4a100e6389a250c09b084e07ec0fa841f081a07e49e284af09b6128471083d91e32000444688c708ce11bc2368dc71e66007c0338ef50195128635f89ff094215f479144a1997612c20d2c54b1c8d017602e8dfe82d700d4058405d813601bc0b58a1b036a4f1425781a50cda27fc345868f094201746e58b311c9e3d1c6e787df1e6d19b6053820c834b107c03784af02d606d4a8d840d0cda06941ec8833054d19b6336820d1c450436410810c90bf06e40b995c30c7d20860fd81f503ee20845878079142520860fd81f503ee01fc03e89f28ddf0e741fd453380e62b8a0c6c57f115104360fd81f503ee2f5c581807b1415026e786809b021a109c0c69356821b063414b86ef0a66109c04d810d082a1034482882110be0fec1ce8075095d217e20a840d0a3e243c1ce80490bbe217c55e8e0890434e1441049239e32243c74349058dde19f434784f51c4e0a6c3508ed48ddf026c0fd81f500e60f640c686ef052e034406584db003e373c79188c388de3992377c42726ad1afe1ec8e268a67109c04d81fb03ee37fc05082830f8a213413f818d8d963d7a04dc10d06fa0fec487809b00de14cc039842706fa01242ef89ff0dde0e247038e2f0c7e066c72d409b86fa07d40fb810d07f604240c6809b0a673a141c48f1681370df40fa81f7021a0fec084818d03f614cc2b386bf01360274350883390661a6c6a846bf86fa04341fd81f503ee04240c685330ace109c35f86efa8de3a7235fc37d07f631ac1a281f50092177c4ff81fb07123dac72d8e07033618fc71783d90052033465a8f2e8c7f06e46b045679cf60e24771453386fa0fec10d8533081a01b48a881fb03ee026c04e86970d8e372c4194533884e27fc1be804903ea07dc1fd8109031a01b49ea87f726ee2044206821b22a2341c17a85df0a663a7472d8e0703364e7c0ba81150a7e06e40a98121075638bc6eb859b14b6213c797453387123a421fdc0490cfa07d40fb86850c1604144c4422b884e30420e6c57d11510436345841b082a1a142068399039a043418e857107f608ac29981f703f229342b38e951ca6066c5ba8a8102222d5a2b3ca4d0ace1afc71a456783ee51bc72d819b0aa62dd2299c1f71e263a147228301149a066c5ab422b87f604340e681fb03ee14cc7898df11d0a3c5c03780a1196e1b2c141822b1d4914ce1fd81cd0d161a142b8841508360c74086840d07321bbc2b380730c7e14cc700463f8dde109c34586850ae207ec0fb863e8ddf07ec0fb8e351bb6248c72d4567884e105420d831d081a0e6402485df03f607dc2b3806f0c7f028450d82830f8a20c4426863f1d2a01147b3463f8602154ca23896119f5159e036863f1bb10fee1fd81b08a672764703410d87f606c40e6868b0d0a15c420a841b063a39047728ef30aa6043477c840d073239fc492838914950fee0e68415081a0e64024841b000e24141fd81070a6614c418e85670dde3bcc77c8def1cfe39042a98389149634f2377c9ff03ea07e45268a351362394c71a8e5b05fe1bbc4618e38946b01242ef89ff03ea07e452689b106020bf474a8f671c023adc9e386cb102a34522b3c4150836) (q (ReplayFast.packedGroup 6 0x2cc0d2826993fe01742c08267ab0a3182059c05d03ee07ec0e4819f02de02ca12cc05d03ee07ec0e4819f02de0964059cf2b085202ca12cc19f0d1601b433e816f0b5e0034a2e805d03ee07ec0e482591e3210ac0d24259833e1a2c036867d02de16bc4ff821f037207ec0fa858118c2148ca888be4843f27fc0cf868b00da19f40b785af1c3e38b421485810f724f940008c611d7e4d649de84db08ce083471085270a7e2094004800513fe16040fd81f900c229ea106d45d0c06003425940b39c0a38b472b819b016507ae17a8892838f27fc7458ebe834b05bc743813b0166387a0b7c415081a107c02e81a50032006c14a8003000a07ec0fa86a1054e032c0b741a5834a105420688650d3201740cf806d038e0ff422d8446838f107c0cf841b03f201740fd88750d4209bc0e241a580ba07ec0d2841b03f221d4350841f0d3209bc0cf81c50992116c6fe41a58cfa01b4345819f034a16ac0fc805d03f621d420d841f0d42099c0e2c41b081a01b41a981eb0d3207140e3868b08361a0c1068d2918b21aa47a3420d8d16106c341840d0cfa1a240fa820d181230143858f58841b1a2c20d868313fe07e409089f71bc22a943548f4e838b27fc0fa81f9038a300c56e41eb8d1e107c55a41c793fe071c76a416f9bfe3a4476a816f1c4d071e1998f58838b27fc0fa81f915ba04940918a9c834b06940368415081a1a841ce86c6834b01740cf806d0836105420681a52b06158419188b70d420d4a0d2c19f0d16106c02e86990d0601b420a840d0d421b1c1a98763116e4e64191419f834a07140cf81090cfa1a3c301945d0b3606d425593ab09e906d6264805c833f3cdc02e869708561a2c0fd81f50d1e107c20681c70bbe1a7c153819f07b2034403984a3019606d49f28003093e4ef46428442833f06940e3869f083e103415389ff0bbe1a5c345867d08361a3c34e84f503d6127c137819f1e4636b4152872717e1067e0cf805c83d710ac9f293bd00ba27fc00a8f230afa36b460e8524838f1a5c34e805d13fe07ec0fc8f471e4615f46d68c6108ce11d426d8dcf096600540048060838b069420a840d0dde10542068a2d034a042420a840d038a0d1459c41c5838e103402e81a503ee07ec0e48415083e0e741538c6b064a083410f8259027610a43e2883b038a07aa12cc06d081a1b1a10fc40d082a0e742ef89ff03ea07dc0fc821f04b210a44ab8965024225bc2cd8dc302a6391a12cc1a5081a10541ce8d0705ea4f943e482691b6e096471a4269a7ca1f246e782590712396a12cc91313fd087e0fb896b27ca3a443e78176841b103420a839d13fe106c0fb841f03f237b471f8dbb286e159c0a98a80838f01740d281fb0212105420681f910ea0054705839d18d60c9479184290f8a4f9441d87cf038e07ae6258e26838f01740fb81fb0392177c73d8ded286e159c0bb41a5834a103434f8415083e1a740e38397054e071402441c79e4610a402e81f703f6072420f840d055a01b420a83970c0e389c6ff8e910166066c5ef41a58d3e27fc0d284291d223cdc76a81711dd9071602e81fb03ea034403981b50196128c0018f570889069634e8f2282df107c20682a713fe07ec0fa81f703720a6c5068b0500f22f42070c007087d026e0038531089101760d2869908361a8420f868b0d3a1a0c07081c5020a1034036835305de07d40fb80751a4e0174786816f0d1e026c9f787470dd218c4ada826905ea243c21384b503f607e414e820d08ce019c9ec8d4f18aa3aaa0d2c21f00ba3c3425a81fb03f2071c25080e1038a04140fa81f700ea063c2ef8f0d084e27fc11b8001115a07ac45493c30afa06920f5c0e1038a01740fa81f700ea04140c784a315c61a6c487816912463b34710829b0d61071e20680e1038a107c02e81f503ee01d4082818f09462b8c15595c51e190716070890f02d23c344ff806d0d1619f420d868f081a071c003800b0696071449185a903d61a5c429834f0932371c2378d12843f038448781691e1a109c02e84b50d9e4f6410f854b1e6611b4491421f9c9611b472341eb81c2243c0b48f0d00ba12d41a581c5124630c479941c7836203820e2c0e1121e3c34664828081c3038434c81c500ba134407083d91e1a109c0e38dfb1c4602cc0cd8e4a838f0714786805d096a47ec26880e107b2109c0e38da71b5650bc05941c7841a119c07081fb03f2019c35088f4838b3c3402e84d11bca27fc07083d91c1a367c21384b503f607d40f581f703f200043e28883106209646db8025043e019c0308237002639e471a8433086e081c23185bd0aa20eb4181811129ae0a1c53b89d5038e071428382a884b30384786805d096a47ec34c8e8c81c327fc748805d1e1a05bc21384d101c218fc12c82150426004c17a8dc31c8e038c331c15327ca1f2408a42598c7e017426880e11d223c3425a82370cc6370c8fd8f1d0d2e094c12c8f2a8cc73c3402e816f084e1a2c0fd868f03f21afc009849700c2007c70f80e3016518fe0708ea701c23c3402e84d1096a07ec0fc863f046e198c76586cf047a19b2331c05d09a218fc11b8f0d1bea12d414287231b86198c36787b72ab11c8e011869b147d19b6a0f8dc28c7f3c346fa8779292109664ff8ecb29a60ccc79f40e180ba27fc7488f0d02de109c25a806d0d1619f40fd81f503f2) (ReplayFast.packedGroup 6 0x524a525c0750c0a120251fc64f09a200646d98227089217449a6826891a30bfc14288d094730b9468649f793ee088251ac475158223ea516c8091275286e037904490430ec441080d4942f285c2368d2e942f2c7c912449780ca017c28d8496942715cc6c7843490c311e41228860941b222c68888c71eda10ca505d26b05fe4c4a4ffccf5086611e47f449f7815a01024f9c6030a7527b621593e493cb16fc26295828cbf0fd432f478f8c861e3a4b0c4af095601d44b040b987720f8c05c49e1853224cc1fb41c185aa0702173c1f10c36043c17348538b96115442942498ea200e43558248812b192c05780948fbf557c05783dd0fbd0fbe1c8876f07de0bca2e2c03706b617140ab49db8d4213d24ecc40708260aaa164c2c901f126c617e8301240126262ae8cd28b631b549fb86d880ab112402a84408807172c13440498092348a200ce250802100c0acc5b102b10c261db83089303191c27d87d292cb07bc3108e6307ed13ce39e826881bf126427980de92c3194c0f34925823e0d6c0ab492383da13fc055864906c924762d180de8cbf197c0f2412d825a3512489d345111d243e315851304d11e3e388878e920b24144878aa9024a2a92487c11f02423162482cbc9151e048c5df48fd8b2e14f247ad23d234a0ccc90248ed8eae437243ac3b907ca099a14ed363285a0a746d9486581ca217e2ac826890a7143424f4839853a12c2419c3330b0204a2410c5112b49206628682688fd74a9c17f928a8fbf23b40e847cba54a091492647bd8a5a1c123bccbef047a0914944475ba27a090c8a347279bba2062391c23f1f311beea40847508f24ac2377c32b065a44b2363d16b22ee448c8ae873722651b0e1c1838524851a4628782688d1f08f4358468b841238ac21a4685ab3e079a33ec8fd24c249e42a991448cf70c1c814466d8be612c2334c66905fa0c1c96a4669a3160bfc8b04667a2d20bfc8cc466589f21392076c03901d9196600685388c7f051c0a7810d8baa043231ac6530cb216fa095c2251ab604aa12bc25504ae099a1e5c635079650fa318c6071f7e3f241808f968c0f181c7ec83071f35181e17f82fd1f4517ee285848b891611122e1c5610a6116ae2e485a68a6314c429c45a9801a002c0674567844215469f484528a670ee413340498092399a298c0491d91148e02495a0898b0124a7944a18092515a241c049149d120602487bc88c70124ac844598092517a221c0490eb510fe02495b0884b0124778441f8092539a20dc0492239105602487ea88230124262440d80922d02149c04905250fee024943287b3012436143d1809252d21d6c04929850e860248e60873f0124a20438f809219a21b6c0490ccd00c6024803086a701242fd434580920e3a181c0490d210ab602483d0855301242e142a58092199214ec04908490a1e024944485030124208426980920e82133c049073d07ee26081fb04b3001425741fb88fe130422241f9809200ac039846528be12ca0fbc04909da0e8431681c883eb1324004800300164d8c22c844483b30124264844908820014241848108fe171ca1683a10c4e072636a86db038f0b44a4141c589de4d8a0dac093287106c600d82152b1237f422386d10d921a5c2e986fb06ea19ea0d2c28b05aa08520cfc0730b8d05be03881d91bbd050e0a3810d86da059a03fcd9b123901762148bf6809306d403f81430092017433e868f00ea13d49b1407f889601fc2ef804900ea3d0c086414393fe01240388f43021a177c03f8ae309b6050c0b7857d1e6d05be630807e821b01240fa81f7082a1034086819080ff01fc79185730d4207e402e81fb10ea106c20f869904de1a740e240b388ae111203fc04902d201fc454892280ff0124487805d03f627fc0fc8875033e02cc03f815302dd067e024890f00ba07dc0fd81c90836105420f840d1152355203fc049121e0f643e580d9034a07ec0fc8049121e27b4304819f1152012448783fb06fa07dc0fc81fb13aa250402e8f450d964e144ed807f099227920d2c05d03ee07ec0e483d903f221d4024890f13fe0b6445481b1016638846fb8e4901b2054c4f6860903163d141c289e0833f22a4774416f9152392209dc85d1ad902ce4548dc680db2c245b34049816605bc0cf805d03f607dc20a840d039201b47b58e991e56381421493771022395c1ce80490712549a036c05d03ee07ec0e481c7034a067c345806d0cfa05bc2d789ff03ea07dc0fc813b12ae2594090896e834b01740fb81fb0392071c9bb935504b2069403980b3033e1a2c036867d02de16bc02e8685099250b466d860a84b305bc05981c71e5e096402e84150d0a108426486db050601120e3c9ff00ba16040e34259833e05bc743883900ba071e6308ebf09b6119c071c4c926c6001422240b38166067c0b78e87107227fc214805d0d1601b433e85af01c63a240e393e50002119c9de94a9104a14fc52f40b3833e1a2c036867d02de16bc4ff80b301c609647a08f2b0afa213c2994259833e1a2c036867d02de16bc05980e300e627fc02e82591d16099a12cc19f0d1601b433e816f0b5e02cc071807313fe3c642bf8f1900ba22a42ef942c843f005470540e3a8ba042430340b380ba07dc0fd81c902de27fc0fa821f0372096405982690502038c4b2428180ba07dc0fd81c904b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42fc86c90b10e6e436a03cd5350702555c312877d0dae145403c85fd04d11fe63fc8861185a02a466c4861815602b45f147f994c627a451b418b90ce279c4eb80af13b901b60368a7f024a048c53b409597362eec58e8b5316da0f6c04a4079aa6a0e04aab95050efa1da41dc86d70a2a01e4174818b180907060a4810a80f31df437f873b0b9a175c2ed85b30cee54d41c095570c4a177c3b4837d00f210ac36b84b52a0a0bd4375874903820b9476c839507225674a2884a317e2052426884c9094e0ac416a82cb05ae019c3fc880510ee467c55e9038900b446c893912110c23e523fcc0670ff201b44f08c0901da063439fcfa522e64634430914c83831df4a9a83812aae54140e087688e331cfc18c41c18772070436b43b5981203b21c0d5350efa1b5c28a86ff2a0a0ed4312865104d21cf439d83808dcf3ec48dc91ef10c247721dad5350efa1b5c28a8375277e0ee41f482670dce0ed438c944a876b19dc5dc40798efa1b5c37f86b500f21db43b48719070101e6a8283b90efa1bfc36b86b500f215cca9a851506ea1d2460886250eca514440283ab05ca0ba41ca839104ce0b5416582d7124a2fbc0a484a301a223b48f28573120a24c409281230d062a4434f83b491db15cc5f783ab0efa1bfc3a488ed14fe24c41348637230624cc5508ac713be2b1456787a509fe16d44b24933821e2e92498c5b30bae1fe2492d3610bb60ea4a5b865304d123b61d58bef02924792402d5352a0a1df437f86d718220ee435a81c083a307444028925151a29f4388809483a3191449a94690f1e07440578b548ff31fe4092812315322a5c53b8721153d1fe653f87f90c8a04845508ac3158a2b3c3d2886389f625923fccbfb17f2301c390c64109f61e9c4b241c18a2a18246024079aa6a1df436b85150dfe54141ba8c110c4a01e4547835304d2180432886530c9a1da41dc94510d6a1a0c384869f0dd2070439082b105960b5c60280d10e920ba4154816313c2460c3fc810f175a2d345ca8b67162a0f7c58480948ff32adc5648aa9076b08744764079aa0a1df437f86d718221df437f873b0b9a175c2ed873d0b6654d431286d70a2a1bac3a483810ed2514403c86e881db07bc0878adb15f22bdc57487a50ee62604498407985620b5416582d713c230240768d6f19662bdc64b8a7117560d8c01d80790766043c43140ed8f4e1dcc496892f12661fe43e8855501da2a1c59f8b2f169a07c41da836305320f7c5d640ed821e2b6c55889eb155201e428380ec93c3360c5df8d851962322c66f8aed173a1e9c1da836307be2782608c3752aae4efc1f483b904ce1b9c38c86830cee512a604c61b0c322eaa602d54f0dd10e061c0939c980728547f1823f1f99193e32785f309d209a2467c8cf27192ff6248873f0baa01825f8c30d0622099a5f7c6532b01255630184aa859326944aa851705912f9626494351b652f7e16c884306020bfc8124a1394265514475c8eb288d2f5e14186be96df01bc00b80e901a62dbc1ff43eb9cd62cda1b0c2c707d60d820d8c263092606c2028c42900a1071e3be84452a6a071c36a4bd58efa1b5a314c62927892da60668b69019d170e00680050b852b4611e824522a52a86568812515411e4e3c9912b23b6152c8f347938f2644942a991d497a3091433447938a9a152489044bb8c2e12ea0aac7110f250536088835f0aaa05340aa4bc989a203e2270c44d09f613825d2c12102462ff2579caf315da1c445634b6596ca2e743888ba4978b45cc8c39167225a1cdc89d4bc1895612bc03a860a977f07cc0f78a008977140421784ba97731e5434184190dd129be1ee809494871bbc88f42b5856a00d46d04a159f82498c12192468e473e7c3918f9690d719043218c888def1bdc435437b8bb60dec34143d798820f6c1eb8c50915728544558a52942b00e401a8ad893d329bc50a89e914860f7c08f8094972f2e443e58fd0972308f411f8ffa96ef35d41094b75a2be45942a4915a955f043c5574b61a28a461417f915e8f270f6c3c94843a0aa210c834479f8c2e1e7a1e1c3c32ac52d6e32b9556811333d40448bb896b30ab42224901860e2bfc11f8bc112011ff63fe890096af13041344a6188da50f240bc46d102d1e4675a8791276e14345304b498ba60f8471482ee96831e1437f4b3d88562e5a59dc5f913c92ce62b0853a966f10a434a41fb89d207ea598c19f00e60fec2759362964711b40df4b2180e6105258fc5950aba09a2588ce9b15fd284e2a683071ed1027e04e93b1013d1ef63b187bc830f17040c3491388da284c5dc473389d612ba070c5610882038422343bd922605fc1de8732961f08dcac44b0b8c5609a2582c2ef05e20df4192839a96073e247bf8f850e6e3e02572c32f2ae52b8e2368d2a95bb0ccc0954acd82120122560c25d0429221e214846d110d2afe19c95b6956b194c6fc47e381b232bc3dc43a588522af21c5c1b70ae6053a06dc07301b50d5e1d282db06ae1f8c1c54aaf86b6048c0aa4aa3aafa08d401681e888870ee42214a9d85d2557245cc7871172160a547c64f0a1609a2540c06f08290e7e1f18219042e0dac1cf4a7b8926019253ac5a309da1192532c3011d7a3522530c3fb087217f42584a5f85be33fc8d04a5b854208d2527c007001a0a72526c65d0a5d063e0cb818f077a) (ReplayFast.packedGroup 6 0x1a6434d86bb02b223b41a287692aae00c40c188610c9a13dc28b85af023a092409a83e704ce0ac41a68363191e328c63d8c5f16662ab43d285bd06b6321c32382e686c718641848b2c869b24b4497813911e61b8463b8aab1446171462d43458d4a1d2429488670cae1fbc13485af1bc613dc28b811d081e09261248661068a23bc1008773190e19245e74345868a192450f870f19050d165e686e3177909261248b2b18de287c6418c7f190e18842de86cc84930d141248c9d189e1f7c5e74345978e311c3ef8c8c849307cc30c879b124e16f4a348bc3188652fc50e411f81da1df437f86bb0efa1bfc076873d0e721b54a8283750d36056447684c3023e09a42fe9557096614a4004800d029e0ea20f9c1ed03e628220acca391a1a0f8c1a6403187ca00c208fc0ed0efa1bfc39e87390daa12d4a82807907820dd417a86eb0e924ecc26184cd041a30dc134840f0bfa555c9df8533096614a4433879905160b3c004800d00e60e5c0a38a39120a047c84c90af217242d42a5861e823f062c64085bb049103b63be86d52a0a01e41e086ff06ea1bac3a485f70d060dec9fe95710d0e19dc2d980ed10ce047c1a2871909a2083461b840f06ca05647608248857f0b34a184159881e08dc0338159057e07c401d8363076a0fd41eb864109f61e6c1fb8a7287af2e641eb8d7a87ef07c4320879b176e33c430d810f015a10021facba91b1a0f5e40f88f907ed0ed65358ba11b0e35fc6bb85070f4e0ed21b1c03b06c61aac3a88ff11f723f547f188f70e6e202c0ab42bf846e019c0e88507057e2a145778af115da2b9c3d583b58c82259215fc50703e60afc57e8af5076a2baa15fc0390a0e0afc0f987ab0d561d447fe8ff11f723f8c47b854502f620fc3e980eb08fa179426f93de82b3103c0ac81d115b22b8456d8adf15ae07cc1eb4365859e06d407c8267003e01cc1fa80d482b307c420786c52a4605646b38a531aca35746b48cd118421eac310836482b3186c087815914b235ac6b88d5f19aa309c3d3836587ba048449141598f5605645188a51142213f41ee80af14aa07c4320812106c905661608363006a2f8428481588d8b27f45c58b83170e2e341eb8b84868b54143be86ff06ea03b42fb86830cee505c1a243d78a120ed63208980868b1df436a80792a0a3b642fb80ed07821db4268826da5460a52124c3b504da287463d8c7318ee31bc310824884db0f5c1a285070f4e0c244b2892f11e609b4649864119050f5e5108a1f0e4228921dacb2b165227d45968b2f1666190427d81f30f350d166478c97190e327430d824885cb043c5348a6314da294c32088628523281c0878a6a8493190436241d193d627544f389e30e4227c208fc77d0daa047c251876c823f03b43be86ff2a0a0dd42fb86830cee505a076c77d0daa555c25195050efa1bfc1ba80790daa17dc9fe86830ed2555cab8873f0522060c2ef837d0b660dec25a82f50dd61d241a286e708160ac414582c5059a0b3caae806707560b945f7814901a24ecc25380ed100a047c12481d1076a0f5c087818b217221dc85a43d791563eaca108fa8876b0ed462b871119210ed6435810f124a1c4455241d196ca1c541da83d7165627d45928b0114f200dc0e8471596c61c445c743b58d562c645cc8bb703da192427d8980849351c48d18abd2079047e08f83b5150e2cbc5a68a0316ce2ea45c383630491047e0338c8b115635946bf86ab1f5903b62d9893100da241408f8c0901da1c5208fc11f15e51c564549145230209147ce46e7868a54143be86ff06ea01e436a85f727fa1a0c3b495572ae21cfc14881830bbe0df41bd84b507821cbc17a874904ce110c1f3839102920a5438c8211041a129c085800f0dce24c403688df0ff224e429588a5114e22b448188110e2a53a4199893b10d24f1c8ad493ba02600a482b4939a0c6066c8af47f98ff2483246fc32f2a751fe6569912f11be4822373c6e710ba0b848e646e7a8c2534c8ea4345aa0a1df437f837500f21b542fb93fd0ed2555cab8873f03060dec25a83c1068a1b9c133844307ce05248f946e785ea102c14582cd059e557403382e517de05249d986e68e7f1824aab41838306103a1a2c77d0ed2555c08e93bb0dfe54141ba85f70d0655c49fe837b0daa12d403c834508160a3414582c5059a0b3c6e4806700da182406882f527661fe439f43458efa1da4aab811d27761a1ca82807907821bfc1ba8267068a110c1c8806d0e320a4414a8939042208340da80f90216382a49cc77d0ed2541437f837510ea555c9dd80d100f20f04133839108860d141068bc50ff31d6c810819b219117de3be86d50dfe1cec3fc42c3858617da492cc991946322464f8b350b6a1e9c27e8964812b24e449d82010272186464b8095155a249462f49d799222f1c6238a6f18fd06ee1b181bb174a047e617811f1a391fe626184cd04d217f43ca95568eb7062c08787f88e471c8c568875a930316d43cd46198c321dca3cdc7a70c321e6a49ac6d512670b44374429187820a44149839106311e6e3cd82010ee524962da8aae91db19d4312944a90cf0fcc01845f786b2092610e824889e71df4168834504ce1db43b487990f2e17dc27986870dca1a0a279c4f30dd12186312864d04d114ceaab93bf0f3214ca03cc77d0dae1bfc35a80788703)) (q (ReplayFast.packedGroup 6 0x340418827099620e475a4083800e039409494090a0a119c310853f089212d48a4854d07e618dc75790511b5a46d408092571b5a066c2a1854708563afc73293e527aa14843e787e1157a05d4041837f124518dea04812901ca1414310853f229215341f98697250610ac60043f3885649b482783f324e21a5c35d849303361c0c9398fc305ea27b433193892362352408092528c435024937850508ce039400686151cca22b48a54505800e36ca27ec00b000e1f943fd80831816045a072d4090016001c0728d7d0a0a042489f925724a61a5c34d842924ba49142c083330f8a3afc4e98a331076119c0a884fd1f7d14160728d7d2812002c003926b24ea495421486970d36502c93d924b0b020ccc3e285048c3700349db88271d6a21bc2e8860f89e209a21f9d26d0d364922072d40924de49dc2f592650252001c00680e507e6112422393b7098e109429a85df0c0617e4134848f228e49fc828838707490fce00680070b8e0fca094c60f23fe10aca04800d025249b45fa857d17ed04a608280ff0bd650240058007001a1a5c34d861b24e6493c93491b9229a49742be832b104a200c9f9812929e2088c0a88fcb046e29ea30dd40924de03fca0489070c33003402e45eb869617ac307d2770bef041c8ff45eba4fa1a5c34d9283069617ac93b450594663afc4e9883b1f8a119c28245eb821249642138417249917362ad85c58b1a14d22e0c4cd04d1161e2158b888a670b4c69f451d8e6215fc19794631929142611f936b186508b61168e968a0f03fc90b42a986560aa2282c15109fb23846c9446188c22d2c5188035156513ce87a829b252513862f7826888fb0bfc1fb44638e021c142e98e2888870c941774439801200340a5440f8ba2118a200d019050a434a06fc2d708721c3401580de87ef091410343f5804e208206fc67901bd0fce2ae886487cf040c24041f18dd607c21edc06f0f210f5e0fe8b96829b17040a643cd8a9a29920fcc4ef03f105be33c816e82e310a40b843b5884e2dca1d6d36511250ea62e88880870319042704365802a2ff21b1c54d11d50d6e0838a4a86af0f9454e42bf86e20afa194c56119a50c260148a5a85cf00bc53a42e587b61e3a0e2c0730389069600d81a485af174448742cf8c4e2a22161c3ef29890b062159424856b382c007806100de3872154c32f252d0a462e68268850f146c07b420185fa435a0f9c77d01d50626180818883a309a42e781d083e32dd42a685532565077e2a586ec83a303e407b82d3075906ee3c18180823f18ec08f4095812a4b14194925283170b5cabd418985fa4a020bdcbdf108619ec8264159879e0d5a08fc6650c223122087c2c7054d03b68e7832d23ed026629f803a812b025417e82ff22f502569da914280f3161c3c3403b8efa1bfc03c809905a200ec35a93ac8077541403c809905a21df437f83750782099c087844307ce025401d851d0d6a1ba204ac0790efa1bfc04c82d10d82520a01dc77d2a0a01e41e086ff06ea0264168826701d600ec08f810f07d2555c1e686eb0e921ba4076868109ee1a1c384869f28ca07cc38f9451031224144eb80950f1a3264651886b1301047e3be86ff0d6a0262087c77d0ed21e5c35a80ed8dd21a1c34140eb87e60f943b4403b846e01e404c86d12a0a0f043be86ff06ea0b4413384f30dd61ad437486810d0e1a0c384869f0f2e1a7438f87692aae0e440c480ed029208dc03380d108822554087803b1f5e090c8e0403b83160524075875b184600ec363846d0375043e08782431f19043e1c090dc81db034411b8067029247b47fd803b0316442a01dc03b184503aea28806c81331df437f86d501da1ce439e88ed013209240f340998efa541437f837501da1ce434d81590d761a6436a873d11da060c03c86bd023e1a941e086eb0e9200c40ef830901320d8c1da852907d21d9434483d104ce18dc9ff82b105d20aa41d48067021e05ec0c581d111e603ac16089ee83a324bc46282cf15f60b0c5458a9f15ee183c290816d0bd503ae3e888f301d60b0401c8ade82f7043c0f883f503a205ec17382cf125e23cc16083d71aed05ee7e8817b05820d9410e835a82f723dc477817b040203ac15a82cf01562fa20e8c291058223bc10082cf050e0b9a087c6710cde19ac1fb81d105ca0fd40878a0087ef141c28484ff1abd0ed63be86ff0daa03b439e873911da0ed4aab410f8ce2043c362850509f60f5a1fac8ab0076043c36243b58bfa079e261826883130ea49b0802100c6001400380cf0552194c1f3818903cd0d6e1ad8b5086cb2b2c68f810f16d50d8e3be86ff0daa03b439e8739069a555c261886086b733840878ab8869b195ca0b4345aaae195ca2542c39ad2361c6908a6d05863392160c2c10dc10c263be86d509861df437f86d501da1cf439c88ed04d217f43be86d50dfe03b439e873911da54141ba807904d214cc14595570efa1b5437f80ed0e7a1ce447681832a0a0dd403c83c10062077c34d86bb0d7a047c25080050012018c8a49155047a3e82167cd0b0c320c245cf41df8a2e0b3c0da809301f209a413381df003e56b2173cd631a36337453382c31af50a1e52e8a71148a28ec226821d253509263b686510ed1060e2858a8f050e555a08fc77d0dfe03b439e87390d4a1b54a82807907820dd43758749023e) (q (ReplayFast.packedGroup 6 0x1c3429a8ab51042485c10692ef07564ac41c3851309321764164822f06ef109c2148325024605248e941a38d2608a42648429084e03747ef83e703a2202c10692ef0a5e485c7808efd0856068c33b85f90b7e13f419089bd138226fc4dc894d09fe178c01c80370a86262c4af811d06ed068e1f3880b0a5e37e4349822903450b264ac80ab12c508a628b891683470f9c72181d107ce132421380dd085243bc41086931fbe202c10692ef0a5e485c7808efd052e10ac83580d9129e25444a284fb0372150c2f181a30592250c4ec944e81bb0f9c0e884c9084e20fc34385130a2a119434e8699005608a406e86830c964bea41fc80b03a20f9c41f85f9094e1a4c29784f700561a6423294190a72040c25dce43097520fe350883e8d27202c430851310861a4a431c00d0a7921860e883e710c21a4e213842909924ba2117c2970d2608ba40cc4e110311fce3f9889c90c3009423248438d421224270883f81b6022a41cc02b270108a61638228904f1564270482192a62734055897e89fb13f41c18389259113f6905838524550f9e1f384a50b8e13f2402c5610a690f9e1f3859089fb0f9c25284a303a2109c215842909924b9426884cd03ce1204213842920d610ac97285bf2562041c8b581af242e066c4b78535084e10a421592e522d6041c90b819b0206474c25a853f05ae17542ad895725d6054c091892b1fbe13f442e43e789460744276880b07ce0e3c402841e87cf202c27684a30a1607441f3881984d218ac29a43e79032128c252880b07ce109c0e891d90b7e109c95b8fe50a6a109c29f855b0d424c0c8b8929306020cac52f481f884e43d240cc80b03a20a2601284ef09da129425184d103ce12242408535000e1754144480b8856109c26492f2900b15640e7853690071a8427947df92de25d438589728fa7192c36492e68f4b00840324797860e25a44ae89b288ab162c2ca841f0f2e16542c5841f09d2115458f84408f2f07ec27084aa8eab11fc2608dfc8d57440c06c8ff28ccb0064a3a4657802e51d2325c64b13a2272c35589908c97192c4c686a7131d192e35686a913910b9e0fd802b00e6036c27794ad0eaa07e432686091d6a0b9c63e84ba891b123413445a3883e15744aa88190889168627a8954898b0fa4aae432983721312070c5c30652109407043db80320f6a25dcb6901fa37442058d5882570ccc095441f898e2d5a0e8c7df0976074420f803b2aae180c2f98b4283a312ec0e887970cae079c401859b12aa180c6ab834d09d2148c3b6441f8f2e074420f87df084e10ac2b9864b03ce130c43085a10b2a168c06d86a10cc9192e32587d1097607443d289550c0613a429187668f4b1f7c2b6464b89761f7c213842b1aae4bca27bc6a1011512ee3cb81d1083e200c2ca81e70fa612ac27084f70a5a1674a5693e10b3654bc3ef84270d42116c279808b135a26744bb899b13421e9432581ed0b7a12ea20fc0750ff2107a401c7df084e10ac97947ff8bbe4ab220fc075083e12ba3fcc4cd0986218424147ef8d324bea3f4c32113311f7e22c81d08fa7117c0e8445983b213240fd8459285a12ac00284551b6507460e8842908564c423e8c64d0caa12aa03dc9bb129a01ec4b5473380e61cca0e8c1d10b2113161c187fe83a31e5c26481d109c212ac32a898904d1074626486810cf2096429684c503a200141568db284b31104224850d04b11eae269848d27cd1e7e0cd89668f2f172c2e48797099211023cbc42b084e16442c592f289771e7c25d4591884e10a497441d1aa0e109c21484b309560014004807300ea079c26184c903a2172c2e78061035e1e5c2c8906b242e43bc8b580d9144d1646213842b0ae61a842c585930b2219923cbc4270852531c2c58fde8c4b52b431280da85cf00bc27782e709821e5c232479b8afe0c1c2a68f6519411e5e2c982688f23158401d448b89a6122a39fcc03142a1cfc1229290810f0a14043478f85e60ee4177477993621de23c6c5950b16079a270c5f909c1079e26681e68ef7305c3b9c389070a48223b2c54b1e691d6e5e886068ccb475487892f724324a3c67386648ea353f47e9473f847a285239ccac104cd1cd617e8d4e8e430a6c79d471f849a093c133471980e613245f2942d08924d34598856a8e2b111cadd84448e1f2d1c60e94a8825706e414d812a8e0b042459046f3a3ae476c8ee9121120246ba373c86f0ba209a231ac6351d511b8e32a80cc8dc3109c9eb46d185ea0c9445b46cd8bf217bc42f83aa8d8f15242bf82c08d8b0fdc02dc05b17691b0621a85730fd11af63658ec48d77109c1f9467b97e205d21e1c007000a0e5444b8f430c120f0c0ca413da80204f462546718af62cdc9e094d08cdf0954184466b8af61534160439b8d960cb41c2839a8ccb06e456e466180ea041c20a46518af62092324c46f1dc10d7637983cf06ba1cd2323c15100cd18ee00894748c6f0a1478846218a961ca22f5c57f10f108a6114802b0d32009406e826e8b83009c06a40938126345a2a3c37302cd150e320844d0b6e22e2299c7050db614fca134505881614ca23ec77b08f9117623c948487e70a6c22e4393a1aa4344857909b16ba433a1bfc7830dad05d61c982ef0672099a072d3d30b8212c2041d409001a17ac072808324be498c34b9269025315ec02e4083800e) (ReplayFast.packedGroup 6 0x138475c94ad0b160eac054832109ee2662164c037096200340e885368567006404f429980de027a06ac70b02421404a76407b8b2200dc75c81d101aa10a466d82b3064213f403d88a1063e02544d7407b81aa00dc75c81d105660a6421484fd0642336c2ae85592ade0ab44138269285a541c25589c10cba06bca4f897900f625ac0b68a1a8567336c1d585bf104e55bc156c50f0a32038a14cc0a908520c8427e89988463158466d82ad088106869d9942d03421b62117c06f0aba08bc1188827013e146c22242318ab2157424185be845f18142df8b59080908a6275860e83cb186c9d241a1879206820f0d0dd1f12090c88041b58d3209ac22b8dfc8347006c34c826a82ab4eb4071414382064fb2054c427015210a49748037295a109c40141238d424ba207ec5d10b960eaa05dc0f7050e144407140af8cea19dc2b540a9815e03f4054842b08524c442b0855901aa00dcab78519017502a621480fd08564c4401b88a124de0434091931b03a214d41d58eb904b24edc8bc831f09c206bc0544123806e074466d410d8bde262207ec037088210a401b842b262203542ac855d0ac203f400280e30b8e1a44ab740fd806e111206ec0070889035601b80d183a24f14062c00d28b902ee214803708564c4405cc55d09c209a425887d110c502be057803708561a84a568757220502be01b80ad88aa07ec66b8827149e14f2055c143029d02a62ec8796812f18ac42f409188264fba02bc3530a6900de0e883e7101614bc01b80570b7e0eac25385f9012202a428b84e10ba607441f3880b00ae16fc2fc83ab05ae024404984c90a5e00dc25380a90a2e04240558097015a382c72195a4815b0b4c28b808f009a03f2055c3e710160744297803700ae16fc25385f9012202a4264842708520eac16b8093242e042442d820d0a2a1384ad5916b01560354007957f011e0794ace906b035e0d1c0cd92ed08761f7a055c01f1c860eba054c0cf01a2009cabf81e4812f109c21487d2812700ac23240918992109c21480970172025c02b81d107ce202c29794430b7e17e41d582d7021210ac21480ab139a25f44e3864503da0f7405485b712a2145c04984e1132a56ac2e982b312c6273c09087a906ce160c460829907460ecc048896c8157025c02b81d107ce202c29794430b7e17e41d582d7015a02bc28b897f12f613842e989850156260c7219574815713ec2db842708521a9c1c087f308f5025e02b81d107ce202c29794430b7e17e41d582d7021200dc2648427085610a44cf89a312ee266c32285b709f6207c05589470a2e1384ad585d312b626a409083670b06230445e880d1122055c23d80330d4e10744d34057806e0f9c0e8880b041a14bc2648427012e015c3bd8321017502b605780ad128902ee213842912f226644de80af0173200c8774057812e0f9c0e8880b041a14bc264842700ae0c843bd8103023a528405c89b507da52e205cc42b085227144de89bf0e2219040aa8a2d0b11015e04b81d107ce202c2978037041a132421381e303c2503c02b867908161dec4cc89bd015a2f244a64097806e0f9c0e8880b041a14bc26480a700e6025c06780d1004e015a04bc073006e0f9c0e8880b041a14bc26484270852145c04b85c101aa000c015801f0052485c9778fdf2562474c0da928d070e0cac17188572692088c11b823d042a497a04bc0a7006e0f9c0e8880b041a14bc2648057023a077440c85b30642109c21584290ef626f44df86410b0622f441184e680af109c214865f06421dec4cc89c5137a26fc1ef864109ce210449e940702aa1c2438589b513860fb41b7834e806f0f9c0e8880b041a14bc264842708521a4c06e921725de068c03980370a2e374405f80bb011e015c9588387017208bc4df8979024a003c08191d2806f068c0398693099210a421380dd1fbe0f9c0e8880b041a4bbc2979217012e031408685bf0756177c386812304520e244dc803712bd08a61928297084e10a41be8f27108e21349a48815044a05e494681b71505048e0848c6b0f1e5042086c42708524bbc90b92b1070e08bc192810d251a0cac8e981032b35043621384292562485c9778387045e0c940148321137e257c09191d30206052a062c097034601cc05384c907ce0744405820d084e10a406e92ef0a5e485c7808efd0d260a5c06292b101720e1c4de89bf0c8213fc271889d11362024117810d251a00a406681b71e4e213440a81790bbe178c29a87870e1a16dc4dc410d885610a4196832b0b11031608483ab28a6043417740b9841a14bc190409789920f9c0e8880b041a109c21480dd25de14bc90b80b90642132440580dd03a20f9c29784270852485c10692ef0172025c08485bf2b5617e40f340b98712253204bc3e7099203740d1807303a2254c4a08229101608342978097023a18d4190409783460f9c26480dd00e607444a98941045203142dd89510c82202c106852f084e10ac21491d30b06040c0a588c1001e02e440689490b72250c31980971c1d08a62138429019a2514013812123a5068e26483e703a2202c106842708520374977852f242e1a4c14b90ef0452068c289870d09320eac29a85d925622ad41c38821059225144a081b906ee474c3dd894b0206051c118928c859307441f386930452132421380dd085243bc405852f0346)))) (q (q (ReplayFast.packedGroup 6 0x1a8a1d4c69707511096961931d29fa43f21d4c60328ba27cc2e483a90b32512a1d4cb5b0b5d02563a08094839f073c2128534812b1d2c301821b0d461d8400680070016040c04a942d0c0612cc9e285970ade0ea429a858d0ff10ea625a853f10de0ea414885d50c3e08dc11f823d00ca3faa2b7d2e725624bac2b791d28b2f165c52385348ec3180c0b4945d13e623f4392858d0ede1d9c1df83970a46102c0f3829512aa143c36c474b8e821a5c961907b263a4c6c19688d080af0a442d780568b43216c2d0472b8c0616fcac185c902120fbc3aa872b0d2e1d2c3b3862d2aae15c43abc6030b7e560c2e489e5000a13243e885a28e57086c30189e50b7e560c2e4800502121a8c47e872b0e4a168c45b87670dfa36023aac6030b7e560c2e4845f0b2a079c2554747804a18ea3a2c5531a311cd683192cf03e234648af4711804218ea19dc33b05dd1c2e385923c8e1b481435092268e171a7c90244d989b2071a0f0c1e100751bbe4738b172af11b9e89888351c651ab67198cab244118fe197863e8d57100c42646a9865a0b5a24cc28509311a9e19782d68d2b00a49d246938e621c4a02dc05b11f51a469058b232339056616d8e811cfa056232fd04b0cbe3eea342c3070c3519ee19785b88cc74f3c23d465f9b8a431a32cc62f1f75193e11b861a8c970e14322c40318e918fe17e83468c6f100c41d46358002220a01ac035162118ce01a87348c5f00d47884623806a1ed230ec0351625142601a850887e700d41f9461b806a4db2307c0351eb5183601a8bd28be300d431b45e3806a198a2ecc0350fc5170601a944c8b7700d43b045b9806a26da2d9c0351579164601a876a8b0700d472a4551806a27ea20bc035082d150e01a8f1e8a6f00d49b9451b806a4e0a28cc03522ad145601a935a8a2300d49be450b806a232a13ec03504f90ae601a82b88a0700d4a5144ff806a3d2a27bc0351a1d13ae01a935089cf00d49b444e3806a353a254c0350ee9072e01a81ca894f00d445f4499806a23c2248c0350f71123601a93d4890700d49bb447f806a4f9223dc03511c510ee01a9394885700d446c4429806a2372213c0350d29108e01a88da800300d4000441d806a235a034c03500d10c6e01a831a883300d49c5440f806a2aea202c23f2091100e01a87c487cf0424081835087c700d49c743e185ea22c21efc4751b590f760a2949702950ede6f5867a875f15ec48643a3806a246a1c0c57f066653c46ad8d9286cf00d41b3437788de0cda1b7c2231d061e8a1b5c15110650d9e196947c86c30c4c6918d0708c60f8c3b1878507390d4e01a8cc117950d3e329863e868f00d476e432b8a7e2c1a018c25100463a4c018823485af00d475842d3857a1f3479d42cd916e0e7c68342c9a6aa4fcc09e42b78be2564a158c49109190abe2ea85d100c10a462858b0a850f40948179029204e15bc819426f856e0182100c2850e8907b62bd81e18a7e0b020e8c64d052107263268402836b40fc83d8581212106ce10090a682c71a1c0b141a3a996516209bc6ef26fe290a07bc285055d03562a8822281a31a140a340a988ea290479d407d806a4d5a03dd5570cb6512a02cc03526e100e620c82aa806b01ec214842b006a4c4201bc0150e3100d601b94ad01a207ec09b803507b203da01ac0d107b200dc01a842b00720744350808b0152034434c813704d637f445089a300fa265c4a381fb00f61a74255840f135a1c443559090807304dc215807b01521a8402c808b128e261c01c869901a900e61ec80d0806b1a840688137006a00dc0da40358d42022c350805901a21a6409b803703f610ac03d80a9128e261c05980350072256c4cd81d90baa07da09bc0d1006e04da03ec03701a204dc35080d1006e068c6fe83d9050e01f402c41a38116034403d80a908561a641ec81fb04d603dc4c3894701ab078405980d920b2090c84040b39f9e3fc411f8fc480b3034402c842b00f602a401b801b11423cb43aa958919da022c49983e128a6261c4a389a71352256c35480351fe101f606880b3084e02a401b836106d604dc4ce89470346140c676826f04d60ac416681fd1142224c4c9874700fa22644d540b381660764068c42b084e01ec97940b38d42022c03d80371e8602cc257886f09d213b405486e7133612c432785d3135203541ec869901a251c206ac0a908561a640689081245a06bc3cf918081a302a435386ad134e04bc4c340b383a210ac213807b0152002403780b30c4617f425486a108ca022c2e8826908fe121c28d90f1298e28a483640b3801a002400280371e8607443a4807b095613a427680b30c1a18b431784f7015210ac4d589a3134a259c31c85e9076e06ca059c0a9006e109c21582690baa1a840598685028e022c878921912ee06e48ea407b806e01eca5680d100f6035427b82c90e8e00dc03d8eb9015a0b5c68388b7077e0f8c1ce40d5806e01ec75c80ad05a60b5c05482d300f610ac01b8eb9059226ac0e484e909da117c4d1899d0c3a1e9c2df9443095213844bb869d0dce16cc2e985d503da1914211899b1352256c06a89ac85af02a4213877b0fd1072603d803703a212bc004869903921192169c4f700f50b2601b82c9095e074432c42c9806e0b2403d8eb91aae02b421384e909c2162c1d5877b006e355c164807b09d2) (q (ReplayFast.packedGroup 6 0x3de431884e28887018c04986e5088618542018491111a20ec3d784010d2e1dd2200c4010c5e3e223bac7351eea3fdc2718c4b18d20bd419281c31f551cd611e8ba708de27da372c06301261a5c30a88ad0b9a08f40dd86e51f4a3e8c2a495288dcb152ca9490071a323dea35ac4b509b604de79a8d8b18c104d61998c3e80c710b40498063026e1ad409a86c98a66165e301844b001a4f149e984b30b1a165c27a46b5826e024c30fc44b0ee904de34b81368bb70824422827a826f018c04985db026e187c312c6030c2a2234299800d020612cc26d9111008e105c859461fa1ce105c88341378bb6024c30f80ed8c06100c299883b001a040c62593c5096604dc25a856f09b61a3427580ec8c3f176c031842d080621740dd87351856457ca7e91868bb7018c04984432206024c221806308060a6c41d8e31046e1854441842d0376187c003800b0202176c3c98c652659187e625832505de0bd427190828887180cac1853f0b7e15cc2214533a8ba27cc2b9853f0887318479a822d89b612d44aa40638126518430a8831109a21744418063045a110c30f823f1a6a331c299901e8c3f43a480d838329220a142c9c2e3043a09ea221c22d00c65184426883b1c6208fc3d1422d80c608b415ac6972222105c875422d8d2e024c30a81bb045a518441d8e31046e164a116d5470ca24cfa0ddc03b0efa14fc79a84b52a6a1b5414186b510da139a031c5cd047e08b488580930c2a220ca30883b0b9a08fc11682b5086a119c79a84b5046e110c0dd80050012018a15ac34b0a7e152401d82b48bb73cd421a84b508ce06ec03144438696551c15a803b0efa14fc79a84b5095e54d4a9b86d4856b422c22184e2821f043c031422d8126173411b8615045a0ad42c9c6970c2a220c44680050012164c25a81bb00c6119c35b8d2b1dc21b543be933e8b27002400284830f6e3cd4367853f0a92119c01d8063211e035c3cf42b58d2e2234aa382b5095e12c433684db0bfa3734134933f0dca380a15ac69703ce17f42b784b3267e136c6e6422d8d2e173411b86150696112c343867709ea08b4aa384b3095e177c25a8f350a7e00ec14f933e845b1254343800500120ad403185db021f55d4364408f8d32023a04ac0250b26056c0684093821e024c7368094811f187c27794ad00de086c04788770e450256312810f0126025411687b10f6a0f6487a47b58536518441d8e9707b24bea3d8c06f0f623e3488584790c5e000436782832a8e12d4a9a910e8f632e441f9422d84361d1c1ec834b0459189634c810e811f12d4015867706964dec047883916d20a5c2c9846508ce4d4c219832526f221ea30fc4ef0cee1d1c244861e8127043c04a869901261ec4a5684b505ce0e3c0009461110620c469a907129123de21c7d46110622e44a48908885cf036c2fe862509de52b401582e7071e11923d8c093021e1a6404a87a7a8c220c43d3823f1a6a0fcc80e47a797220fcc88540cf97221732049c10f012a086c0b48025019e01cca5684ef0c4a036c2ef85fd012609a42448a4908c9033e087824b019d1e7e1428084819f043c34c80950436033c116c4f3045a4bea067c10f0d3a02543cf87a7075243ac88880cf203914cea3080010c3620c444182f5040a0a0c3be85328f4f1a648859461109a1a643d1c29b0f460a1484447a384f60e0c969479f812a043c34c879f004a152c00088830e5210dc21a8005096a119c0dd8063046e17320ddd5750db206ec36a479f8f3e46222e6c34b0b991e7e853820120611dae34e876b0cea17cca25476b8efa00ec01286990d3a15a45a186870cee1224a258465094624d4a9a42b3817a0aca1b1c28506c513de34b931c88870bd42218c4a821f02543b5810f20f64c5c212c28509ed043e34b907b050a043c006807321fa10941b1c29b08062134271887104f5043e142810f0f3e4d8c264942d0cda45e42ef822906c6123c98d8b3108811e7e28f92e922f2152c6f382f5060e5432087d0fd07e608f47f6810f0f0a4ba206ec21f056203723cbcb3100751e369e787288f0f53040334785802a0a723bfc4c907f11dee98b889f22f11dd610d86a28ed70f64974809500de043a3b0c23d07e51d2e11f85cda8c2186c41d82f50f61043e00095470e52026498d4095812a17343b0874b0ed652b4087476b847e12d48419491050a20c43f2936723051d863a5823f09a252b41f991028e971a64992443da596418c10090e6826b4c94087d0830402440a067cd35272633e2049c02509de121c28b8093087a2da4067813503b6043c033472ba59a1bce20b932c8c3f4d3c5b845cd812a4c421d4c23f07e5078e3be95350daa0a349d640958e5602540f18955278a117c06241e38c060adc00684b327a6078c22f84ed012e14d215bc78d28b9078e25a869d056e180c060821b06a2036c34c81690966117c276853503c614fc43785710baa0a241358f350de61cfc48242b78c06030406d869901c20ea420d800500120034a2e89f3056e116c2ca853f04d2117c25584b50a2e09bc10d80010922220c9a4843709e61cfc110441b8c060ea425993d308be13b420d43a98b162faa04ac6032a0e0252070c0e11009025604a860304360ea400693c509664f4c2b786a30b1b17340c186750efe106c39287668adf12cc34b807a8753025410d83a90ec2) (ReplayFast.packedGroup 6 0x1740b8820702d2079408983830002518442e82e105fa45c4612918883cb01bc00c84cb1d6a089ca8d82b303c9081e03083d9040d03ee3ea957701f5081e02e80610126081c139838300c201bc049821b0002518442e82e105fa1c8c8c483f3184a427a139c20707060004a30885d05c20bf48b8806f0696309431d8021224d081e03781138706147c254841728c22174170869705ea0bf4a96919680bb01841ec806100de024c10d81690c8e017424986690c4a04742be80011832120c63088ad1062204426d84b30d0a177c39f85250d62081c102811304e605da342cb7f1b89189669292b70e964bea2e6d3cb10f5124e8b8805d0c8e018410d834b1b8a1c8c2e6916280bb01840378093092615f402e449380c2024c3128685092613ea342c66900c11896030806f0126000432886248c8f0184049950f0c8e024c030806f0d0a19a435a90e3216a43cc080874a8d6b086c60c883b05360fcc74b873f256a1fc48eb46858c8e018403784912692429c10d829b07e63a5c39191610fe2449a323c0930c8e15f4030806f00b9191e03080930d2e191c249806f0cd243e48ee92bb0ec21fc47f34669800201bc31046478926189634b806f22e644b48b3949906de1fc47d2449380de04a2143c2f52a550996264942d26c6177c26d8a2a829306dc0a440cf81321ca2031d3090d2e4bf2030c06300c2099424980cf00e6086c3128287021e418c2849080850f40b4301841501c20a1c6a146258d2e100c087885d20c633e4842449380c61c14030908304cb033c031809300e6080e000812d915a1324a1693630bbe136c7328467190a1102042d42d26c6177c26d93de80c3033c031807300c2021408786ba810b018c0678061010a01cc34b810f0e55033619685b8810b1c148c18403106234cc3cb932a80c3033c031809328c2120c41887b70c8e0a1469a8061010a4d9c25a93ab0bbe4b4c052c38307490216049806128c220c469a918880c3518414280730c2a194424187b710621a5c030954d0c4a08f410182fd25b90186039801507f20294249801f043e12d4263808501ae326c157806104ca08a409680cc8c8f024c03180730c2a194444694611062033c1428d350c8e462414284830f6e518441880731a664d9c25a93ab095e19b426d8229266e4cd45be8c610e7647b42b9872c8c8f01cc30a865109061edca30883b1062147c34b8647200608f41118203064a0bd4ad487188c8f0fe425a93672325033e067907100c6033c323809300e616f48414647819e018c8388073000207fe394853f007633f2067c0630126033c0ff84031062213442e8647050a4adc2c994908c8f100c42e884d106201cc2de828529224b342c9c3830b2516f630193c5071f1ad425941ff819e018c049821b28c220c40ff838f0b7a1cfca4845bd80e6185432882850c5e18921c7c1ff00e618543289461106216f43128d35071d07fea30883103fe1a1403986150ca213ea0ffc0730c2a194444194611062147c0ff84e31a6a0bd4a96866883ff11fc3e484830f6e51844188285292208dcaa6819b0a96020421a811701ae119c32340cf80c6033c0ff46bb880620c469a932486df08f42378a0d106220ec1b745bd89221ebc11e846f0c5e556c54a41ff80e6100c418870509c60bd48c18d332a5a4caa067c063012616f40ff94611062033c34241ff8b7a518441881ff0d0b34d497d41ff8c2a220c1a581ff0e9646222dec5bd00e6185432886850d2e17c47f346858b9a08f4312c697200516f603986150ca2220caa681ff09f71a5c98241ff833611fc3e484830f6e17342a58237086a4e7c08b846703fe110e0a8808101ae019a087c4c92789018e0878063088613ec80d90130a12403227dc4030b79110e031810f08860804201884d0f45018e087806309f6189480d9015047e1aec80c860301c24034342901e8d77043c27d80630c4a406c80a8a4f0e95189631286bb084a4404301810913e60384852853f1a32443235dc42521e51896a3085bd906234d488544fb821e03b4221c3f3047e422215ac53f1cca0a7e3ff93c2845b22b4446865103db00140ddd529183a34aa087c10f056a06ec34b829b021e024c34781ed0efe3dcca7e8f7a83db024c14d868f0376043c1428403109a09ec1c1877f1fad06ee08780630376018c08782850536100c426827b07064ada0ddd05f29fa1a5c83a410f80c6043c0dd90f50eae440a0ddc09303760a6c076868f1ef103b614d840310762134625832501d906ee031829b080620ec42681ba821f043c0f6823d28c220c43b09491203907b67c694611076213414d8c4b064a03b47bc410f80c6024c34b822d021e40840f69014821f120c3db946110620a14a2a9491046e444430a888d28c224243a4857b053e0b043288d2b18c217942f080050012119c2de84fb0e261cbc08741ed83da0292116d4611076213414d81bb98960c94076877f20e103b614284e317fe09ea031c063012603b422181bb045a08f435d41bb83763e247c5861f8c52003429941bb885a06ec364861e888703b403187a683773fc41008f7481db018c2168093088606ec07686e51f121b2431246e58126018c22181bb01da08b62378a951cca08b420046258c4a3e22076c6970ec203b43a88ff68377110c03182b5012618544469461107612443d787350376))) (q (ReplayFast.packedGroup 6 0x55840008f352a8e14fc01d91f0840701ac90e80a900fe01acab091a4815301fc0548c370c1201d410192b702e304140b84203869630dc304807502e2136c83382850367065c8754171872a05c432d876e832f100c14d80b7109a06dca39827a82e3516c1ca891f032d02a6035921d00d60d2c1018171241501fe035807f243a41c47a18609186e136c03a80a921ea08043f740a981fe43bc05b81b7031d01fe03f806b015201d4059c0b3209502a603f80a9186e3d0c30484db096a0d2c0c781b7016e407405b8285214e06cc2a587c6816f0a6c05b8482815301ac05440b38c6644da03fc06b016601fc1398075243909ce08e8c15243a04fc95b407f80d601fc03a813c80ff0d2c035813d1e8604fc25a90eb20ce0a147eb807f18d904f691390c72096080409e413f8c120f0ca2d8395001e04fc0cb40b380d602cc03a822da44e080e863829b080620ec74b813d8d3248d2059c02100d602cc09e4171a08a0d8c861413d823a3054007921d07864ada059c34b001e01ac05483c30eba457484e90290d3208048b040a98002551c394853f0a9600ec89c406b8152147c0598073040602a428f806b016601cc02e84170002220c09e926524fa11b40b88cf483cb1d342378b788153147c035805d082e02a2096c489060502ce059805d0c2a518441d884d10ba435c03581e5016638c42c98283025a001411642479b66089c224422d89921b6c6d984492a6a089e3c0819283cb01ac02e80b303ca499430a888324fa11b413941e5882e04f2059c05d016601aa0d5c05d0167435ca7e80a9a4de1a74941406b80ba49dc054806b0356017405980070e324992059c48d0fb2518441d8001111a02cc02e927d24ca087c7e3824308ea2ed467780431b5a15cc19281512b3646da0d5c1ab03c9081e2378a0c835706ac03580a900e60174000888d1106307c93e41ab80d602a4059c073040d01ae054806b00ba02cc1739264816701749374093800e1c62035c05d24ee01ac216807300ba49f493794ad09de12d437c91fb01264a02054c05d015202cc11381ab219a434c11683d9219d08b602e844b00de10b407d8f830022091c1c941ab856602cc054805d035608b41ec9260845b01bc02e8615111a22b41329264835702cc054805d24ee01bc03b805d05360d2ca30861509060fcc41d884d1022312c19288250e520bcc2a585450a420df413d817705760ecca0e81aa844f02cc05481e500de081e02e86150ca204f634b928281670a64054805d00d602cc93b40cf88520b2423d40b380ba5184059822707b2497a059c83b00de0d2c059874724fa1c847e340b38002551c067927081530174059822d040e04f4869805d24ea0174930829b015236cc23384c907e6399412184db1f8a12ac2f985fd056102a6002801526c63f1426d80a8827b04f4159c05d24b104f609e829980ba435a09ec207045a0174829946110760a641f9824308fe1f2402e9265149e0174932805d1f8e04f4264801517010a6602e927c840f08b4059820700ba49d4236842d10d2220c139c4350a7e00ec33e4207845a02cc02e925900ba081c86a8e111c2a4044618846d097212dc7328ebf0c8213942ba8c48845b079413980b300ba185434b9265045a4a0a143c615045909ce059805d03ca09cc43488ad0d2e49742bd9529117614fc01d925a84e7435c103d46108fe20ec3e49053069645242a5813c816702cc0f2c05d24ed02ce059806b040e0792113c3f324fa499412582431f8d081e02e90d700ba518441d927d24ca1c841258fc683cb02cc035805d24da494c92f805d21a2413c8a1847f08060fcc3e4883b0486312c7e1878509920c9400a800d08920a1c17740b380ba49dc02e926f00ba496402e847f0f92100c41d834b085a435c059867d20a604f66258325229254f417740b380ba10b4a04872101271dac7e3406b80ba1a6493740619076213409e405d80c21d0403080b300ba024c035816903ca4bca0b8cf6d1cc901ae037806b01f7230c26d84af096a2a52035cff301e619fc0b484d100d50356199858101a903ce03780f3095e12cc2fe841081e701bc2788229082219b205ac69723d102ce059805d00c2024c3a080b501e601bc0b883f3047e0f6497840f3a146142488040b58e821a5c37940b381e60174030806f0126081c05980b50c064f1408481030966132c87191c509b613aa05ac0b30126018402e80f3040e02d41ec8c3a816701740308a81012603cc10380b3016b02d41ec90f0816b100c41d84eb0536136c74b8eb525e102ce0308a8101260174079820700de05a405990b9016a43c2059c29b0d1e0fcc10d823f01661c448f140b58032132c75a8227016a546c33680fb0531081e03785bd02e318546129324822721a461240f380c20174049811307b2081c0798171256d03ce10d84f30d1e03ca103c11307b230ec54092f2822701bc08985bd2599044e089806f02e20dbc079417182121a5c8818c19107631a499640f3889605a40b880112a0e134472185fd01e60a62089c113274e2a048f24113840e044a110c1030829081e11e806f08de283441d8221040e0404081829b21cd081e0378a8106de4b32089c0b5022505c65408ff28227541c3018ff2816b01bc0b480110e22091c08190e7053612443f3950709a2390c14c84db01690176049806100de) (q (ReplayFast.packedGroup 6 0x141212cc4c104b102ee1ec80ba82ab520c0aa41759bd605d206fc5d101bd05c626486da821b131c08640c7818e05c20fec1fd008d07de28681f683df1534509419d83de0672095c32f025510f60458fcd09e61182208d1bd1f9a15448a7440585fa199a200c53f1a610f0e01d9280877b11941fd864d06890ece2018c1a872b1f642464393890e11921b7c2fd0c890dae8328dc51fa90d8e416828520f501c6038883c869b4c4408191e086070fa46b941f196ea07c42a592ce85b70bf420742d38d324c42164c03b2a6a0ace29f82dc847f08fc02c42998ece0d343b6427389524c0a11fc62f04ea1a3a116c2ff119d087e2bd81ff8afa47720e7c6372aa906ae34c84f6832f08dc1f9415988de000475f88830ae6363c44a413fa17643ac41a910a827b177ca8a412b85fa16e2087cc45092103b614d823f160a3a5c17a877681ab0044012800e81670a6c03e40839d06186a03fc307287501961429366808f01943a080650c0601fc03984b316424eac9e980ed01b6086c02380830d4a1a8c2c684b502061c14059806b24a2499c8d791410602146a059d14324be1a34938407f80fe019402385f700fe011c032841500ea47fa03fc0d500ca180c059807f01aa011c20b8065021e165c0359268821f019430180470a7a043c86792690536167c29b91ae821f14cc03240ed801a043a06ac1ab00fd025e32a85a480ff019404b807f0c0602ce087800d0a7a15cc264808e812f01fc023926500ca011c035853280ff019404b80ad00fd025e02380b3012e497a059c065008e02cc08492588167019430180c1008e14f4a8a8573016643348d6812b24b902ce301853d0b2a545429d82c308be148c2618954812f025c02380650c06413c868925324da0a6c4f285bf2b060014004853f0b920b4c7e19143033611fc1f987c9046e045c0a88496812f1a6403fc04724dd01ae006862901050196023806b24ed017606c84750486015ea55848c808f015c81180570c1230dc7a1813d00fe011c039806b00ca03fc02e4065831e074c02ec05d074640ea02ec6332305015e023807f00e60174035821b0166180c59093c509664f4c06d84f1012e019426d8103000e1a5c02b84bf0d5a485a04bc07f0166180c06d805d00e616f491340658d46019404b85c5083d0196373921a808f01fc0358047186e3d0c30480c7027a4b32023c07f00e6017403580b30c061c1459093c509664f4c06d80070016040c6a684f1008e482404b81ce808f482c26d84b5199e38dc7d9920f0d2e485402b804701aa1254444823700ca20041b540b380ba01ac917407f80fe1d04035805d00fe02a6811922e80ff01ac03f80b3186e3d0c3048075027a03b405490f1080209cc1d190b8815301ac03f80b30c1230dc7a1813d0152132483640a980d601fc05980a901db182461b8f43027a05c426492b2816701ac02e807f016604fc8638603053603b469b90430a7a14ec20a84c90ae611542e480051436255405c84db0bf610142b340ad899202b2047c84f12a901fe035808f00fe3d0c3048c37027a440c61b8f430c1204f4054908280ff10b47a1860900ea05c461b813d096a01fa09ec1070741023e02e806b011e04f409f8159218214ca0acc0ed1a6e14ca09fd04701da4312047d0c70152412a03fc43d20c615bc14292cf22be07c418387c680ef08344aa858f0b32079a035c07f204601ac8ff807f07b201ac03f813f011e4874037807701f60d2c053865e811f01ac90e807f027e03cc035808f244d04fe035921d00d601fc11690c7069601bc10d8001183203ec61295471076312c7dd8711027e54e491b413f8d2e23d203fc07f032e056409f8f430c1230dc26d8c610afa13341de91b6832f056403f813f186e13bc937415982b2080c09f415980fe04fc61b860902e23d0c92c84db00d601d486b829b016e14dc0db818f069639da09fc07f00d647fa03fc13f040601fc09f851f012601ac825807f027e01ac142821f0cb104fe03f813f02b230dc26d86091e86065c14c80ff03fd0a6626d8073031e074c0ffcc610afa4762063c105018d065e0ac813f1e8612d461b84db0c1201fc039834b031e074c79a8c610a9615f489440c78c1230dc03983c3072a031c4fc415980fe04fc61b84ef25d204fc7a184b500fe30dc277953f1e6904fe03f806b027e48740398159032d06ce9e78c24832f18546128621226905660398615104a1ca42bd854b0d2e44ea09fc07f00d644dc03992272a16487203fc1591e8613240ac8f43096a30dc26d8075027e01fc0cb81b3202a38dc80d41b398c215f42b9840310760a6c05b8c4b0d1e3a5c0db832520de3ddc81e834b296d065e0008c610af61a5c0ff907482b301ac825813f82b230dc09f807f09b6100c63088310af602a469a910b01521a5c8884159827e01ac05490c6827f05647a184c9027d05c603a8609186e041414c413f82b201fc61b84db00ea18241428c610afa04fc0b890b3238a0d2c0cb413f850a30dc26d80750c1203fc09f81b2853304fc0b8415980d6431c076c403109a20ec142874905360fcc625827b0472138c076815884e703fc48a40a9850a100c14d883b109a089413d82db09cd01fe03f80a9040713247a140a980d608b203fc21b00fe02a410184f304e614dc85a42738a324762101c2031e8612d403a80a900fe) (ReplayFast.packedGroup 6 0x8be265822f276d117e039822903ce12ba22dc4751d7d11562468ebf26ea1b0221ec53f1aad106e8c8803b2329104630382e088030a1468243fd850a10721f3c3c90da90cbe1978dc087ab0bf430643d380d24b3206fc38501bd09fe142827e877b0bfc27141838c56158c0c183bc80f312dc03c43a98b0639cc2dc40df88764ef420c921f0b75030649082e0812f0a6c793407d818200ea034c09702061674034802b00fa13bca56846501be14e203ec0970b3a01a401584ef01b601f4a56439b860223fa1b0d2ff19de3f9a1aac28506a3100c41888fa85cb24fc23f42b78d964c1a12dcf1b08f506be19783471222129a0a3c385070646a2096cb270f020a6204bc35b012d043e1c1923e81830ff41a240ad84b64faa04bc069005601cc27780db095e17e45b4851709c2162c2328489097501a604b80ad00d2043c084835b218e48fc90e86cb0d424814a698060812f1a7403481af021e042404b8169025a167401786990182051c1d583610bde1252096c12d015a050e0b09112825b02b434e86a102c24d0c20891f4815b1d54034c069015a040c34e86a10b3a517488890df21d61aa488940ad815a01a41ad90c6815b02b403490ea815b01a435090df0a2242ea034c0ad00d101f623285f9025901a634e807d0d420adc03482e5028648440a19205247a0e6c91f42e586b6469c8d4919d0736466a0a1c605018101f634e86a100fa4a2c14d83e700fa01a496f407d80fa1674034816906421a8404582b70a3e112c1c1835125520a6c77b8cc5064a050c1ea8ccd0c861624424893d05720b921a8d4fd02c24aaa03ec0690d420adc1a891bb23a20a6ca77807c86a347cca7e91c0856f1a741ad82b7247a01a435082b725ba4aa41aa9342856f01a4350835b056e484428c86a7240d0ade3508403107605ec634928a8553009400987be84df154c1da40698c06030434e806904de003425884b3096a117c29a853f04033cd48ec40698402180c350835b04de003425884b3096a136c22f85350a7e3cd427980692441080630180c10d421c241a8835b07a60804137800d096212cc25a845f28ee14d2137c60328ba0adc22f84aa8403022c2798709256e0aa490e41e9868a517209ec0131599025e0568096821f07ec22a86cd0b7d03b61c286cb07c5025e04b90d702c2025c1379112812f025c08480ed021e04f43029515250504f6076813d03d2106c8ff410f83d204f40768097035e043c8db8143064a10f20f4c0ed027a011c94241afa88655fc5268605018207a209ec0ed0d424932076c699012e04f410081af081a042414d86cb01da01f434e9238835f04f40d743938d3a4aa2100c26f04020ea499c4201827a1a84137869d255d04f604b810904021b2c06782010d96025c1c9840104021b2c04b826f0d420e4c22d810908f64fe490291c1008a00bc09e828528ea416a100c0970402181475c80750b7e162c3fc420184de1a841c9845b2672131c13780970212080407694ef212600bc09e9474898f1a8413792aa88b751bc208c10f25551036302807513c910063028eb92b0612d4200439384de0b0e0b0930684df025c084841513e651740fe86a10c060014004853f0ae6162c2ca859d0b36117c22d82c312aa148c25a851704de3cd4208413d800e00141c94097827a103404b443d8d96183a206c007000a105416bc16125bd04f604b8007000a04f416b840d21750b5e04b869d027a001c002841522220cbc16b9112881b0d6c1c9c393090104f604b869d000e001409e8415081a0d6c240843d07260e6c8f943938bf217bc0038003072510f69a194fd247d103604b80050006001c09e86a106b612048e085ef0bf20e4e2ce80d12b561384206801d09d20e4a09ec519027a06be34e86a1255104f63538097000e001420a86a12555025e28f80970d4204f4875925925be4a2c0d78bed239a00bc3df921108370a6c1f3c6cb00f906beab3840310760ccc9d4813f8d324b4a09ec6a1012e04f486b9285249a1a741cd9282827b1a8404b813d020606bc86f90a70d3204fa0d7c103020e0f9c15c9155035e48121f3d2ab07ce47d209ec13d21be444c34e86a9222104f620d82b902790d561c38514827b04f490286050f7e545401792a90d4e470209ec387027a4704017947520b61b2c142835505fa455209ec5c10a8604f4954441ba556106c91f87bf005e14648fa441b8d3a53f49a143e789224d2460682918d324ce2144c2e1271210ea135c83718cd03de19780f6835f0bf41c3864482f70e0c2e041618d96016204bc51f0e82011c301869901821a840b0800d020e12cca0293c50d3a25c4276809708360f9c29a8ad50a7e21bc14881af0baa0a240bd8e5f206e46ac8cd8d19238505ee1358905123201b4391863102f6066c3bc41618d42180c0608699008e27cca2e84152a2a14fc2c585950532002429184e9095612d4289851704de09ac0b08f35087913061c480b285530aa40dc8bdc80fb0e2403e4495ab5615c20e5c1cb092a146a25fc0cd1b32125617a8b0e84fb09f45af83f2878b0ce419f817504ce0f1451c449385fe00d20f5c85d109a0e1413f82e1050607aa1b0c10906c1121e2ac85a28173156405c411f89f2047a202c2d90809006600c84d883e310b40f840958cee0252117c019045d1186264956e834313240d042c7858e))))) (q (q (q (ReplayFast.packedGroup 6 0x1447f9412b82e224cc9d940bb836623ea04ec09d0d3e1a6c05d92c302564ada02dd2d325ba419c7eb857b050a016a095d16325a613a496e40f78a7e00ec0f840bb8d3e07fc04e804b02564ba403980bb045245e205dc07301ee2dec6ce80bb1a6104ae34d869f03fe0274025812b00e61d240be833704530bf42a582290e5209dc7b14337a312464c236881b066e0c6629f841a84530bf42a5878d041105f6039842b087603dc9ba93bd0b8212d49d585df27a238ec295857b232d04ae04e869f00e604a498240f7807614fc43785691b3a19dc2ef944a817712d42ef93aa813b02ec04e804b0d3603dc039942d09921e5c2ef92db03de458a07bc073107a1e5c07b8383262e3fb423e931a81ef4d8c26d942d0bbe13241c180f7200207bc7d040f78b22014499a40bb8176086c38682870e1502ee03985970095027605d926e812714fc44a404b80e21a84025809d0696024c974810106961a7c061c21f0c31028e1a59306813b03dc0ff804b0256024c04e95071c861344278860b099e189c14686d50d364eb204ec34b02d20274958950f182902761c286cb000e003401495071c8613440be80a3013a0a0c061822881ef03dc0ff804b0256024c1a5877320e20d2c97486cb04fe306442641a3870a1b2c0c7412b80960d2c049930681ef1a7c025812b03fe0d2c04990710d960d2c07b92bb22e60e140d140f781fe0d2c95b80f723b1024e049804a8257012c07f81ff0696001c38c92bd22ea4c3409591de85cb0e1413f42938d961262140c06b24d5095636591d0845310aca4e841883ff01ac93741a385fa10020cac4d70881012e350804a80ab16046558c4d05c9012e34f804b0d36065498893b9263e45e491385e700aa36742a592e8832b01c434d804b032a068c0b09342834715ec0d182b702de205ca6f41dfa0ea4c3414280448347068c376854b260e19c490e41a3a32a19c489b41958d36012c02ac07300a9063e142825a81971b2c96f404b809602469dc80588097012c038d4eb00b1012e048804b0d3601c434f80730196125415b816f16ba537a0b7c6cb2671032ea7780ca80e300a4039869500e213249b1851502de136c20f8467031e53ac1f5418f8ace53bc02c404b8d3e01cc781834303a6012c1c540e7810a47da065d1f323b2077c894409180521a6c048926f262e4b0c98f9179070a0bf417088552722082482082851fda18ec83d40918d3e01ac34d8073032a039c06580910bbe063c8c194eb265a18fc8f24091aa0e02420c7c1ff056e53bc5f3941b08da136c2f640e7a59a4b7c8b192b725a6152c3658b0c8197074c34d80730052032c6e28e4309a20a0427882290a4a05741a482928197074c0ca869b00e63c0c014801d031e15441a482330346039c06584a303160f9c12a41958d3601cc014869500e2171c26493630a2a05bc598841f0bae0652149c29304ab00a411986d90316032a0ebc181052a095403341958e062d0418c840906d20dc40d180c915450246039818f0962075c1e3819507320efc1dd809083ff109c9e081fe883f158c220416f80e605bc2788229083e53920b7c07302de107c25741ff9ce214ac2de81fe868f0d1c20c8385080917066d18c13086d0f1ea498929078d16f621393c11b3a152c295857d225916ee1e886d8831f063c25841a38732068a2d2ca170865057619e815d2b190a0633a867f0b4e02aa138c37104e20a0419182d517a9168e1998dc08b3b01cca85459b804618ea082c1050f7d141608185048b3313240e345978c1250b21e3c413078e4fba0fcc48518fa07ec0fc45958206145a2c9c2310a2109a60818561167255a408682590bf2163c134458d8cee195432e80aa8acf50b441493628a234d8c2e381a1055a13d21e1c53f099232fa035c5110a6a0f0c03580bb24c9144605d83c30a22499402389f328ba493429f85730fea159a228c46f0657108c9ac832b08a1162e07e855b02b6163c39e85dc825b14f429d834502590cae2b9832b0a711626ac194870b7d15c623784548adf12d426d84ac8a33181429d853d0b9216bc32a852e8a2f01cc9b74167805a0d0c1ad944300a64a540a2858f02cd0f0e28b92770176499402c84a70786146440d85678d3649f21e1c53f0a920f0a2acc2972a9515460e9804b8042565ca5b815b00961b8c2d3453780ea3d0c304818e8a6b129c02c4533986e3d0c26d84b5199d149601381d31a721e2a282c59f0a790e2e1a181d30f164a54adc431f864a0e2a0c4c0d91df6124205dc505099214942438eb9250a0c848fc84c7090e08c492c8fc7013601cc03790d70176414c06c9149063e062451e45258a2e49dc14385198d3e4a0a243c4c9278a355c05c80050cf2121a04dc23109924d8ca1681a101360ab427088270882123c42985388a2f493402385108a2b01d4a1681a10bea0ab40aa8933082610840b84513820e181459c450589761a7c25d869b0a0a49f493b9283099215ec22d8fc7002a1bc42224511894e3b12284c6ab008914167628757094d08c626485c3021a08c225dc4bb00b113de2a58a0489d7185444141bb915a06ea274c46d0a960cd226cc8692a8d131e26480150f5602e422444bba49a011c2534055899250b42e3860b0cfe1a044378054894f1b2c9424495884e4f042be881d1679119623a824313ee231a118c23126c5) (q (ReplayFast.packedGroup 6 0x32606482ff0c1a138c83c40dd8952032698c8fef06aa41f2061d31b244e332c83d40a98186408c054922681874c6c1de907a815312a498d40a1801a3ad42658a3f096102762bf8328806b1a7c01a409b8df6231a026c5df109500d60258073009a00d43018a0f278a1a6ca8384b3096a136c03d808d00d24b0c09b92b6811b180c25984db278a12d4330821b011a0bfc034809b22f241ec386809d25d1026e09b809a813b154c6f3409b89c641c2046c06926064c6c3149334806b012c04d80a9009a01cc025806901420d6c06e92dd006a1a6c24080c3013a177c23d842701924fe44458771011a03cc022408d811a4822079c283050a52bc8334035814201cc34d84810bde17e422f858f0a7214fc96f80690d9618749c880f3041200d41429161256a0dac1a992c081e70c1c8b140dd809602a402680f306b6028403980690d36051c06e86cb0d860f8a0a3c0c308f620dc64a814707c503ce02680a900960d6c07982ff014201cc014821b090217bc2fc845f2b56163c0a58539064a14fc3858c3d11aa215442c82830f424d5437a8771295e544c0ef40f3809a02a4025835b00960284039806900521a6c24085ef0bf2117cad5858f029614e4192853f01e61b2c375834681e7059407993b882cb13fc249918e81e70adc91f8383045a03ec14290050c76424a054c04b0152026e04d807301e301a434d80c300b10376986933d02264c8a04dc00700e6026c264819f0892157406e40a9809a01cc0258069005202841ad80a901e24ae490980e725c24b142148427040e0e249aa8fd904fe18ec83440f180d20d6c05080730d3612042ef85ef0bf2117c2ad853928061dc406180c9813a10a46ca875f0712484204ec09d257902a6026804b014201cc034802906b602a406493092642039c21386c3040e10a480393550c7609fc84a40c986b6028403980690d3612042ef85ef0bf2117c2ad85390ae6500c3b880c30d8603243af816508750326986933d110e4c8a054c35b01520324073c6cb2681032623d883708524d54050806900524c0c064838504fe4c6c8478451036503269208383080a0b82054c35b014201cc034869b090217bc2fc845f0d0e156c29c857303a2163c38182f50152030e9dc86cb056e044c99c40a988f606bc41b814705c10286039883d0135027696c811325910236348920e809b012c03481fe80971a84050931101420274025869b0502092403980c700520134080869f0152030c04692f301e201cc1148113230248b499387452101030e34f82d90d36032407380c301e3044c99440c38b02044c06140e79e124bc497a87dd1fc1032634f869b00761df4a96886f0ad20ba41868677273a1da415f868910ce561a054c2d900e6365c0898c3a811b001c039803b2a5a21bc2b482af05d20c442ab818127390136025809d00521a7c073811d0b5a3c0c0548deb04921a6c03980c7014215b402682a1046605d4179878f06460dcc1ba808d0c7647f415293ef0ec612cc26d80c900da32ac918918703364212046c49b003a1774079404d9e0637ac34d8073018e00a469f818b009a0074268808d0db101360638deb00e600a469f8f03009a03c2073c0a123ca012c04e8deb01421a6c140824900e6233447380e7071a07741c5424980961a6c0398a4f0f2e1324a16873302561e0c3b182f305e20ce419142298b02213c34240c395263fc2050c0a10186001c38c81ef86964ba2061c09d014207fc02580a90d361a7c06191e1263a4c5c98d879b22f1030e039869b0d3e37ac46688e701ce0e3417a882b105e4f3c0ee87b30fae4c7498b931b1fda1cc4aa38aff048a1acc1e192e88143028404e869f02020d2c52780c281e300a434f8deb2afa34fc07883c483bb0d0c014869f0cde095c133823506e64a540a581dd017e1e1a073c07311ce0bd446686ef04120a8443a8283252a4fbc06487630965028604e80a103fd02a634d869f1bd60edc01d877d08262d243808a390cde09c418440a180521a7c025869b00e602840f79337267e02a48f980e70afa1c6c98240a98d3e239c17a80a9260a152407d846d20061a2c31d8285212102a6a1684c90152464a0f7c0730251039e0398567285a132407380a9225106ce31d90008153177c0f740a180e6031c014869f076e00ec3be879710de15a4a968b430baa28e40a582c70611027605092cd0142027414093110d3e001c0d980a90e324cac8e492f28153001c0258719001a1a6c05482288367012c34d8007001a1c643be81b304520a0ca5740a1814202741a58a4f256d05f601d877d04920fea050c09d0696028452792e88143012c34f81ff06960034527930501424c0c0be8c95106e19420bec34b23b245c407f94d9243a09ac45640a18d3e0d2c52793050af6001c006869b00764beca9691710a7e21bc17a95290ad2239436288a30ba217548ec8fe527224a1c3d2409d813a4b3404e9311013a0a040be80a083c70824142908107ee3dd2050c029009601cc34d83370c76408c72184d103c60e2c1b88283295e1b641e5818b01410e2e41892f3040e3fca1b8c2050eb6082219bc04b00e61a6c34f822984520a14841422983664c948c182fd041220c468892f314c24caa0d9c03b2a5a21bc2b482f50cee0824a25882f0c124e248e582e082fb0274039883d00e64d8c26d869b264a) (ReplayFast.packedGroup 6 0x4cda04dc05b06b6026a04ec46f0a5e3ae426d84b517e5026e049805b0072026c0a6821b02b243d404e80ed2211027604e80ed1f25056687b910500ea21a43a98728829b3d0c25a8075029a0bfc0ac84d9152a3e220acc4e3204640520a6cf43096a3e3c54a90f6813700e462e809a813b11bc17f8aa70c9215245a7837729660914441887f0aea20dc3eb938d06ba30f204dc09b0072024c0008c19111a220c42e809d029a22540ac9331070a0b840d48b6082b30ebc2a59548829b306442e9009070a104204ec1612615026e01c8c5d00b63d0c25a809300ea00e4811800101360ff454a907281373fd4328869f200d024e01c805b00ea112c101851080b7016c01c809d012608c47eb809b024f30640658b3681371854446869b08961bec04d8ebf09b615cc106405b8072024c04e805b1fae1854446869f01e34adc96683af25b9016e30a88ad111a0164365869f00b64b4497181ed04c9016e34f869b07b6016c966409d812600e404e8fd70c2a03c434d888d0896390c26d809a81e3306441880f109ce081434d875a81e30a14833409d8126027434d80f106a24b4a078c28507b2419a04ec09d050a0f647b940e18c6a3b82061d2d7010a4b2a060c4750185027630384e681270274863809d0072053404980e1085a00e406080f102c23e4a070c0c10462058487d40c18c061a6c07080c10c0600044418127152a060444a41279efa541c3198f6e818343cc84f83d51f0d024e0a6809d0072024c000847f0806049c44688ad0f9e4e2406081692211030634f80c1075e06bc88c40c186962c0c0608f92824f11fc241840327124d540ac910921e20f64093901882b30e0c17082fd02b206bc87d4159850e1a7c85540938d360564000888d1106024c7c48f8b15c61a7c7c84159a1ea1a7c88182872221053604e8039029a05dc254800108063e3c4418a95112a12d429f8d5702b105de1c18591090643dc9aa83d9090e407c0939116829b053425480011f1e220c3a9889482b306bc88b414d895243dc88282870d3e4452049c0930075030601680c0813b00e404e814d02b2112c000888302ee061ca37923e830f1a6c50b85a5086a060625a843c82ef12349c8817702c208c491141778c061a6c070921b226241047da4159829a05620b4c6cb166d056691d82ff0b22139c13b8058829b027401c8001110606040a688950a7e2a5425a8d57085a03c60ac800d01e1053660c814d035e08c498386030d3e01ec1a2820c829b0e0c2548273033e121c073818e813b02749178039030e02747dd8001111a086c90e83af0e15049e36582e4813b061c01c814d013a3fcc0b492f2813b00b460c885d09520e0c17082fd024e02740b4c00901f502768ec809d0d3e2f12093cc1910ba0b8417e82f7024e1cdc7ca4127824e3ea20a6c03909221ebc60c885d0002220c446818702d205dc254838325e611bc44a8a95174e3afc30b84df09ba16d452b82fd0aaa22bc45a87db102612f406c81a3007e17a42a1814c82ef11fc3e78c1910ba0004441888d09520e0c21382e10d960bec17e80f303660734237889501f62e9c75f85410a8a148403784df09ba1c9c0bb41cd8d3e07340e8c57b260907364568527104a14fc037803b20ed06ce98180fb00de40ca0d7c6cb084d05a601c8c1910ba061c1c1842705c21b2c17a82fd01e605a47b88fa700de54b20c3c1870012000c14e416990ba05a20cfc3d9211d061e01c819f030e06bc17e9136835f183434d9234814302843324187983221740c3838305c20bf48c14187983221741c182e105fa03cc1ec82870d3e40d2093c47f100206e40e68baf0afa17840c38126833f3eec0c0cc1910ba30ac7d041698c0e295a0a3d2f90d3e194498640dd9ffe11bc980403980721a840ff40398d42037401c80df82c24b2206ec0dd01be00e4350814722fe134472195071d72177c2fc93b909fa13d4287842928fe1b520a3c0dd01be00e435082fd09a23ae49dc84fd0511037e06e86a100720f640a3917f2a0e1a7c8bb85df22fa1b2c06f414785fa541c2ef864b262a08ac97740dd80721a8406e81a320f5037683f863322fd0326a8b87fd236503061c385e729a2030417140c3848a015a060c31f02f100e63508039258502a62a483b4811b1a040c940398d4249bc05486a1011a00e41ed81ef018500e604680a90d3e002c00686a100724c44301807b0965023605486a1011a1a7c05080c101871d0498840c186964bac97680c10d364b9a060c2ff06961cc428e91d301fe45ac90b854d07060302046c0a90d42030c34d869f01920034046931081930d2c975906b25da0bfc142867b041e474c1c185068187293c054c6a124de1a8405480c30d3e4c4430181e8818702a435080c9004618ec98886610185032634d80c91502282c7f4860d261d032606e80c91fd219847db40a98d4202a40a380230c7600e6350869b02d21a7c01d877d00720bd40c0837d273a4efc3b483c104d9060601d853f1cb2177c03d8c37244d05a60b483830d3e00ec3be853f00720bd472c85df2aae0c0c9df40398e02118c2e9868306f208d4204803882cb1eac3be812a80af036402b4147828e1a6c7f6800111064c5c97480990579051e34d83db026f41ec1428fed080620c447d931681531a8405440f3850a20c4426885d292209ec17182370ab1))) (q (ReplayFast.packedGroup 6 0x2e403e801900d604244598113014222cc0848069216e42f41498451201e166c7bf4113821243ec85a829302ce1c4480a40a1868631ac3c7941102b1014e035807d017200640848089288642ec1a188e700a64a54050878f0a5a00ec191408980fa050c05c807d023a0064035810900d2180ca2e95af095615cc34d84b521fa43d4044910a817300640358757017101f60358019081a1a7c03e40a1826e014a03ec01900d601f40898109014205dc016834311ce31ac3c782f5073a0f94327958682ef0424a7791f50172476422882931f5e166c81f40a1821201a430189f328ba1d5c14c853f0b92061c2d787d1096a080203ec69f023a044c00c806b021201a403e8519021202842b985810b7e51742ef923d26860e242a140a182ee02840b2c6bd247d02860848503064a22dc635878f05ea0df41ce861b0a860f9411b85df2b0e0024240407d803201ac2068113003201ac084807d0ae61604a2e80b9260901f6a21807d014202e490e40a181720adc9838389031e0284838407d823a0424034860313e62a04a2e8757053256bc255869b00fa1b4c37b9305243a4bec838930303721cc41428bda817301a4118859309920014224956f055a02e209bd583030e0a62089c01900d60604089835b00d24ee40848165005a0d0c0b3871118d61e3c1be839d07ca561c11b8362822704dc0358069022504de0c08137003201ac384811d00d2067c30280752b0656bc15984ac833f4c7c913850907120a147478542830304dc00c806b03021a7c216810900d2180c4f9945d053247840c3c62d11ce1bf459341818d3e05de084811d00d2180c4f9945d0b1214fc16e87d082cb01a48f04137803201ac09b840d00d2489c0348403109a05941428045263d059603492e9045e41ea09bc0690eae4ba2089c69f263902864278e4280d70284035801902ca04dc8f288e70d360bd4992811309c601bc8414165814201ac09b81650d3e4cb20b2c5811d7e11b434d9324826f02843509310814301ac05081370d3e30640b281af26850596000888d02c22b8c34d933881431a7c09b806b003205941a58deb0002306441880a123e6233447386ef05ea0aac16582c509c61b7484840a1915a1d242bd82c1117602820b2c57d000222344568db91a121a6c0f09334826f1a7c09b86a1012104de0358019026e0d2c6f586a123c20d0c46688e70f1e1a6c1be82f5262e18347f6871104ae41ecabc8285052e176a09bc1370d424c7209bc001115a1d243638da9014314fc2a5841a80d70284979869f00d5021e239869311a501ae05082c3014245c400c80c700d602840e8848d18c222a43f084db0bbe04dc90e84ab20e2066c25a8086826f390ca8384db0bbe4f7c98240a180d604dc050869b002a006409584c9149e0f646d9844908ce18b4158816521060a4c9974165899217f46d784aa814301ac09b80710d361a7c527812b014247940b285812659059675f8ff308ea4c920acc6630ddd051e365923e826f01ac071c49126b211fc9de84c904ca001422281470891028600c834307b213246f588cd05de02843b19579095604bc76086d8814300b40508019099216c415693f1095e12ac0718961000a4d340e4805280d71a84048869b00d5048e350931680d704dc0358122826f048c35083d9026d04ae9d982ad025501ae12580ba8073220c4468912803300e400c806a828f119c0a340c18d9645a2049c161257900660608093003200e40ac80cb1ea1056634d80f38c3e4b4a060c01901824ada049c0190072030495b869f012611b475f92cd0af64b7200cc0f302ca00e400c8c19006606040bb815883030004441846d184a3afc0b4c435001a3642079c039003205940198001030203cc03a8c25230605a48c440f39832008c8c1913706960e0c2cd80f3206106060008181110611b4612843500de152c3199082830330640bbc83118660bf427382bb08fe1f246e9885d04360b8416f869b074e0d641e78f4905d505a6328954c82cb00e4060801922e20bf422584e7050618cc838806f1c86541c26a94a482b31a6c8c4409b8002026a0a6c04525bd051e29f80f180023994456829e818300e42258019002a1a6c06080c38f56121c1188db317ca132409595a70c5a1084230841302a9030601c80190d36112c060807101771eac05d40c1800222b43d5869b002a112c6d98be50992119c15a95a6817700546d98be5099204ac0b282272b4d016e03a829c8033016c1ad8018810b1b2c95e4019810a006402d8fd700724adc237869f017612d4219887b26b203c205dc075089612bc25885ff09ea143c36c82830176024e34d92d2810b024c02d85130d3e00e402d8019010a112c03a84c90b8e4d8c26d84f5055a1b64141869b146a030a042c0751fa602147ed409b911a06ea00cc09b0032016c03d91130d960e1423d88370352429a00cc01906b6016a00cc0390136016c00c80c1000201ec03a847b01db1b2c97c80fb1ff101ee3048c370d3e01ea060c0c1000201d434f865108f61b2c0a380fb2015030660c885d000222b43be803b0a7e4f0c2ef93bf2aae0df417082f50e02174c03a886f0941006601c809b0182006499783d90346420a00ccc1910621a6c00c918305fa078a060c001115a030434f80590d960a1c9a140c180761a7c34d853f003254a484890030182) (q (ReplayFast.packedGroup 6 0x2ae009836700a7014434b934280a31b2c0c0402ba9d63b149884003800600ac7eb40418b32018a015c02b0006014c02084871fc90106015800300a63f941018fbb0706191417a80412b12065c7c6404180361c62015c00300a63f9420190050d9607aa001c003005601040e28403107604fa020c041000700ac001805300a21a740e2801b080602d441d885d02fa12fc99f919318ce48f2028c21b00a213cc201883b044a0cb40cf405180d213bc03982c30d3a559425980010806177c456885d00a24f0c65e84172609014697a916d0f864bda015c0030056014400d848700c71c6405540518082000c015805300a2018c243801b015713245f284490ad602bc340934d2a41018e02980030056014400d8a0f0e3101460318403107612343ec8001111a0144981816b060245ac84f8465039e45bc34b917280a3198403a8c3700a2136c055902b01ee427a055c3010c8a0df405592f280c745c40319303060205ae32283832439018e039860900a20c0428d864506fa05fc8ec4051986e136c33092eb25ea0004028865100c502ae18084910fce12343fb85870a9a177c5ec811b033206440db90f5053605ac1f9402b80a600ac0558093021e032c0c1c27d21d5043e03981b2815700ac029801b012500ae015800301361b2c07394df03660c0403a810f0c89026e00d8403039609f40f58d15013500ae02982c28007014c00180ab00564adc201883b05ce04fe34c90eb0e424b4a015c0030156014c09f869d003600ec34c81c709a650640c1802f005602d209fc13f06ce067e34e9304827f01a434e8005027d02ae029800301560b5a0bec02f01af03fc3df40ab8586006c03484c91b66293c5f2871908b207ec0ec81f519da0fec089869d0956194c05580b58396068a04dd1f52226223c91f40439d8a4ac2001c003008602d4961803b0a7e1e4400d8001115a4b3404d93c30bbe555c96e86970f2a071c26983fa816b000c0658ec52585010e001804180a64ada001c053016a000c02080430efa04aa021c01b0d2e0d9c84840418036086c0008367115a01043518791007614fc0e384d307f605f43ca837d2aae177c30093c3230616cc91740418f22006c01d853f0d2e0984245932d07f605f49e1837d0bbe1914aab82f50f3210fa001d071007614fc00088ad035e000c1d183670082010c97992e925f64f0c028819f0bbe136c03984b2808707748ec4041880620ec24687d925fe47741b092ed0486014422d84751e761c84192804109b615cc021829701ae43e2001c03b000a000c003841510de54b45a182f528a616e4322851b064a0df41c1814b1a9618248cf41dd8b3e14146c485df014b45c497480a5243906be0d7836709f506be00280070d2e105409fd52d035e4c1206bc0d702a204fa0d9c4c906d902d602980b500b20adc00d8231099236cc5f28449093e159433c850d178104fe2d4959a816b014c05a83a300b20adc13494ee816b014c0b08059080620ec42e80b527721a5c98680e3266503b600280070829014e0768fd701da014c7f6869d1f4204fc2ce9003039e3e3209fc0691fe504e6301850481db014c07692c300d2458c966889f027d03b6076869d0272100c02c883b10ba02d48c9889f0d324cda09cc0690806016441d885d016a4cb2076c0ed00a604e4ab08169263a1a5c3bd41698806217441d8417039e03346cc939705ea08dc1be821323c2489c87e828f299904e621683a323c20d34988945d0c06167c09640ed80a603b207bc29b031103b6048806900ba0164a75889f01bb1a640b7405da9be0162029c05d01ba014c7eb86610c060e8c7dd84171f5e141480140dd80ba3b14060c6cb20090176029846f0c2a3afc07d888302d1014e029805d1fe502d6196939704f2089202ec0531f4213dc23584691ef2152c30a840308fe1d94456872910ba1f2425c94a90a4e01d47eb85730af23eeca99838303364e7c171811705f20c940a88157087204e46da879c80a7030406e9183210611bc2488615118603ec75f86cf2692220c00284f9097210d42a780f70c82100c42e83a31a76161445e88091046139402e83a91b4a014c05a40dd818211bc27b87490c2a220c77083190869030606080dd0d7a4b4206ec0c1085a3b1436583a31ff211bc07681b300e64422060c0dd1d8a1b2c06040dd83ba3b1436591950d9610b427b846d08de03747de84170d2e402a0eec0751d8a07742a586150e510746000888308de230c2b78430818303040e88fdc83bb1b2c07d8fa683a311bc27b41cd8f924e7a0e4c069263d06ee1d191e483670a6c60c82b91d7e20ec84391eb00a608920c0c47f09060e1446440bd8302034c32b8e43017a0ffa0d7c2f5019906a601087be8347100c41d91f32aaa42ea0cfd0f500ba41c20c7c4eb198d061e1e882148303390c1ff94a72a0d05de17a8eb282cf0f4439c41598256520c209842082ab400420e908e818701a406141498d7200620a1c04b249500d601a8018826f01a4664404b80960062089c5d103ed02e641d8cf281431b845304089803212ea03ec0470a6901ae0ec84610d32055409584132ad5014e2b98325091a1f64241940d01b2014c2268041007e08740a881490161014e192848d0fb203640c485d9043a06dcaa0803c802b01a400a80c280331a840ff869f003201ac20680530112) (ReplayFast.packedGroup 6 0xeb202ec05d021e01c40b0806b01ea001416184d9268103d60b080710072043c035856d0436028ca5d808b0586152c80290932226227c06c829b267228dcad980f4821f01c40b0810f024e46648ba8fa722fe152423794df160d049e08781610002220c08dd005263e4c1c5e59340822b0004456931f260e4d0468491f4821f058403880e3263d03de98192e90cd64c1206bd0711ef241ec5d8903e819f09f485340b3888a064c22440af804a004c0fd848503f231f438a83650baa565407c4071807201c204bc075003613242458719089202bc3a79520811b006c6d984c917ca127c04684488123124412d9349050653dca6d408f8616522a030c49108064d2442682ed044500e62068039090e00e400d81090a622b3400d84611b66069435b9482808b073423f4039812204f4009810900d200e40478e0b218601840848069008a48aa047c091027a0424034808f00720592022c6cb019d00e6048813d00d200e498d8069012204f40848045011f1c14030c60313e6562c50c8a4710b65482022c091007201a40098109008a45fc3658e0b09824282022c0910072011406b806900260424093907f0d960e2470580b3202d011606b8069027a0424835916b008a043c977404580261b2c1c48e0b016643ba01cc091008a00e4030813d2321018606b813d0212000423f888d0f92423c07b857308a6136c301895510b6562a01cc13d00260424030803923321b2c70584c1215100e608480d7027a023c0098001080600e442681152676025c705910c822b3acc13186bf05ea046a047d09700021b2c1c4803904b62f5c8454061a6161b2c20180611c1643da022c091011e0112087c10900d211fc3e480f70e0a27cc5938a19148e1682056c26707a202b2047c13d011d0116048801301ae042408a8045021e049c09b86cb231e382c01c90ad27e64fe414d8e31189608dc19293eb0e2e0bca09bc1090656033c2368e0b2149049e23f87c923660bd4166410f800200e40b0908c808b035c75982630d7e0bd41418161008a043c8ca40458506100c426804521250456048811502c245d208ac0d7022a004c08480011c1611ec36590fb07e60b3411b82f527d6046e141810e822b058483b410f833611fc06f84830f92119c3db84430229037e23f8ebf0f9215cc07b409181be024403492268123024406f921d02123eec237810f0ae624344429375086a14fc4f9410f8212517206fc09100d2037c087917908fe1f2408480d700d241ec98d80f71a460c4ca588d070f7a555a087c09101be046c034917901ae11fc3e4806920f6043c8d9411b80d24ba206fc09101be049c2b8811b2001049e06f80912606046e0768acc821f0bd407682cc81bf037c04840f783360eac2df853f0bbe046c1f085b281bf1bac047c1090c065174ac5857310b6023a048c0f701be01a404882b71d89037e02c84550d9611bc80240d780d202f2055c2630d45029601580a501be3b1436580e325a10296001802b014a00ac09340a580264ac496492bf06961b2c13e8e0b21c9026e35f86d30eda13143b34053856e0d2ca75404d8042035a015c0030056092c001802b009a121c028c1b101750136026802b00060144365809b0d9600ac0018013021e014c05580c3014902ae05588b2814b038c919409b802648ac05581b101861c6487f4051813600aa026c02b00ea06ca015c00300561a740288013074602948389171243a4c141c180ab19f243d442e804d01b50296009817d23b10146001802b00a21a740128013026e01a434c87bf1c160e8c05280ab2206429c888910b0a9633e41e6885d221e1fec3be803b29f20bd49cf901c815701e41f940a582fe073c91e4051800600ac0128013026e1efc7058321002604dc10d808b00d20e8c02886cb29d6537c45994ef212648fc2a5819b053602541c18cc30eb22d12028c27d0a160584865402b8006004c015805120e245c41d1847f23b24e2401080d7243a02941d98c670bbe0bd4981821929164efcaab83e907a1014601580510272014c10d83a32062422481f846d09ee02ac841413980a200ac001821b0746014c09f86a30c3e04e48f6413f89061edc30a888300261d240b483830c8a0bd410b8219046e0a0c1f9945502d60d2c705813f019a442a0b5d32523063ce46188477181e047c1d241698c2a220c00983a302d205ac0c0846d031e10d427b8318830347b40d4923482ff382c85d81a9218d05ae00981bb035248ba0b4c34b2745033623684f680a711fc9c480030026100c41d8d3b1d660bd417083830006004c1d186972aa647cc0d4923c80a341ec015821b0746014402991e1015704e43514079846e0e0c6a0864480a7147c1d18697069a180c096405180a20e8c23f8001277a220c98b917926223c84792816908ee152c71d87650a4e18e4308807880a3000c75982f5019a06aa015c02b21260144001402b8056000c02980aa80a3004c028413f9c16429a029c00300260e8c28f80f70c2a014423f84830806220c47493890f6e20ec69d8053267211b461888871cca10d425b84b90b6a19042c288bd104623cc27283f3046e09049f586df05061abca2a87a929d9014e001801300a503de0b081c8816b0d2c705402b8056000c055c01300a24c1a048c16125dd00ae0158003002602ac048861500a2220c99c8bb32329)))) (q (q (ReplayFast.packedGroup 6 0x25636592c8812715acadd934d0955022e25894a5095d020e58d84b080bb00ec953405583f601ac026c5c707f6076201cc0830b0500ae039845f0bde0392012c333183202e402a4015881e1b442c14003802e00e4015804d00720054001808b00a2102c01286990496004c34e80690efa00ec02e93ef29f217cc105856909125542045c08b0072013400180cb00d202a2045c039009a000c12592b6809b00e4015803922c6005401c800300a2086c04a80a3085a013401d805d0c0617cc2b4808b0baa174400980ab0f49022e00a804d007600e4001805100ba180c051842d0be615a42ea85d10d0e004c30480950816042c70580f900ce08dc1f9858319d243b202ed55707d24efa026c04d00b9014600980510115013601c8003012a086c00986a30d7e0a0c02680928147025401c8003002a086c051805d007614fc35181b125624aeca1492b2812b00e40018013002a029404a86970b32029c01c92d32586033496640a98072004c13e92cd016a43aa04ac03b0efa180c04a855f2aae128439280c4814f00e495b40a580ba00e406580a50072000c0098182814b0d6c05280390d2e029c96990671dd63bbc90892c325be21a42368389074a303c44186cf08ee047a052c039014a028e01c801504624ada04dc19b145e120a04ac73b0ab61bfa049c03909064d540a69210809b01340838518811f0fcc87f408b87a20c5c056405184be0c52021cb7b1e69005600a8017007200ac8b14015802a01a400b80390436000c01580af0d3215b434e804303e201441a5859d0552022c1a592dd25b64b4c875873105361b1c67191cd012a113a028c03907a5010e00b8039005600540348003015e4ada00ac017007200ac8b18039002e00ac00a8043258600e4028869725b64b3433592dc80a300e496d92d3031e4b32021c0170072000c00a805d00a200ac9588017002a00e40158003008606c434b92b3257219ac95d40438072005c0158003002a017405d92b6802b00e400b8003011e010c3308603002a1a5c096800d01364f1200ac039002e00ac021801501e64b0a021c017007200ac16b40158072005c01580430029023e00981b10185010e01c8487256d005600b8039000600ac06580150362024a00ac0150085017605280398072017404780a18626033ca968005001a0122047c08f002f2dbc00b408f8166028c050805d011e02a41a5830f015a0fbc2ef811881530174093930322e24764000854d115a2ebc6d4819f25d1028601c805d018e028c059810f01423acc17a848d0fee4cac8c1922f2366420a050c03900ba02cc0518127021e100c41d932b23064c948f2868d01aa028425a932d295a31a488140a381a602f405980a90d2e1a6408c85df014645e47d0919106ee464a051c05d06960fbc24687f7000222b434b8699061e031c2a585270146041413383d102ce097400282132a8e0bd491d939f211d028e2a5805d06960fbc2418811091a1fdc063821b0146035c09b804503360df417a811702e60bbc090839f1f5e478400281d0815302f4069834b0166017400080a90a961d9425a87290f8200142ef80e907de12ac1e885bb025e0852069c0bd016600e400088831fe64cac8c18bcb05a6034a05ec0b300ba031c09e80bd027e1a6407b413f81660174063813d017a04fc080830f035a041401c856d093a4874838930322e24bec982819b0a9a1cc45d140bd827e06f417a921d20e24c0c05e9170827f3f948ec921d20e24c0c8b8815313da066c2a69524827b02cc08741058202041209cc001110627fc3678b93261d04de1788d2d05e5049e0478101012e0c3c05641198c7a1f0208ac5df0f8103de07b9170821f00e4979410586160cea059c05d0072006c2648a4f016603a49a6878107de0f440b840e98616184c17740d5a64a4cac979869d0143028498840a9a2e246248c880a91f41034e992932b25e609bc7f940bd8a9a0112051d1a5226e3eec2d1923c812f0e441a08872812353042d5844680e336c40a74017802e034c05e83ff01d2390c9bd953080c301ac00d81b3012e03d202ec05d1e2a017403883d90122049c0388091020a537c02e83d9002e4dec051801704fa1c7403040a3802e4dec051409180ba0f6401c809100a60162048c07100ba01bc06a809109b2039a06ac21b020a017400b937b28ea00bc03780d500e20f6415b84f3002e10ec211827d0f924d247c390b521ee08940a9854d064a39d408c4105817a0172051c27d213d02462a580619a6221446ce405d80c2041402e807102c2024400380131a460c942489349200a33bc148409181460122030c05d062604140b08061000a004c0038d2305e20df41928091260e4ee407d900480c30414038805d0092314c1a58237056e0182082c05d019f006c527804880bb01c401c805d0026043c057810529be45c41a58e0b019d041601c805d021e02bc0098025020a1a64038811502c2000420182c3115a220c41d854b1c761a7484993411eba3d8499c923f222610dc21a934308ee03242f285e118960fcc280830504820c9a08ac039015e004c705834b0585043e02e8071021e0454a6f81370026033a09bc0131c16049e1a59170822b043c02e801300e205842469375022a013498f9093260e4d0491f8cc70a9601140bb9338821f01740d8801301eb132409584492ada) (q (ReplayFast.packedGroup 6 0x13607b92f2802700740d9801f00250076141801f0062047414a83c107920eec00e8103149e0404025952d1a8e1db42ef804d1062013c3f58208809f012c00f924c809b20549e093c3240646fc72f905907064f1a00ec29507760f24203801100661054025876d0bfa17cc026851708be1a1ca1c82a7076200742948768803b0044019801c809b1054026401d82560072026c08900960a0c2018831040a013434b8a9a809b004401983d68073004411e86cb047e023a018c6cb006200e40239285056e132475c804b009a008201cc075006210b4027801f0cc200e2027c03100a2012c027802080a30044034809d2771013e0088031094e08fc3d680dd27710136365801107b217c4849404780ea007c33082030073012c0154031807201d401880ff002e182461b853727a6074c0ea89da807301d43658039008e01343ae94de809b4c7c03494ea808f00e403a804581f6004201cc07503660ada01bc1e5002100c603a800303660084015c66100534a4c94f802580ba33da011c6cb2531008636592aa80274a7c1a592928023004c008801f8006011a008c0290022008c03486cb002600dc06093b901ce1eb41ad816f247e1a5c0009343111a105c2bb80cb0212115401c8469047608e4a6f802100e6007c0128b3b29de162c01540218d9648fc03493b9082e032c0848403107611fc40087c91ec2444ca218031026a312c26f94ef064a0cc401081c3028a067417a9494806f1b2c00192848023008c36580130006030494286cb006e444c039801f29be0c1c271909300221344a8381a701de027a01bc06927721b2c60c883b18960c9401884db1c8614bc849923f09c612a417a88b7019500c603493b9183220ec6258325016e31840db8573024a013ca7740298046030426382b68047004c01186cb29d64c1c02680e32771008e00184a70d9653aca6f854b0046424c0378cf680471b2c212816f00021a5c45693432a521a649dc4013808a004c025801900461c1401a4023808a004c0258019004600a4039806901824ee415b84a7006a0424206863b006212bc25a869b02de33d443e87b70d96537c8498065247d00c60258109003201cc4f285ef0bf2117cad580fd005218ec251869b0062062c097806680631b5436c83c903ad008e2638a0f0181004e01880450026030434f80230d361a843be803b025614fc06090031fca3fec7f6805110363fca011c0450062004c060869f00461324243801b08921a846d9853f08ce400c7f983351fd9008e022802304a600c400980c10d3e400c8008fe5006e01447f940379ff61fb43508fec80470114018801301821a7c00b80230d4201cc0d990031ef240047f28fed006e03b434d835b042e3fec7dd8fa105ea032201bcfe52002400c7f987ed0d363fea011c0450062004c060869f004600dc34d805180d23f947f6861f1ff500de022869b0d42400c7fd90011fe63fb43f68fe480470114018801301821a7c2648487149e006c3508449036636ccac48be500b614fca29800908ce0bd434d849f0cf2143404884ab01a2177c7f680a71ff64004a468ff28027005c011801304a21a6ca3d8e93042e014426384c9006e04ac22494c90dfa04c2028c2510026085c17a8e930d361a84011801700be014449b80a3015201b4151957d064a0fb4ad684db09e200ac2ad803b01964ee415b82df10ae4d64463846d02dd02a6051825100a23a4c34d80130d42008c0528103046a0fc40f9814f277215cc15b888702dd028e1288013126e014434f8e930d361a8401180170146029411a82a307e207cca64805306f6056c0a785a70cea1f442b486d30dfd028e011806d1c16014c03d810a80db057ca6481630e85017e12880131d26085c34f947b0d42005c03680a300bd029e9968be723e5017e34d82510026008c18e814906e60da4a338e0b1d3e017c24b949f017e172c61b81c081471984301831d025a05241b4946706ae547c9d5406d84a2004c10b82f50d3e51ec34d86a10046005c06593b901460d6c0d6831d02920dcc1b494670b2a3a7c02f849729de119c05f85cb00da2b948c9923d03364242051c2510026085ca3d801700a63c0c0a4831c8063011455f80a701520304009869b0146314c10b833f01ea00c41798c6b00a502a6053804504a20302053c0450d3e2afc34d86a1014e02a405580b3849a0f4438f80af8f064fba056c097119a239c1dc871e8153011405386a10d3e2afc05683d1042a001407680a8815b0114055cdeb001a0424054d0031fda04a47f940a7957e005c011801304a23a4c05181272b0e37ac075815f001a1b4ca4f84ae814b184c1a483d081472afc1e88e92810f15ec30a8ebf18c222a4160890b08e2137c2f08086808b3f4405180452525028e05186cb2556092c26483f90175011636592ab01464a7c02e8ed31dae45543b2800108fe1f0425a88ad11061ca43e486111e86149c21a806f240a18e42db850120b6066c02280a50ce6045c406835f02ad02962be8da907264a6a02ec53f0a920172051c6cb255601a424386610c064a6c949950720b6028c86f80a50a7a14ec2b9853f0fea4a9434b812c814b4814084810325164554950838303360c6a051c6cb2556121c949860300d24a6c039838f27550136026845700d213240ec84ab0a7e0454a75404d80d636cc00281fb0099) (ReplayFast.packedGroup 6 0x3c00180230d96000c8ac905d21c2481c94e80d9033611bc24180570f6e08dc407400f8022002c037800700e600c4044800f0d96456482e90e1240e0a1406c809a801f002c0398089000e00e2005c007002200749dc8055056e0004441800b096a522406e400b800e00749dc806929d600c402a82b700a600bc008800f0002551c0738033001612c404185df0cfe21bc31388a90ae603442a393610e0d007600780070062112c02282b709924d8c045850f0d0209640d085610105003e0038011001e0adc00e8069277211bc3c480070022007403493b90206003c15b84af09621ccc26d84e1100e163c6c7401d800e003c15b80270062004401980530a2e007425a84cd003e008400184a7047a00949dc80db0016182a012c01108de1734219401f801e001c15b86a1008a4ee200ec007001e0adc018801109621ccca5680832772189c10388310db61b541418933003a1a6c010401d8022000c63684a6801f001c0188011099250b40d980550e66129c9dc800f0026020c025886f0c4e0654010817108ce08f414193cb27f5004ea1684c90462043441384e1034211042478158801f165438c400b89da2472003c00b003a003c00384c9090e1b6402582ad034a563a007c01d001600c434d869f2a6a2f549ce93e30816104c16a82cb2af20e5a003c007007a0074009851f00961a7c005800f003e001443b94e30e99007ea4782190d3635d4057831c801f147c350804c800f0074009851f0096002c0078007020200da007c01f094a130c251801d0026147c025869f002e00b40058011006615b4012858d03ce1a840088033005a163427a805103b61a6c24d800f067a0504099849d0bb9003e34d800f049e02ca028c02d002200cc0ae805d0b9e1a6c0a280510692016a02ec15d005a0044019814f06921a6c028805b96ee4eb41bf826680a352f41fa400f805a1a6c018801100662ddc11a93ef001e51b43c182a31af100960168031002200cc1a188cd157e02b447395790d4221d415084f507ba19dc2a3401380620094009922f0c06040c1d080768027009400984a50442014400e4037a91e086410a869b049a4eb401b4051894a1a84027c04f0021004e00e803d0d36004a027c05125e500f600e80770096002c4668abf015a239cabc821510ea001416584b3059e1b5a009c077007a440c00e80730d4201dc025869f002500f600e8025002200cc35084d100ee420c025869f096a00b400580d900ba06dc1ca803d02a2013c02d8145064a11fc09c841d27124adc13b82e2807b004401e803f046e1bec10982f50765017600e802509a201dc25a800b009e004484184b30bbe11fc20e87cf04ee05e2027c04b000a523c10c8215049a4f8c01bc6d70f060c72012c01d005a002c00f80771c8612bc255804b2106001400680730bfa523c10a869f0d361b6436d8237049a1a843c186e904ce1a1c1a485a702960544881801101b20e5401e401f803a002c00f80ed00961a6c36c93f1275a04bcabc8b76803f007c02585950031007e10a869b0db209349d6401d8016007c0189205003a0014006807300de437c82d802509b61294a9a92a7006e013c94f806913e614fc02f404fa526004406c8549090606242ec87c10f6e05b413a8080806f54d40b88487048d009600f801d000a002c03b929f004a4a4c2648be5089254d40494025803e0b2495385490f823b4479a401d8442002c018802502e20072012c01f0efa4a9c94f8025285a13649494025803e1df4953929f240a177c01283d90366416c926807f22a9009600f877d254e4a7c00892930a924f0c01b88a326ea0af4012929a8017007c005800d009e01a424389f300ee14fc26d805d00bf0044949880725350176027807709b6002c006945d0ae627cc29f848700d21a6c008805d25f6116c974405d80220ed46309316809f002c0378073009e017434d869f05061d24018801100ce017c9798f0b1e1e43d498292fb243a036424687e10102066c350808725d1017e018800b00e601bc002804f00321a6c02f805d00ce0a0c0088071245e4b349929103070611e4036805680e301cc00c806f000a00c4008803300f214fc2a480710076443c217815480f31a6c0088001110610d415e846f024501c6008853f0a9200ec88792db247601e402b406d9ce61912033c01120e2420c844847901c20ed404c908e80bb01cc00c80050d361a7c00680090062004401984c90d4236cc5f28449093e119c33c85ab01a20544a299589046e188c008404f8016001400f804f099236cc22484670a7e4a7c02e87c10d32177c08984aa80bb03c494d404f803e4a7c014c01f091a4dd4949802925361a64008805d057a4a92014c01108de017421a40258d324a92005c0310442002c145804b05a20a3400f8025099250b4701804f0bbe416c902929f22aa01fc95340258096007c0148025252500a6025801f253d002e110800b0442005c02583d9003b007c8aa92930eba4a7a007c2ab07ba10241f880708017002c00e81b3003e003c01440658366004494980fb2535017e04b810507a1003e0d9802d0d3e003c108952d02ea1a84009c1b300221a6c0268051002203ec8bc931725864c7498d8b7b0735002e00e81b3000e002c009869f014a1a8402d81b3126e54b41e8820b03e608d202dc011009a0d2c028c0fb2621))) (q (ReplayFast.packedGroup 5 0x4782016c02d000e01cc8f080030e1a005c01890e500564182018c383005f1a7c201885d1ada4c72016c02d000a1a6c34f8017005e0ecc17a8217046e00c42438040806300bc018908920e2187c033403189221ebc0398007002200c48ec91ed08ba42ea018c383080621740398d6d00564442017c073000e419c8e6802b21d500b6008869b0d3e001c2489359234a48f491a8475037d008e00e8015006a4ee40a3800729de1b2c016911300e6008a016c6cb002e424c015c4910fce06e400880d90bb202c426d827504f210747688542804700440d98024803b005403a801d099206cc75c804a803b005400e80230056008c9dc402b80ea0044012c0fb056d008e03a80070022198461b84db0d3e008c07d802523aa32ac97b4025800e087c63040238cc21a7c7a184b500f601d4003801100464b948e992ed065e45aa011c043009d007603a8015000e008c3308c371e8601ec26d84b50d3e00748e392bf25624b142f592c6803b01d400880fb003a061495940238022025407d8084803b001c00891c50a66095200ac015003a008c001807500c9008e0018021003a000c003802500564704001929b00464a7c95484870d2e4a4c30f92a48057000c94540258006009c012928a804f001c00191c0804b00740018011004a1a5c94d83df2549009600e80032552008e001929b240a306400fc3830275007600180070d3a007490291c1251605ec954401d8006008403a8203005500560018021008e000c9028003249a4a2c1c1836f22a9004e0018020801b000c243929f04ca001438740098006022492480db0d3a01a42ef924f031a050a001c013000607f400686cb22fe002400140138022000c11e81fd00260fcc4594013838a1a6400181fd056e1eb40b74003800601f2006c00300fa001c0fe94ef001a07f4a758011047a07f41c086cb047e4d0c34e931e801f08c40d082ad00250036007800d002208f400a400f85b60042006c1fd0195002e29f803b1a8d002611f8010800f004401980070016001400784c908922f94222801f0046127c00486b708c10026003800f001600142648449088a008c0068009002200cc1fd858d0fa20072011c4c90d0219e4156850d08c208c45e0401f801e13240058005088a11240068009000e004401981fb0d321164035811307f600761a784aa801f002c0398007002222cc007801901121d84010400f800e003c00186a10041003e3658011003a002c039800f0032001434d800700de00340188033092200043d78883028e22cca6f811b21264ce406c804908f20ed401f80cb02220eca00ec007056d003e003800b00e601bc00280310022) (q (ReplayFast.packedGroup 4 0x1cc9dc800f0049000600280150002012c3828018800300140018011004e001c243929f07b2416c4f6800108064ef44468831001a0024a48929b0d321f2a003c003002a031c902802700524a7c0848b211502437c015905a800b001c00294de800f005400e8005000e0054050800b000645c48aa918323221a7c3639192800f001c8944005802a004c01180a1003e002c00280270d3e1a6c350800723b247848f991f10fda47b2005c4c900362f94222844900c6115c0494005803e005400980c70046028400b800b0d3e1a840178deb005a00143ae804c805f0d2c026400b8022054c001800b240a416caa1847e805b2afc34d80b3030d007e00a8013018e008c0508011002e000c019802d253e420c917869b0d42066c04685e3009e0bd40029423003d00b600391e480470054009801d890e042430180ed13e651741f7804901d2286452385c90a460f440f386da8027001ca77801500220074009802d019e008a016c51f00220184011c2b717621a849dc401d8006008400b8011002a001c34f94eb00d210349dc869b028e05bc23a845b01be06d200ac0150d42007200fc21704320a3c38f401d803a00540118035000e004434f802d036600bc01880fb08064adc8ec801f260900c60d9801101f64872017c0030e1a001c9618383005e) (ReplayFast.packedGroup 0 0xb20014001801100020084025801900d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40242 : (runProg 6 (evenMask 217) (s40242,get4 s40242 0) p40242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h55 h57 h74 h85 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s40242 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3427,(R (R Z6878 u55 55) u119 119),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R (R Z904 u2 2) u17 17),Z4761,Z7408,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1638 32),Z5253,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2337,Z6090,Z2337,Z2337⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3639,Z7016,(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4910,(R (R Z7561 u55 55) u119 119),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1846,Z5391,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z6307,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,Z7152,(R u65 Z446 65)⟩,⟨Z1317,Z5057,Z7758,Z1317⟩,⟨(R u48 Z2041 48),Z5610,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6535,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z653,Z4235,(R Z7272 u74 74),Z653⟩,⟨(R u21 Z1480 21),Z5147,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2209,Z5840,Z2209,Z2209⟩,⟨(R u118 Z3192 118),Z6733,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,Z6899,(R u65 Z116 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4793,Z7451,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5270,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z6142,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z297,Z3686,(R Z7044 u74 74),Z297⟩,⟨Z1180,Z4936,Z7615,Z1180⟩,⟨Z1870,Z5416,Z1870,Z1870⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6350,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z519,Z3870,(R Z7178 u74 74),Z519⟩,⟨(R Z1358 u74 74),Z5073,Z7794,(R Z1358 u74 74)⟩,⟨Z2084,Z5691,Z2084,Z2084⟩,⟨(R u115 Z3034 115),(R (R Z6585 u55 55) u119 119),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z679,Z4395,Z7300,Z679⟩,⟨(R Z1518 u85 85),Z5174,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2232,(R (R Z5938 u55 55) u119 119),Z2232,Z2232⟩,⟨(R Z3262 u119 119),(R (R (R Z6760 u55 55) u74 74) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3512,Z6935,(R (R Z164 u2 2) u3 3)⟩,⟨Z996,Z4839,Z7487,Z996⟩,⟨(R (R Z1759 u97 97) u114 114),Z5328,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2406 48),(R Z6190 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z335,Z3724,Z7071,Z335⟩,⟨(R u32 Z1219 32),Z4985,Z7699,(R u32 Z1219 32)⟩,⟨(R u101 Z1951 101),Z5531,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2671,Z6400,Z2671,Z2671⟩⟩,⟨⟨Z557,Z3975,(R Z7205 u74 74),Z557⟩,⟨Z1398,Z5097,(R (R Z7850 u55 55) u119 119),Z1398⟩,⟨Z2138,Z5729,Z2138,Z2138⟩,⟨Z3100,Z6646,Z3100,Z3100⟩⟩,⟨⟨Z739,Z4535,(R (R Z7328 u55 55) u119 119),Z739⟩,⟨(R u96 Z1556 96),Z5197,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z5992,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,Z6796,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z189,Z3564,Z6983,Z189⟩,⟨Z1030,Z4870,Z7524,Z1030⟩,⟨(R u115 Z1810 115),Z5362,(R u115 Z1810 115),(R u115 Z1810 115)⟩,⟨(R u48 Z2456 48),Z6242,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z360,Z3773,Z7106,Z360⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5019,Z7731,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z1998 u37 37) u55 55),Z5568,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R Z2865 u55 55),Z6444,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z613 u74 74),Z4083,(R Z7242 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1426 32),Z5127,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5765,Z2170,Z2170⟩,⟨(R Z3131 u57 57),(R (R Z6699 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z771,Z4740,(R (R Z7366 u55 55) u119 119),Z771⟩,⟨(R u32 Z1582 32),Z5225,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2302,Z6038,Z2302,Z2302⟩,⟨Z3372,Z6841,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z6882,(R u65 Z24 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4768,Z7434,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5257,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u101 Z2341 101),(R Z6102 u74 74),(R u101 Z2341 101),(R u101 Z2341 101)⟩⟩,⟨⟨Z283,Z3647,(R (R Z7023 u55 55) u119 119),Z283⟩,⟨(R Z1121 u54 54),Z4916,Z7582,(R Z1121 u54 54)⟩,⟨Z1853,Z5396,Z1853,Z1853⟩,⟨(R u112 Z2482 112),Z6322,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3856,Z7157,(R u65 Z452 65)⟩,⟨Z1333,Z5061,Z7766,Z1333⟩,⟨(R u48 Z2050 48),Z5657,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z6548,Z2999,Z2999⟩⟩,⟨⟨Z660,Z4267,(R (R (R Z7279 u55 55) u74 74) u119 119),Z660⟩,⟨(R u21 Z1486 21),Z5152,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2215,Z5849,Z2215,Z2215⟩,⟨Z3223,Z6741,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z6906 u74 74),(R u65 Z126 65)⟩,⟨Z968,Z4805,Z7459,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5277,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2378 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z308,Z3703,(R Z7050 u74 74),Z308⟩,⟨(R (R Z1197 u85 85) u119 119),Z4946,(R (R Z7628 u55 55) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1912 101),Z5425,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2646,Z6368,Z2646,Z2646⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3874,(R (R (R Z7184 u55 55) u74 74) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1373,Z5078,Z7821,Z1373⟩,⟨(R (R Z2108 u9 9) u57 57),Z5695,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3044,Z6590,Z3044,Z3044⟩⟩,⟨⟨Z695,Z4411,Z7306,Z695⟩,⟨(R u32 Z1522 32),Z5179,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6769,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z177,Z3521,Z6940,Z177⟩,⟨Z1014,Z4849,Z7492,Z1014⟩,⟨(R (R Z1763 u97 97) u114 114),Z5334,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6206 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z346,Z3756,Z7080,Z346⟩,⟨(R u96 Z1235 96),Z4996,Z7704,(R u96 Z1235 96)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5539,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨(R Z2680 u114 114),Z6412,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z561,Z3999,(R (R (R Z7211 u55 55) u74 74) u119 119),Z561⟩,⟨Z1403,Z5106,Z1403,Z1403⟩,⟨Z2144,Z5740,Z2144,Z2144⟩,⟨Z3105,(R (R Z6659 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z745,Z4575,Z7346,Z745⟩,⟨(R u96 Z1560 96),Z5202,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2269 112),Z6004,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,Z6803,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z193,Z3613,Z6989,Z193⟩,⟨Z1037,Z4883,Z7529,Z1037⟩,⟨Z1819,Z5369,Z1819,Z1819⟩,⟨(R u48 Z2462 48),Z6268,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z377,Z3800,Z7122,Z377⟩,⟨Z1286,Z5030,(R (R Z7737 u55 55) u119 119),Z1286⟩,⟨(R u101 Z2004 101),Z5574,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2891 u119 119),Z6506,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z618,Z4139,(R Z7247 u74 74),Z618⟩,⟨(R u96 Z1440 96),Z5133,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z5772,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6708,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z775,Z4744,Z7381,Z775⟩,⟨(R u96 Z1602 96),Z5233,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2316 u37 37),Z6046,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3445,Z6887,(R u65 Z62 65)⟩,⟨Z926,Z4774,(R (R Z7440 u55 55) u119 119),Z926⟩,⟨(R u96 Z1648 96),Z5261,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6113,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z288,Z3656,(R (R Z7032 u55 55) u119 119),Z288⟩,⟨(R u118 Z1140 118),Z4923,Z7591,(R u118 Z1140 118)⟩,⟨Z1859,Z5402,Z1859,Z1859⟩,⟨(R u112 Z2487 112),(R (R Z6334 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z475,Z3860,(R (R Z7168 u55 55) u119 119),Z475⟩,⟨Z1340,Z5065,(R (R Z7778 u55 55) u119 119),Z1340⟩,⟨(R u112 Z2065 112),Z5662,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R (R Z6556 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z667,Z4303,(R (R (R Z7287 u55 55) u74 74) u119 119),Z667⟩,⟨Z1505,Z5158,Z1505,Z1505⟩,⟨Z2223,Z5861,Z2223,Z2223⟩,⟨(R Z3235 u55 55),Z6746,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R (R (R Z6913 u55 55) u74 74) u119 119),(R u65 Z130 65)⟩,⟨Z979,Z4816,Z7472,Z979⟩,⟨(R Z1734 u2 2),Z5293,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2388 112),(R Z6170 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3708,Z7055,(R (R Z321 u3 3) u5 5)⟩,⟨Z1201,Z4960,Z7688,Z1201⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z5488,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6380,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z542,Z3878,(R Z7192 u74 74),Z542⟩,⟨Z1378,Z5083,Z7831,Z1378⟩,⟨Z2116,Z5704,Z2116,Z2116⟩,⟨Z3054,Z6629,Z3054,Z3054⟩⟩,⟨⟨(R Z720 u74 74),Z4431,Z7311,(R Z720 u74 74)⟩,⟨(R u32 Z1532 32),Z5184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2241,(R Z5964 u74 74),Z2241,Z2241⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6777,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z181,Z3533,Z6953,Z181⟩,⟨Z1018,Z4860,Z7512,Z1018⟩,⟨(R (R Z1789 u3 3) u51 51),Z5339,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z350,Z3761,Z7086,Z350⟩,⟨(R u96 Z1242 96),Z5001,Z7717,(R u96 Z1242 96)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5544,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 Z2776 118),Z6428,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z565,Z4019,(R Z7220 u74 74),Z565⟩,⟨Z1410,Z5111,Z1410,Z1410⟩,⟨Z2154,Z5745,Z2154,Z2154⟩,⟨Z3113,Z6668,Z3113,Z3113⟩⟩,⟨⟨Z749,Z4711,Z7352,Z749⟩,⟨(R u32 Z1574 32),Z5208,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),(R (R Z6016 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R (R Z6814 u55 55) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3617,(R (R Z6997 u55 55) u119 119),(R u65 Z231 65)⟩,⟨Z1041,Z4892,Z7536,Z1041⟩,⟨Z1824,Z5375,Z1824,Z1824⟩,⟨(R u48 Z2469 48),(R (R Z6280 u55 55) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z385,Z3828,Z7130,Z385⟩,⟨(R (R Z1305 u81 81) u121 121),Z5040,Z7748,(R (R Z1305 u81 81) u121 121)⟩,⟨(R u101 Z2018 101),Z5582,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2965,(R (R Z6520 u55 55) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z634,Z4171,(R (R (R Z7253 u55 55) u74 74) u119 119),Z634⟩,⟨(R u96 Z1450 96),Z5138,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),Z5784,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3158,(R Z6714 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4749,(R (R Z7392 u55 55) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5240,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z6062,Z2327,Z2327⟩,⟨Z3395,Z6863,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3452,Z6894,(R u65 Z68 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4779,Z7446,(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5265,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z6126,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z293,Z3677,(R Z7037 u74 74),Z293⟩,⟨(R u21 Z1159 21),Z4929,Z7596,(R u21 Z1159 21)⟩,⟨Z1866,Z5407,Z1866,Z1866⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6342,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3864,Z7172,(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1354 u74 74),Z5069,Z7784,(R Z1354 u74 74)⟩,⟨(R u112 Z2073 112),Z5671,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u115 Z3030 115),Z6574,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z671,Z4379,(R Z7291 u74 74),Z671⟩,⟨(R Z1514 u85 85),Z5168,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨Z3253,(R Z6751 u74 74),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z160,Z3503,Z6922,Z160⟩,⟨Z990,Z4820,Z7477,Z990⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z6178 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z331,Z3716,Z7061,Z331⟩,⟨(R u32 Z1210 32),Z4975,Z7694,(R u32 Z1210 32)⟩,⟨Z1942,Z5521,Z1942,Z1942⟩,⟨(R u115 Z2661 115),Z6392,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z550,Z3882,(R Z7199 u74 74),Z550⟩,⟨Z1388,Z5091,(R (R Z7839 u55 55) u119 119),Z1388⟩,⟨(R (R Z2133 u97 97) u121 121),Z5714,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3080,(R (R Z6639 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z735,Z4515,Z7318,Z735⟩,⟨(R u96 Z1546 96),Z5189,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),Z5974,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,Z6787,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z185,Z3557,Z6964,Z185⟩,⟨Z1025,Z4864,(R (R Z7518 u55 55) u119 119),Z1025⟩,⟨Z1798,Z5357,Z1798,Z1798⟩,⟨(R u112 Z2434 112),(R Z6228 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z354,Z3765,Z7096,Z354⟩,⟨Z1254,Z5014,Z7722,Z1254⟩,⟨(R u118 Z1969 118),Z5559,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6436 u55 55) u119 119),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z591,Z4055,(R Z7226 u74 74),Z591⟩,⟨(R u32 Z1418 32),Z5117,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z5751,Z2164,Z2164⟩,⟨Z3120,(R (R Z6694 u55 55) u119 119),Z3120,Z3120⟩⟩,⟨⟨Z765,Z4735,(R (R Z7358 u55 55) u119 119),Z765⟩,⟨(R u32 Z1578 32),Z5217,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),Z6030,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,Z6836,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z261,Z3632,Z7003,Z261⟩,⟨(R u21 Z1057 21),Z4905,Z7549,(R u21 Z1057 21)⟩,⟨Z1834,Z5379,Z1834,Z1834⟩,⟨(R u112 Z2474 112),Z6294,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z403,Z3832,Z7135,Z403⟩,⟨Z1310,Z5046,Z7753,Z1310⟩,⟨(R u48 Z2032 48),Z5597,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,Z6530,Z2985,Z2985⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4211,(R (R (R Z7261 u55 55) u74 74) u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5143,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z5832,Z2200,Z2200⟩,⟨(R Z3182 u54 54),(R (R Z6727 u55 55) u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4754,Z7400,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5248,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u101 Z2332 101),Z6076,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3417,Z6868,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R (R Z6879 u55 55) u119 119),(R u65 Z19 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4762,Z7416,(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5254,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u101 Z2338 101),Z6092,(R u101 Z2338 101),(R u101 Z2338 101)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3641,(R (R Z7018 u55 55) u119 119),(R (R Z269 u2 2) u5 5)⟩,⟨Z1095,Z4911,(R (R Z7562 u55 55) u119 119),Z1095⟩,⟨Z1847,Z5393,Z1847,Z1847⟩,⟨(R u112 Z2479 112),Z6308,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3852,(R (R Z7154 u55 55) u119 119),(R u65 Z447 65)⟩,⟨Z1321,Z5058,(R (R Z7763 u55 55) u119 119),Z1321⟩,⟨(R u48 Z2045 48),Z5618,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6536,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z654,Z4239,(R (R (R Z7274 u55 55) u74 74) u119 119),Z654⟩,⟨(R u21 Z1483 21),Z5149,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2211,Z5841,Z2211,Z2211⟩,⟨(R u118 Z3193 118),Z6734,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R Z6901 u74 74),(R u65 Z117 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4795,Z7452,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5271,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z6146,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z298,Z3697,(R Z7046 u74 74),Z298⟩,⟨Z1191,Z4938,Z7616,Z1191⟩,⟨(R u101 Z1899 101),Z5417,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u115 Z2626 115) u119 119),Z6358,(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩⟩,⟨⟨Z522,Z3871,(R Z7179 u74 74),Z522⟩,⟨(R Z1359 u74 74),Z5074,Z7796,(R Z1359 u74 74)⟩,⟨(R Z2104 u57 57),Z5692,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z3035,(R (R Z6586 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z680,Z4399,Z7301,Z680⟩,⟨Z1519,Z5175,Z1519,Z1519⟩,⟨Z2233,Z5943,Z2233,Z2233⟩,⟨Z3264,(R Z6761 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3515,Z6936,(R (R Z165 u2 2) u3 3)⟩,⟨Z999,Z4842,Z7488,Z999⟩,⟨(R Z1760 u97 97),Z5330,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2407 48),(R Z6192 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z336,Z3733,Z7073,Z336⟩,⟨(R u32 Z1221 32),Z4992,(R (R Z7701 u55 55) u119 119),(R u32 Z1221 32)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z5535,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2672,Z6406,Z2672,Z2672⟩⟩,⟨⟨Z558,Z3979,(R Z7206 u74 74),Z558⟩,⟨Z1400,Z5100,(R (R Z7851 u55 55) u119 119),Z1400⟩,⟨Z2140,Z5733,Z2140,Z2140⟩,⟨Z3101,Z6648,Z3101,Z3101⟩⟩,⟨⟨Z740,Z4543,Z7329,Z740⟩,⟨(R u96 Z1557 96),Z5198,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),Z5994,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3324,Z6797,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z190,Z3572,Z6985,Z190⟩,⟨Z1031,Z4876,Z7525,Z1031⟩,⟨(R u115 Z1811 115),Z5363,(R u115 Z1811 115),(R u115 Z1811 115)⟩,⟨(R u48 Z2457 48),Z6244,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z366,Z3774,Z7118,Z366⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5020,Z7732,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z1999 u37 37),Z5569,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2866 u54 54),Z6446,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z614 u74 74),Z4091,(R (R (R Z7244 u55 55) u74 74) u119 119),(R Z614 u74 74)⟩,⟨(R u32 Z1430 32),Z5128,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5766,Z2176,Z2176⟩,⟨Z3141,(R (R Z6700 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z772,Z4741,Z7377,Z772⟩,⟨(R u96 Z1599 96),Z5228,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,Z6040,Z2305,Z2305⟩,⟨Z3375,Z6842,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z6883,(R u65 Z25 65)⟩,⟨Z920,Z4769,Z7435,Z920⟩,⟨(R u96 Z1645 96),Z5258,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2344,(R Z6104 u74 74),Z2344,Z2344⟩⟩,⟨⟨Z284,Z3649,Z7024,Z284⟩,⟨(R u118 Z1134 118),Z4919,(R (R Z7584 u55 55) u119 119),(R u118 Z1134 118)⟩,⟨Z1856,Z5397,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z6324,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z455 u74 74),Z3857,(R (R Z7159 u55 55) u119 119),(R Z455 u74 74)⟩,⟨Z1335,Z5062,Z7767,Z1335⟩,⟨(R u112 Z2058 112),Z5658,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,(R (R Z6553 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z663,Z4271,(R Z7280 u74 74),Z663⟩,⟨Z1489,Z5153,Z1489,Z1489⟩,⟨Z2217,Z5857,Z2217,Z2217⟩,⟨Z3224,Z6742,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R Z6907 u74 74),(R u65 Z127 65)⟩,⟨(R u115 Z969 115),Z4806,Z7460,(R u115 Z969 115)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2385 112),Z6160,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z309,Z3704,(R Z7051 u74 74),Z309⟩,⟨(R (R Z1198 u85 85) u119 119),Z4948,(R (R Z7629 u55 55) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5453,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2647,Z6374,Z2647,Z2647⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3875,(R Z7185 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨Z1374,Z5080,(R (R Z7827 u55 55) u119 119),Z1374⟩,⟨(R (R Z2109 u9 9) u57 57),Z5696,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u115 Z3045 115),Z6594,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z697,Z4415,Z7307,Z697⟩,⟨(R u32 Z1523 32),Z5181,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2238,Z5958,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6772,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3522,(R (R Z6942 u55 55) u119 119),Z178⟩,⟨Z1015,Z4852,Z7494,Z1015⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨(R u48 Z2411 48),(R Z6210 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z347,Z3758,Z7081,Z347⟩,⟨(R u96 Z1236 96),Z4998,Z7712,(R u96 Z1236 96)⟩,⟨(R u101 Z1957 101),Z5540,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6414,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z562,Z4003,(R Z7212 u74 74),Z562⟩,⟨Z1407,Z5107,Z1407,Z1407⟩,⟨Z2145,Z5742,Z2145,Z2145⟩,⟨Z3107,(R (R Z6660 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z746,Z4579,Z7347,Z746⟩,⟨(R u96 Z1561 96),Z5203,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2273 112),Z6006,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z6804,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,Z6992,(R u65 Z221 65)⟩,⟨Z1038,Z4885,Z7532,Z1038⟩,⟨Z1820,Z5370,Z1820,Z1820⟩,⟨(R u48 Z2465 48),Z6270,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z378,Z3823,(R (R Z7124 u55 55) u119 119),Z378⟩,⟨Z1292,Z5032,Z7738,Z1292⟩,⟨(R u101 Z2007 101),Z5575,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2946,(R (R Z6517 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4147,(R Z7248 u74 74),Z621⟩,⟨(R u96 Z1444 96),Z5134,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z5775,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3155 u117 117),Z6710,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z777,Z4745,Z7382,Z777⟩,⟨(R u96 Z1603 96),Z5235,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,Z6048,Z2318,Z2318⟩,⟨Z3392,Z6850,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3446,Z6890,(R u65 Z64 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4775,Z7441,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5262,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z6114,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z289,Z3658,(R (R Z7033 u55 55) u119 119),Z289⟩,⟨(R u118 Z1141 118),Z4924,(R (R Z7593 u55 55) u119 119),(R u118 Z1141 118)⟩,⟨Z1860,Z5404,Z1860,Z1860⟩,⟨(R u49 Z2500 49),(R (R Z6336 u55 55) u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z478,Z3861,(R (R Z7169 u55 55) u119 119),Z478⟩,⟨Z1342,Z5066,Z7779,Z1342⟩,⟨(R u112 Z2067 112),Z5666,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6558,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z668,Z4315,(R (R (R Z7288 u55 55) u74 74) u119 119),Z668⟩,⟨Z1508,Z5160,Z1508,Z1508⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨(R Z3236 u55 55),Z6747,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R Z6914 u74 74),Z141⟩,⟨(R u115 Z980 115),Z4817,Z7473,(R u115 Z980 115)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5298,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6172 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3710,Z7057,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1203 32),Z4969,Z7690,(R u32 Z1203 32)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z5497,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6386 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z544,Z3879,(R Z7193 u74 74),Z544⟩,⟨Z1380,Z5086,Z7832,Z1380⟩,⟨Z2122,Z5706,Z2122,Z2122⟩,⟨Z3075,Z6630,Z3075,Z3075⟩⟩,⟨⟨Z721,Z4443,Z7313,Z721⟩,⟨(R u32 Z1533 32),Z5185,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6782,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3543,(R (R Z6955 u55 55) u119 119),Z182⟩,⟨Z1019,Z4861,Z7513,Z1019⟩,⟨(R (R Z1791 u3 3) u51 51),Z5342,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),(R Z6222 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z351,Z3762,Z7088,Z351⟩,⟨(R u96 Z1244 96),Z5002,(R (R Z7719 u55 55) u119 119),(R u96 Z1244 96)⟩,⟨(R u118 Z1962 118),Z5545,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),(R (R Z6433 u55 55) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z567,Z4027,(R Z7221 u74 74),Z567⟩,⟨Z1411,Z5113,Z1411,Z1411⟩,⟨Z2156,Z5746,Z2156,Z2156⟩,⟨Z3114,Z6670,Z3114,Z3114⟩⟩,⟨⟨Z761,Z4719,Z7353,Z761⟩,⟨(R u32 Z1575 32),Z5211,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),Z6018,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,Z6832,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3618,Z6998,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1044 21),Z4899,Z7537,(R u21 Z1044 21)⟩,⟨Z1826,Z5376,Z1826,Z1826⟩,⟨(R u48 Z2471 48),Z6284,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z392,Z3829,Z7131,Z392⟩,⟨(R (R Z1306 u81 81) u121 121),Z5041,(R (R Z7750 u55 55) u119 119),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2021,Z5583,Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),Z6522,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4179,(R Z7255 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1451 96),Z5139,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨(R Z3179 u54 54),Z6720,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R (R Z7393 u55 55) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5241,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u101 Z2329 101),Z6064,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3397,(R (R Z6865 u55 55) u119 119),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3454,Z6895,(R u65 Z71 65)⟩,⟨Z936,Z4785,Z7447,Z936⟩,⟨(R u96 Z1653 96),Z5266,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),Z6130,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z294,Z3680,(R Z7039 u74 74),Z294⟩,⟨(R u21 Z1160 21),Z4932,(R (R Z7601 u55 55) u119 119),(R u21 Z1160 21)⟩,⟨Z1867,Z5409,Z1867,Z1867⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6344,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3866,(R Z7174 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨Z1355,Z5070,(R (R Z7791 u55 55) u119 119),Z1355⟩,⟨(R u112 Z2074 112),Z5685,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3031,Z6576,Z3031,Z3031⟩⟩,⟨⟨Z676,Z4383,Z7294,Z676⟩,⟨Z1515,Z5170,Z1515,Z1515⟩,⟨Z2229,Z5879,Z2229,Z2229⟩,⟨(R Z3258 u119 119),(R Z6753 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z161,Z3505,Z6925,Z161⟩,⟨Z991,Z4824,(R (R Z7483 u55 55) u119 119),Z991⟩,⟨Z1751,Z5305,Z1751,Z1751⟩,⟨(R u48 Z2403 48),(R Z6180 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z332,Z3719,(R (R Z7064 u55 55) u119 119),Z332⟩,⟨(R u32 Z1212 32),Z4979,Z7695,(R u32 Z1212 32)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5524,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u115 Z2662 115),Z6394,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z551,Z3883,(R Z7200 u74 74),Z551⟩,⟨Z1389,Z5092,Z7841,Z1389⟩,⟨(R (R Z2134 u97 97) u121 121),Z5716,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3081,(R (R Z6640 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z736,Z4519,Z7321,Z736⟩,⟨(R u96 Z1547 96),Z5192,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),Z5978,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R (R Z6789 u55 55) u119 119),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z186,Z3559,(R (R Z6967 u55 55) u119 119),Z186⟩,⟨Z1027,Z4865,Z7519,Z1027⟩,⟨(R u115 Z1799 115),Z5359,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2435 112),(R Z6230 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z356,Z3767,Z7097,Z356⟩,⟨Z1255,Z5015,(R (R Z7727 u55 55) u119 119),Z1255⟩,⟨Z1977,Z5560,Z1977,Z1977⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6438,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z600,Z4067,(R Z7238 u74 74),Z600⟩,⟨(R u32 Z1419 32),Z5120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z5752,Z2165,Z2165⟩,⟨Z3121,(R (R Z6696 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z767,Z4736,Z7359,Z767⟩,⟨(R u32 Z1579 32),Z5219,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2287 112),(R Z6034 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3633,(R (R Z7005 u55 55) u119 119),Z262⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4906,Z7550,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1839,Z5380,Z1839,Z1839⟩,⟨(R u112 Z2475 112),Z6298,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z404,Z3842,Z7136,Z404⟩,⟨Z1312,Z5049,(R (R Z7755 u55 55) u119 119),Z1312⟩,⟨(R u48 Z2035 48),Z5601,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,Z6532,Z2988,Z2988⟩⟩,⟨⟨Z650,Z4215,(R Z7262 u74 74),Z650⟩,⟨(R u96 Z1458 96),Z5144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z5833,Z2203,Z2203⟩,⟨(R Z3184 u54 54),Z6729,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4757,Z7401,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1632 32),Z5250,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2333,Z6078,Z2333,Z2333⟩,⟨Z3418,(R (R Z6870 u55 55) u119 119),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R (R Z6880 u55 55) u119 119),(R u65 Z20 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4763,(R (R Z7419 u55 55) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5255,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u101 Z2339 101),Z6094,(R u101 Z2339 101),(R u101 Z2339 101)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3642,Z7020,(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1101 21),Z4914,(R (R Z7563 u55 55) u119 119),(R u21 Z1101 21)⟩,⟨Z1848,Z5394,Z1848,Z1848⟩,⟨(R u112 Z2480 112),Z6310,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7155,(R u65 Z449 65)⟩,⟨Z1326,Z5059,(R (R Z7764 u55 55) u119 119),Z1326⟩,⟨(R u48 Z2047 48),Z5649,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6542,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z657,Z4243,(R Z7275 u74 74),Z657⟩,⟨(R u21 Z1484 21),Z5150,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2212,Z5842,Z2212,Z2212⟩,⟨(R u118 Z3202 118),Z6737,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z6903 u74 74),(R u65 Z118 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4797,Z7455,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5272,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z6148,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z299,Z3699,(R Z7047 u74 74),Z299⟩,⟨(R Z1195 u85 85),Z4940,(R (R Z7619 u55 55) u119 119),(R Z1195 u85 85)⟩,⟨(R u101 Z1901 101),Z5422,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2628,Z6362,Z2628,Z2628⟩⟩,⟨⟨Z531,Z3872,(R Z7181 u74 74),Z531⟩,⟨Z1360,Z5076,(R (R Z7819 u55 55) u119 119),Z1360⟩,⟨(R Z2105 u9 9),Z5693,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u115 Z3042 115),(R (R Z6587 u55 55) u119 119),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z693,Z4403,(R (R Z7303 u55 55) u119 119),Z693⟩,⟨(R u32 Z1520 32),Z5177,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z5951,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6762 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z173,Z3517,Z6937,Z173⟩,⟨Z1005,Z4847,Z7490,Z1005⟩,⟨(R (R Z1761 u97 97) u114 114),Z5332,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2408 48),(R Z6194 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z343,Z3738,Z7075,Z343⟩,⟨(R u96 Z1229 96),Z4994,Z7702,(R u96 Z1229 96)⟩,⟨(R u101 Z1954 101),Z5536,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2673,Z6408,Z2673,Z2673⟩⟩,⟨⟨Z559,Z3983,(R Z7208 u74 74),Z559⟩,⟨Z1401,Z5104,Z1401,Z1401⟩,⟨Z2141,Z5738,Z2141,Z2141⟩,⟨Z3103,Z6650,Z3103,Z3103⟩⟩,⟨⟨Z741,Z4551,Z7343,Z741⟩,⟨(R u96 Z1558 96),Z5200,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z5996,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,Z6799,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z191,Z3579,Z6986,Z191⟩,⟨Z1035,Z4877,(R (R Z7527 u55 55) u119 119),Z1035⟩,⟨(R Z1813 u97 97),Z5365,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2458 48),Z6252,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z372,Z3794,Z7119,Z372⟩,⟨Z1281,Z5022,Z7734,Z1281⟩,⟨(R (R Z2001 u37 37) u55 55),Z5570,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R u118 Z2878 118),Z6494,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z616,Z4123,(R Z7245 u74 74),Z616⟩,⟨(R u32 Z1431 32),Z5131,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨Z3147,Z6704,Z3147,Z3147⟩⟩,⟨⟨Z773,Z4742,(R (R Z7379 u55 55) u119 119),Z773⟩,⟨(R u96 Z1600 96),Z5229,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,Z6042,Z2308,Z2308⟩,⟨Z3378,(R (R Z6844 u55 55) u119 119),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R Z6884 u74 74),(R u65 Z28 65)⟩,⟨Z921,Z4770,Z7437,Z921⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2348,Z6110,Z2348,Z2348⟩⟩,⟨⟨Z285,Z3651,Z7026,Z285⟩,⟨(R u118 Z1137 118),Z4920,Z7588,(R u118 Z1137 118)⟩,⟨Z1857,Z5399,Z1857,Z1857⟩,⟨(R u112 Z2484 112),Z6326,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z471,Z3858,Z7160,Z471⟩,⟨Z1337,Z5063,Z7768,Z1337⟩,⟨(R u112 Z2061 112),Z5659,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3006,(R (R Z6554 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z665,Z4275,(R Z7281 u74 74),Z665⟩,⟨Z1499,Z5155,Z1499,Z1499⟩,⟨Z2218,Z5858,Z2218,Z2218⟩,⟨(R Z3233 u55 55),(R (R Z6744 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z6910 u74 74),(R u65 Z128 65)⟩,⟨(R u115 Z971 115),Z4807,Z7468,(R u115 Z971 115)⟩,⟨Z1712,Z5285,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z6162,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z310,Z3706,(R Z7052 u74 74),Z310⟩,⟨(R Z1199 u119 119),Z4950,Z7630,(R Z1199 u119 119)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5454,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2648,Z6378,Z2648,Z2648⟩⟩,⟨⟨Z539,Z3876,(R Z7186 u74 74),Z539⟩,⟨Z1375,Z5081,(R (R Z7828 u55 55) u119 119),Z1375⟩,⟨Z2110,Z5697,Z2110,Z2110⟩,⟨(R Z3048 u121 121),Z6596,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4419,Z7309,(R Z718 u74 74)⟩,⟨(R u32 Z1530 32),Z5182,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2239,Z5960,Z2239,Z2239⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6773,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z179,Z3524,Z6948,Z179⟩,⟨Z1016,Z4853,(R (R Z7497 u55 55) u119 119),Z1016⟩,⟨Z1770,Z5337,Z1770,Z1770⟩,⟨(R u112 Z2428 112),(R Z6212 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z348,Z3759,Z7084,Z348⟩,⟨(R u96 Z1238 96),Z4999,(R (R Z7714 u55 55) u119 119),(R u96 Z1238 96)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5541,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 Z2774 118),Z6422,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z563,Z4007,(R Z7213 u74 74),Z563⟩,⟨Z1408,Z5109,Z1408,Z1408⟩,⟨Z2146,Z5743,Z2146,Z2146⟩,⟨Z3108,Z6662,Z3108,Z3108⟩⟩,⟨⟨Z747,Z4627,(R (R Z7349 u55 55) u119 119),Z747⟩,⟨Z1572,Z5204,Z1572,Z1572⟩,⟨(R u112 Z2274 112),Z6008,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,Z6808,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3615,Z6994,(R u65 Z225 65)⟩,⟨Z1039,Z4887,Z7533,Z1039⟩,⟨Z1821,Z5372,Z1821,Z1821⟩,⟨(R u48 Z2466 48),Z6272,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z379,Z3826,Z7126,Z379⟩,⟨(R (R Z1302 u81 81) u121 121),Z5036,Z7739,(R (R Z1302 u81 81) u121 121)⟩,⟨(R u101 Z2014 101),Z5576,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2958,(R (R Z6518 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4159,(R Z7250 u74 74),Z622⟩,⟨(R u96 Z1445 96),Z5136,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z5776,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6712,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4746,(R (R Z7384 u55 55) u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5236,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2319 u37 37),Z6050,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3393,(R (R Z6852 u55 55) u119 119),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3447,Z6891,(R u65 Z65 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4777,Z7442,(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5263,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6115,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z290,Z3672,Z7034,Z290⟩,⟨(R Z1142 u85 85),Z4926,Z7594,(R Z1142 u85 85)⟩,⟨Z1864,Z5405,Z1864,Z1864⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6338,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3862,Z7170,(R (R Z480 u2 2) u9 9)⟩,⟨Z1348,Z5067,Z7781,Z1348⟩,⟨(R u112 Z2070 112),Z5668,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6560,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z669,Z4339,(R (R (R Z7289 u55 55) u74 74) u119 119),Z669⟩,⟨Z1511,Z5166,Z1511,Z1511⟩,⟨Z2226,Z5868,Z2226,Z2226⟩,⟨Z3249,(R Z6748 u74 74),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3498,(R Z6915 u74 74),Z158⟩,⟨(R Z983 u81 81),Z4818,(R (R Z7475 u55 55) u119 119),(R Z983 u81 81)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5299,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2390 112),(R Z6174 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3712,Z7058,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z4971,Z7691,(R u32 Z1206 32)⟩,⟨Z1924,Z5505,Z1924,Z1924⟩,⟨(R u115 Z2659 115),(R (R Z6388 u55 55) u119 119),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z545,Z3880,(R Z7196 u74 74),Z545⟩,⟨Z1381,Z5087,(R (R Z7837 u55 55) u119 119),Z1381⟩,⟨(R (R Z2130 u97 97) u121 121),Z5707,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3077,Z6631,Z3077,Z3077⟩⟩,⟨⟨(R Z723 u74 74),Z4471,Z7314,(R Z723 u74 74)⟩,⟨(R u32 Z1534 32),Z5186,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z5967,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,Z6783,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z183,Z3553,Z6956,Z183⟩,⟨Z1021,Z4862,Z7515,Z1021⟩,⟨Z1796,Z5353,Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R Z6224 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z352,Z3763,Z7089,Z352⟩,⟨(R u96 Z1245 96),Z5007,Z7720,(R u96 Z1245 96)⟩,⟨(R u118 Z1966 118),Z5547,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6434 u55 55) u119 119),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z588,Z4031,(R (R (R Z7223 u55 55) u74 74) u119 119),Z588⟩,⟨Z1412,Z5114,Z1412,Z1412⟩,⟨Z2159,Z5747,Z2159,Z2159⟩,⟨Z3115,(R (R Z6690 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z763,Z4733,Z7355,Z763⟩,⟨(R u32 Z1576 32),Z5212,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),Z6022,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,Z6833,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,Z6999,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1046 21),Z4900,Z7546,(R u21 Z1046 21)⟩,⟨Z1828,Z5377,Z1828,Z1828⟩,⟨(R u112 Z2472 112),Z6288,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z400,Z3830,(R (R Z7133 u55 55) u119 119),Z400⟩,⟨Z1307,Z5043,Z7751,Z1307⟩,⟨(R Z2028 u119 119),Z5585,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6524,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4187,(R Z7256 u74 74),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1452 96),Z5141,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z5787,Z2191,Z2191⟩,⟨(R Z3180 u54 54),Z6724,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4752,(R (R Z7394 u55 55) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5242,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u101 Z2330 101),Z6066,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3399,Z6866,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3455,(R (R Z6897 u55 55) u119 119),(R Z87 u74 74)⟩,⟨Z941,Z4789,(R (R Z7449 u55 55) u119 119),Z941⟩,⟨(R u96 Z1654 96),Z5267,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z6132,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z295,Z3683,(R Z7042 u74 74),Z295⟩,⟨Z1165,Z4933,Z7604,Z1165⟩,⟨Z1868,Z5413,Z1868,Z1868⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6346,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z512,Z3868,(R Z7175 u74 74),Z512⟩,⟨(R Z1356 u74 74),Z5071,(R (R Z7792 u55 55) u119 119),(R Z1356 u74 74)⟩,⟨(R u112 Z2076 112),Z5687,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3032,Z6578,Z3032,Z3032⟩⟩,⟨⟨Z677,Z4387,Z7296,Z677⟩,⟨(R Z1516 u85 85),Z5172,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2230,(R Z5887 u74 74),Z2230,Z2230⟩,⟨Z3260,(R Z6757 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3506,Z6926,(R (R Z162 u2 2) u3 3)⟩,⟨Z992,Z4827,(R (R Z7484 u55 55) u119 119),Z992⟩,⟨Z1753,Z5306,Z1753,Z1753⟩,⟨(R u48 Z2404 48),(R Z6182 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z333,Z3721,Z7067,Z333⟩,⟨(R u32 Z1215 32),Z4980,Z7696,(R u32 Z1215 32)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5526,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u115 Z2663 115),Z6396,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z554,Z3885,(R Z7202 u74 74),Z554⟩,⟨Z1394,Z5095,Z7842,Z1394⟩,⟨(R (R Z2135 u97 97) u121 121),Z5718,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3092,Z6642,Z3092,Z3092⟩⟩,⟨⟨Z737,Z4523,Z7322,Z737⟩,⟨(R u96 Z1548 96),Z5194,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),Z5986,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3321,Z6792,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z187,Z3560,Z6970,Z187⟩,⟨Z1028,Z4866,Z7520,Z1028⟩,⟨(R u115 Z1801 115),Z5360,(R u115 Z1801 115),(R u115 Z1801 115)⟩,⟨(R u112 Z2436 112),Z6234,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z357,Z3769,Z7100,Z357⟩,⟨(R (R Z1275 u9 9) u17 17),Z5016,(R (R Z7728 u55 55) u119 119),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1984,Z5564,Z1984,Z1984⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6440,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z601,Z4071,(R Z7239 u74 74),Z601⟩,⟨(R u32 Z1420 32),Z5122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5761,Z2167,Z2167⟩,⟨Z3125,(R (R Z6697 u55 55) u119 119),Z3125,Z3125⟩⟩,⟨⟨Z768,Z4737,Z7360,Z768⟩,⟨(R u32 Z1580 32),Z5223,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2292,(R Z6035 u74 74),Z2292,Z2292⟩,⟨Z3357,Z6838,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z263,Z3635,Z7006,Z263⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4907,(R (R Z7553 u55 55) u119 119),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1843,Z5381,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z6305,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z405,Z3847,(R (R Z7141 u55 55) u119 119),Z405⟩,⟨Z1315,Z5052,Z7756,Z1315⟩,⟨(R u48 Z2038 48),Z5602,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2991,Z6533,Z2991,Z2991⟩⟩,⟨⟨Z651,Z4223,(R Z7263 u74 74),Z651⟩,⟨Z1466,Z5145,Z1466,Z1466⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨(R u118 Z3189 118),(R Z6731 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z883,Z4758,Z7405,Z883⟩,⟨(R u32 Z1633 32),Z5251,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u101 Z2335 101),Z6080,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3420,Z6872,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z6881,(R u65 Z21 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4764,Z7422,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5256,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,Z6098,Z2340,Z2340⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3644,Z7021,(R (R Z272 u2 2) u5 5)⟩,⟨Z1107,Z4915,Z7581,Z1107⟩,⟨Z1851,Z5395,Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6314,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3855,Z7156,(R u65 Z450 65)⟩,⟨Z1327,Z5060,(R (R Z7765 u55 55) u119 119),Z1327⟩,⟨(R u48 Z2048 48),Z5653,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),Z6546,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z659,Z4259,(R Z7276 u74 74),Z659⟩,⟨Z1485,Z5151,Z1485,Z1485⟩,⟨Z2214,Z5848,Z2214,Z2214⟩,⟨Z3207,Z6738,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z6904 u74 74),(R u65 Z125 65)⟩,⟨Z967,Z4799,(R (R Z7457 u55 55) u119 119),Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5273,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2377 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z300,Z3701,(R (R (R Z7049 u55 55) u74 74) u119 119),Z300⟩,⟨(R (R Z1196 u85 85) u119 119),Z4942,(R (R Z7627 u55 55) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1906 101),Z5424,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2645,Z6366,Z2645,Z2645⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3873,(R Z7182 u74 74),(R (R Z534 u3 3) u9 9)⟩,⟨Z1369,Z5077,Z7820,Z1369⟩,⟨(R (R Z2107 u9 9) u57 57),Z5694,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u115 Z3043 115),(R (R Z6588 u55 55) u119 119),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z694,Z4407,Z7305,Z694⟩,⟨(R u32 Z1521 32),Z5178,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,Z5954,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6763 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z174,Z3519,Z6939,Z174⟩,⟨Z1008,Z4848,Z7491,Z1008⟩,⟨(R (R Z1762 u97 97) u114 114),Z5333,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2409 48),(R Z6198 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z344,Z3739,(R (R Z7078 u55 55) u119 119),Z344⟩,⟨(R u96 Z1232 96),Z4995,Z7703,(R u96 Z1232 96)⟩,⟨(R u101 Z1955 101),Z5537,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2674,Z6410,Z2674,Z2674⟩⟩,⟨⟨Z560,Z3995,(R Z7209 u74 74),Z560⟩,⟨Z1402,Z5105,Z1402,Z1402⟩,⟨Z2143,Z5739,Z2143,Z2143⟩,⟨Z3104,(R (R Z6658 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨Z742,Z4559,Z7344,Z742⟩,⟨(R u96 Z1559 96),Z5201,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z6002,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R (R Z6802 u55 55) u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z192,Z3591,(R (R Z6988 u55 55) u119 119),Z192⟩,⟨Z1036,Z4881,Z7528,Z1036⟩,⟨Z1818,Z5368,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6254,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z374,Z3799,Z7121,Z374⟩,⟨Z1283,Z5029,Z7735,Z1283⟩,⟨(R (R Z2003 u37 37) u55 55),Z5573,(R (R Z2003 u37 37) u55 55),(R (R Z2003 u37 37) u55 55)⟩,⟨(R u118 Z2879 118),Z6498,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4135,(R Z7246 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1432 32),Z5132,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z5770,Z2183,Z2183⟩,⟨(R (R Z3152 u117 117) u121 121),Z6706,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z774,Z4743,Z7380,Z774⟩,⟨(R u96 Z1601 96),Z5230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6044,Z2314,Z2314⟩,⟨Z3384,Z6846,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3441,Z6885,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z923,Z4773,Z7438,Z923⟩,⟨(R u96 Z1647 96),Z5260,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z6112,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z286,Z3654,(R (R Z7031 u55 55) u119 119),Z286⟩,⟨(R u118 Z1139 118),Z4921,Z7590,(R u118 Z1139 118)⟩,⟨Z1858,Z5401,Z1858,Z1858⟩,⟨(R u112 Z2485 112),Z6328,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z472,Z3859,(R (R Z7167 u55 55) u119 119),Z472⟩,⟨Z1338,Z5064,Z7776,Z1338⟩,⟨(R u112 Z2064 112),Z5660,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R (R Z6555 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z666,Z4299,(R Z7282 u74 74),Z666⟩,⟨Z1502,Z5156,Z1502,Z1502⟩,⟨Z2219,Z5859,Z2219,Z2219⟩,⟨Z3234,Z6745,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R Z6911 u74 74),(R u65 Z129 65)⟩,⟨(R u115 Z972 115),Z4814,(R (R Z7470 u55 55) u119 119),(R u115 Z972 115)⟩,⟨Z1723,Z5292,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z6166,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z320,Z3707,Z7054,Z320⟩,⟨(R (R Z1200 u85 85) u119 119),Z4952,Z7632,(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z5459,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6379,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z541,Z3877,(R Z7191 u74 74),Z541⟩,⟨Z1376,Z5082,(R (R Z7829 u55 55) u119 119),Z1376⟩,⟨Z2113,Z5702,Z2113,Z2113⟩,⟨Z3052,Z6598,Z3052,Z3052⟩⟩,⟨⟨(R Z719 u74 74),Z4427,Z7310,(R Z719 u74 74)⟩,⟨(R u32 Z1531 32),Z5183,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2240,(R Z5962 u74 74),Z2240,Z2240⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6775 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z180,Z3525,Z6950,Z180⟩,⟨Z1017,Z4854,Z7499,Z1017⟩,⟨(R (R Z1788 u3 3) u51 51),Z5338,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z349,Z3760,Z7085,Z349⟩,⟨(R u96 Z1241 96),Z5000,Z7715,(R u96 Z1241 96)⟩,⟨(R u101 Z1959 101),Z5543,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u118 Z2775 118),Z6426,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z564,Z4011,(R Z7217 u74 74),Z564⟩,⟨Z1409,Z5110,Z1409,Z1409⟩,⟨Z2151,Z5744,Z2151,Z2151⟩,⟨Z3109,Z6666,Z3109,Z3109⟩⟩,⟨⟨Z748,Z4639,Z7350,Z748⟩,⟨(R u32 Z1573 32),Z5206,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),(R (R Z6014 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,Z6811,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3616,Z6995,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1040,Z4888,(R (R Z7535 u55 55) u119 119),Z1040⟩,⟨Z1822,Z5374,Z1822,Z1822⟩,⟨(R u48 Z2468 48),(R (R Z6278 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z380,Z3827,Z7128,Z380⟩,⟨(R (R Z1304 u81 81) u121 121),Z5038,Z7740,(R (R Z1304 u81 81) u121 121)⟩,⟨(R u101 Z2016 101),Z5581,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2959,(R (R Z6519 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4167,(R Z7251 u74 74),Z628⟩,⟨(R u96 Z1446 96),Z5137,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z5777,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6713,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4747,Z7386,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5237,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2326 101),Z6058,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3394,Z6853,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3451,Z6892,(R u65 Z67 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4778,Z7444,(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1651 96),Z5264,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z6118,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z291,Z3675,Z7035,Z291⟩,⟨Z1148,Z4927,Z7595,Z1148⟩,⟨Z1865,Z5406,Z1865,Z1865⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6340,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3863,Z7171,(R (R Z481 u2 2) u9 9)⟩,⟨Z1351,Z5068,(R (R Z7783 u55 55) u119 119),Z1351⟩,⟨(R u112 Z2071 112),Z5669,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6566,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z670,Z4375,(R Z7290 u74 74),Z670⟩,⟨(R Z1513 u85 85),Z5167,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2227,Z5870,Z2227,Z2227⟩,⟨Z3250,(R Z6750 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z159,Z3500,Z6919,Z159⟩,⟨Z989,Z4819,Z7476,Z989⟩,⟨(R (R Z1737 u2 2) u50 50),Z5303,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2401,(R Z6176 u74 74),Z2401,Z2401⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3715,Z7059,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z4973,(R (R Z7693 u55 55) u119 119),(R u32 Z1209 32)⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨(R u115 Z2660 115),Z6390,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z548,Z3881,(R (R (R Z7198 u55 55) u74 74) u119 119),Z548⟩,⟨Z1385,Z5088,(R (R Z7838 u55 55) u119 119),Z1385⟩,⟨(R Z2131 u97 97),Z5712,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3078,(R (R Z6638 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z724,Z4511,(R (R Z7316 u55 55) u119 119),Z724⟩,⟨(R u32 Z1535 32),Z5188,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z5970,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3318,Z6784,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z184,Z3555,Z6960,Z184⟩,⟨Z1023,Z4863,Z7516,Z1023⟩,⟨(R u115 Z1797 115),Z5356,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2433 112),(R Z6226 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z353,Z3764,(R (R Z7091 u55 55) u119 119),Z353⟩,⟨(R u96 Z1247 96),Z5013,Z7721,(R u96 Z1247 96)⟩,⟨(R u118 Z1967 118),Z5548,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6435 u55 55) u119 119),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z590,Z4051,(R Z7224 u74 74),Z590⟩,⟨(R u32 Z1414 32),Z5116,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,Z5749,Z2162,Z2162⟩,⟨Z3119,(R (R Z6692 u55 55) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z764,Z4734,Z7356,Z764⟩,⟨(R u32 Z1577 32),Z5213,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),Z6026,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R (R Z6835 u55 55) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z247,Z3620,Z7000,Z247⟩,⟨(R u21 Z1051 21),Z4904,(R (R Z7548 u55 55) u119 119),(R u21 Z1051 21)⟩,⟨Z1832,Z5378,Z1832,Z1832⟩,⟨(R u112 Z2473 112),Z6290,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z401,Z3831,Z7134,Z401⟩,⟨Z1309,Z5045,Z7752,Z1309⟩,⟨Z2030,Z5592,Z2030,Z2030⟩,⟨Z2984,Z6528,Z2984,Z2984⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4199,(R Z7258 u74 74),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5142,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z5819,Z2197,Z2197⟩,⟨Z3181,Z6725,Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4753,Z7395,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5247,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2331,Z6074,Z2331,Z2331⟩,⟨Z3412,Z6867,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3456,Z6898,(R u65 Z115 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4791,Z7450,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5269,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z6134,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z296,Z3684,(R Z7043 u74 74),Z296⟩,⟨(R Z1173 u55 55),Z4935,(R (R Z7614 u55 55) u119 119),(R Z1173 u55 55)⟩,⟨Z1869,Z5414,Z1869,Z1869⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6348,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z518,Z3869,(R Z7177 u74 74),Z518⟩,⟨(R Z1357 u74 74),Z5072,(R (R Z7793 u55 55) u119 119),(R Z1357 u74 74)⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R u115 Z3033 115),Z6580,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z678,Z4391,Z7297,Z678⟩,⟨(R Z1517 u85 85),Z5173,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2231,Z5895,Z2231,Z2231⟩,⟨(R Z3261 u119 119),(R Z6758 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3510,(R (R Z6928 u55 55) u119 119),(R (R Z163 u2 2) u3 3)⟩,⟨Z993,Z4828,(R (R Z7485 u55 55) u119 119),Z993⟩,⟨Z1756,Z5309,Z1756,Z1756⟩,⟨(R u48 Z2405 48),(R Z6184 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z334,Z3722,Z7069,Z334⟩,⟨(R u32 Z1218 32),Z4981,Z7698,(R u32 Z1218 32)⟩,⟨(R Z1950 u54 54),Z5529,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u115 Z2664 115),Z6398,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z555,Z3886,(R Z7204 u74 74),Z555⟩,⟨Z1397,Z5096,(R (R Z7849 u55 55) u119 119),Z1397⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z3099,Z6644,Z3099,Z3099⟩⟩,⟨⟨Z738,Z4531,Z7325,Z738⟩,⟨(R u96 Z1549 96),Z5196,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),Z5990,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,Z6795,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z188,Z3561,Z6982,Z188⟩,⟨Z1029,Z4868,Z7522,Z1029⟩,⟨(R u115 Z1808 115),Z5361,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2437 112),Z6238,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z359,Z3771,(R (R Z7103 u55 55) u119 119),Z359⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5017,(R (R Z7729 u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1995,Z5566,Z1995,Z1995⟩,⟨(R (R Z2864 u54 54) u55 55),Z6442,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z612 u74 74),Z4079,(R Z7241 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1425 32),Z5126,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5764,Z2168,Z2168⟩,⟨(R Z3130 u57 57),(R (R Z6698 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z770,Z4739,Z7361,Z770⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,(R Z6036 u74 74),Z2295,Z2295⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3637,Z7008,Z267⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4909,Z7556,(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1845,Z5390,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z6306,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3848,Z7144,(R u65 Z443 65)⟩,⟨Z1316,Z5053,Z7757,Z1316⟩,⟨(R u48 Z2039 48),Z5603,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6534,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z652,Z4231,(R Z7264 u74 74),Z652⟩,⟨Z1478,Z5146,Z1478,Z1478⟩,⟨Z2205,Z5839,Z2205,Z2205⟩,⟨Z3190,Z6732,Z3190,Z3190⟩⟩,⟨⟨Z894,Z4760,(R (R Z7407 u55 55) u119 119),Z894⟩,⟨(R u32 Z1636 32),Z5252,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u101 Z2336 101),(R (R Z6086 u55 55) u119 119),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3424,Z6873,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40242 ok40242)
