import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s23450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896044219945569435678) (lf 57349) (lf 57349)) (node (lf 32439284441139) (lf 7453124191697502322696) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 130855172161606) (lf 8120901717) (lf 8120901717)) (lf 3162371)) (node (node (lf 96216999387275) (lf 9150548926545760272430) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685107381) (lf 9224479997138087886856) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3359031)) (node (node (lf 14429708435) (lf 88520619204628) (lf 14429708435) (lf 14429708435)) (node (lf 127008023109831) (lf 91268994875406) (lf 127008023109831) (lf 127008023109831)) (lf 140203907735783) (lf 3277179)) (node (node (lf 127005338443943) (lf 141303619682354) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 137448886583316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372063017957162926262) (lf 7822131141761518780444))) (node (node (node (lf 13745036271621) (lf 9298140884738121613342) (lf 13745036271621) (lf 13745036271621)) (node (lf 1499191) (lf 9224038644374604775432) (lf 1499191) (lf 1499191)) (node (lf 6241869907) (lf 14093746258) (lf 6241869907) (lf 6241869907)) (lf 3383707)) (node (node (lf 44531361898509) (lf 9371927874227233570870) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341879) (lf 9076464693983683182604) (lf 8523341879) (lf 8523341879)) (lf 1827037) (lf 3424585)) (node (node (lf 6107160595) (lf 1157533965281181708) (lf 6107160595) (lf 6107160595)) (node (lf 181425459003467) (lf 9076707889463073259534) (lf 181425459003467) (lf 181425459003467)) (lf 13577380161132323012656) (lf 7822122127965194256400)) (node (node (lf 12416524425) (lf 141300801044554) (lf 12416524425) (lf 12416524425)) (node (lf 16174948553) (lf 11140956198) (lf 16174948553) (lf 16174948553)) (lf 1702428837122097210) (lf 9371729701549977747484))) (node (node (node (lf 1155085) (lf 7527109346167288709164) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 1125974681821003784) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 135256305746036) (lf 138003407855819) (lf 138003407855819)) (lf 3473689)) (node (node (lf 5570207763) (lf 8855419042361449857082) (lf 5570207763) (lf 5570207763)) (node (lf 96718788214909369626001440) (lf 7748524300655548481548) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990891) (lf 3391829)) (node (node (lf 990895282853224588) (lf 141296774512654) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551710733) (lf 9224443971639603740686) (lf 59928551710733) (lf 59928551710733)) (lf 139104664576181) (lf 7600959357463881646096)) (node (node (lf 4228243495) (lf 16375881844) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 13556596786) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727732084797) (lf 9371783744745506291740))) (node (node (node (lf 112711552868493) (lf 6863008546213539004462) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873651) (lf 115457848393736) (lf 8254873651) (lf 8254873651)) (lf 16980353243) (lf 3457321)) (node (node (lf 86321931657363) (lf 8855401038958056620110) (lf 86321931657363) (lf 86321931657363)) (node (lf 9445588753034933305504) (lf 130851279847436) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 7584194605) (lf 3482023)) (node (node (lf 1319071) (lf 141298384650278) (lf 1319071) (lf 1319071)) (node (lf 131405666967755) (lf 8781541973183208931348) (lf 131405666967755) (lf 131405666967755)) (lf 1684415537923153974) (lf 7600842268271616311320)) (node (node (lf 3288719405) (lf 1157562559697469558) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415315) (lf 130849266565170) (lf 135804250415315) (lf 135804250415315)) (lf 140204578889967) (lf 7527046288075924013086)))) (node (node (node (node (lf 1196170) (lf 9297996769550045495326) (lf 1196170) (lf 1196170)) (node (lf 1378133375436873746) (lf 8781289765007005958152) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8120901657) (lf 115462277578826) (lf 8120901657) (lf 8120901657)) (lf 3252619)) (node (node (lf 96217938911371) (lf 9298239972726016966702) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058205) (lf 7748272099076415275020) (lf 12685058205) (lf 12685058205)) (lf 14967038159) (lf 3375425)) (node (node (lf 117658348617874) (lf 725157614459142152) (lf 117658348617874) (lf 117658348617874)) (node (lf 126458200178887) (lf 9529868302) (lf 126458200178887) (lf 126458200178887)) (lf 140203773485231) (lf 3506557)) (node (node (lf 126455515512999) (lf 13288874054) (lf 126455515512999) (lf 126455515512999)) (node (lf 5436465169) (lf 891803990382493734) (lf 5436465169) (lf 5436465169)) (lf 13872528070710125068344) (lf 9150296715071022415900))) (node (node (node (lf 79791760605864921497911300) (lf 7822230227550390878248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544570728486) (lf 91268592222216) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 6376087627) (lf 137453047332946) (lf 6376087627) (lf 6376087627)) (lf 3293453)) (node (node (lf 82209907429036952849072136) (lf 8043699252721969889338) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 91268860657676) (lf 12819325103) (lf 12819325103)) (lf 1826977) (lf 3195211)) (node (node (lf 1270064576834289682) (lf 141296640294924) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 113813212455051) (lf 8781596013080202592270) (lf 113813212455051) (lf 113813212455051)) (lf 16577896691) (lf 7379409277394614468624)) (node (node (lf 19998818348) (lf 1157562556744679498) (lf 19998818348) (lf 19998818348)) (node (lf 1522266157712302098) (lf 137450094542886) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 139105067163867) (lf 8043591149838238384156))) (node (node (node (lf 42333143932933) (lf 9297996777246626889772) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711622839) (lf 891787500258377736) (lf 16711622839) (lf 16711622839)) (lf 1126021967399051466) (lf 3277083)) (node (node (lf 1220755) (lf 9298239979323086733370) (lf 1220755) (lf 1220755)) (node (lf 1564833) (lf 9224263826554996965388) (lf 1564833) (lf 1564833)) (lf 16040911047) (lf 3440993)) (node (node (lf 6375596047) (lf 1157562552718147598) (lf 6375596047) (lf 6375596047)) (node (lf 13758980237) (lf 91269397528596) (lf 13758980237) (lf 13758980237)) (lf 136905641074869) (lf 5829873772398985314328)) (node (node (lf 61026049777679) (lf 16778535034) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804051) (lf 1107996566926999602) (lf 14832804051) (lf 14832804051)) (lf 139105067245789) (lf 8855364982673246896156))) (node (node (node (lf 918828891648401546) (lf 7600896323561772761134) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705696443) (lf 9076743914961557405704) (lf 137451705696443) (lf 137451705696443)) (lf 14832803997) (lf 3260715)) (node (node (lf 810733705035423890) (lf 9298239990318203011150) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1736904) (lf 1071933684510982156) (lf 1736904) (lf 1736904)) (lf 8389501005) (lf 3252619)) (node (node (lf 12148121769) (lf 1157540564095877158) (lf 12148121769) (lf 12148121769)) (node (lf 122609439695047) (lf 111060607123476) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672183) (lf 8043618169236979400728)) (node (node (lf 3288670225) (lf 7305541231908302716936) (lf 3288670225) (lf 3288670225)) (node (lf 135804653068499) (lf 1126030756914511922) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230) (lf 8043564129339985739806)))) (node (node (node (node (lf 1006706695) (lf 9298077834343338311710) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950966136882) (lf 666607514997129224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14564384921) (lf 13556875338) (lf 14564384921) (lf 14564384921)) (lf 3318163)) (node (node (lf 783713206245908618) (lf 8043618184630142189620) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091037) (lf 6124985642184786214924) (lf 16980091037) (lf 16980091037)) (lf 14966972575) (lf 3506497)) (node (node (lf 10330573028833030774804) (lf 10805641224) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 14564270279) (lf 7453376396575170412558) (lf 14564270279) (lf 14564270279)) (lf 140203773255855) (lf 3408255)) (node (node (lf 10920724719606218145800) (lf 1157555959406379078) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965201) (lf 1107976775717503014) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812229816) (lf 6862945485923151052828))) (node (node (node (lf 109961364504713) (lf 9372026945722454507560) (lf 109961364504713) (lf 109961364504713)) (node (lf 16577388711) (lf 891787497708077064) (lf 16577388711) (lf 16577388711)) (node (lf 8255135827) (lf 9224444009022999085138) (lf 8255135827) (lf 8255135827)) (lf 3408145)) (node (node (lf 114908697059469) (lf 8855364999165921312826) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292319) (lf 945832893065084940) (lf 12819292319) (lf 12819292319)) (lf 1810593) (lf 3342667)) (node (node (lf 6241361941) (lf 1157560353560641548) (lf 6241361941) (lf 6241361941)) (node (lf 120410416439435) (lf 9530343438) (lf 120410416439435) (lf 120410416439435)) (lf 16577880275) (lf 9371720687753653223440)) (node (node (lf 4094009357) (lf 1071972170840522834) (lf 4094009357) (lf 4094009357)) (node (lf 1089990970954121427) (lf 9076870032243798425638) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9372081034555501134042) (lf 7527109337371195686940))) (node (node (node (lf 9887797121270329483268) (lf 8855355984270085161004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416524441) (lf 9224263824355973709832) (lf 12416524441) (lf 12416524441)) (lf 8389369947) (lf 3408159)) (node (node (lf 29139004497941) (lf 9372026963314640552008) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548449) (lf 9076707888363561631756) (lf 1548449) (lf 1548449)) (lf 15503777959) (lf 3539297)) (node (node (lf 14966579343) (lf 945844442366623764) (lf 14966579343) (lf 14966579343)) (node (lf 990906280989769868) (lf 909808493555761172) (lf 990906280989769868) (lf 990906280989769868)) (lf 1117027414004367540) (lf 7822122132363240767512)) (node (node (lf 131404458746023) (lf 141303753916524) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564368533) (lf 1071972167417741362) (lf 14564368533) (lf 14564368533)) (lf 1153060609204125884) (lf 9298140883638609985564))) (node (node (node (lf 17043571204103) (lf 9371783754641110941742) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094124085) (lf 134149546344456) (lf 4094124085) (lf 4094124085)) (lf 6376087639) (lf 3506477)) (node (node (lf 954862087519273109) (lf 9298140915524447191126) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 47834057990151) (lf 9224479999337111142412) (lf 47834057990151) (lf 47834057990151)) (lf 1957999) (lf 3424633)) (node (node (lf 1474732) (lf 1157555957258895398) (lf 1474732) (lf 1474732)) (node (lf 122609439694991) (lf 115458653700116) (lf 122609439694991) (lf 122609439694991)) (lf 140204310421687) (lf 6346391615862070296604)) (node (node (lf 11879702697) (lf 630578721870413832) (lf 11879702697) (lf 11879702697)) (node (lf 16577650899) (lf 8781560015069509140550) (lf 16577650899) (lf 16577650899)) (lf 1056895) (lf 8043591150937750011934)))) (node (node (node (node (lf 4764852231) (lf 8043735266125826129950) (lf 4764852231) (lf 4764852231)) (node (lf 12685058197) (lf 81372987424776) (lf 12685058197) (lf 12685058197)) (node (lf 16711885001) (lf 137452510462026) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 927837191354310794) (lf 9297996782744185028662) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341791) (lf 7748299120674179547148) (lf 4228341791) (lf 4228341791)) (lf 761945) (lf 3227975)) (node (node (lf 7969822190145161560200) (lf 1107974028146950152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 972891882211819656) (lf 111060204470286) (lf 972891882211819656) (lf 972891882211819656)) (lf 9372026984762365821102) (lf 7895891089861657165840)) (node (node (lf 11342766217) (lf 1157562556476244038) (lf 11342766217) (lf 11342766217)) (node (lf 14027448465) (lf 891803992932794406) (lf 14027448465) (lf 14027448465)) (lf 69827377979483) (lf 9371720694350722990108))) (node (node (node (lf 9597722763) (lf 8855220876281263800364) (lf 9597722763) (lf 9597722763)) (node (lf 3825639449) (lf 74774038855688) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 16509747308) (lf 138003542139083) (lf 138003542139083)) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 8043744288718243676218) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325151) (lf 1098955282677383180) (lf 17114325151) (lf 17114325151)) (lf 1712289) (lf 3227987)) (node (node (lf 121508719730837) (lf 1157536164438687758) (lf 121508719730837) (lf 121508719730837)) (node (lf 1053955576194228362) (lf 137448483930126) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 8389599349) (lf 8855220860888101011472)) (node (node (lf 12684992653) (lf 1157562557281550418) (lf 12684992653) (lf 12684992653)) (node (lf 1089990970954113170) (lf 108858899480626) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 9298289549712696230074) (lf 8043618171436002656284))) (node (node (node (lf 95118293049483) (lf 9298140892434703007788) (lf 95118293049483) (lf 95118293049483)) (node (lf 8254890043) (lf 8781559980984648679432) (lf 8254890043) (lf 8254890043)) (lf 8389369933) (lf 3260711)) (node (node (lf 46731190509573) (lf 8855419052257054507084) (lf 46731190509573) (lf 46731190509573)) (node (lf 2105529) (lf 9002956940865608237068) (lf 2105529) (lf 2105529)) (lf 16846250187) (lf 3342703)) (node (node (lf 270367) (lf 141297177165844) (lf 270367) (lf 270367)) (node (lf 43435743043599) (lf 1125981278890770452) (lf 43435743043599) (lf 43435743043599)) (lf 69827109511255) (lf 7822131139562495524888)) (node (node (lf 1071953480082833550) (lf 1157560360137310318) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002018649834406036) (lf 15972810802) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69827243663423) (lf 7895963155152276619294))) (node (node (node (lf 43433863667727) (lf 8043708253324154880046) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 1107960283043561480) (lf 8389107765) (lf 8389107765)) (lf 8523604055) (lf 3309875)) (node (node (lf 12282224793) (lf 9372026973210245202010) (lf 12282224793) (lf 12282224793)) (node (lf 1468220762757849094) (lf 666610817424326670) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 69826438094895) (lf 3539321)) (node (node (lf 1324083581899038726) (lf 141300800766002) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 131405532684431) (lf 9932996628) (lf 131405532684431) (lf 131405532684431)) (lf 135805189939383) (lf 6862900449926877265948)) (node (node (lf 11879686289) (lf 5460875831733246869512) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 8781596043866528170054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599) (lf 7379535385880762466334))))) (node (node (node (node (node (lf 155653) (lf 8043618172535514284062) (lf 155653) (lf 155653)) (node (lf 1378133375436881971) (lf 7748272096877392019464) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973385241) (lf 134153707094086) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 113809185431691) (lf 9371909855430677545006) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107373) (lf 5460875833932270125068) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3506487)) (node (node (lf 14429905043) (lf 17247862817) (lf 14429905043) (lf 14429905043)) (node (lf 117661570236615) (lf 891790796242960398) (lf 117661570236615) (lf 117661570236615)) (lf 140203907735759) (lf 3342715)) (node (node (lf 127005875314855) (lf 141303753916466) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 9076870022348193775636) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372058511608756486326) (lf 7895918118056491204636))) (node (node (node (lf 22541666230281) (lf 9371927861033094037534) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339772796967) (lf 747672308289945608) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869899) (lf 130855977467986) (lf 6241869899) (lf 6241869899)) (lf 3211529)) (node (node (lf 26939175854089) (lf 9372026953419035902006) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228243487) (lf 9224038646573628030988) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 3457353)) (node (node (lf 6107389983) (lf 945844441829752844) (lf 6107389983) (lf 6107389983)) (node (lf 181425459019851) (lf 9224281842053018107918) (lf 181425459019851) (lf 181425459019851)) (lf 13577380161132188794928) (lf 8043483056850111528976)) (node (node (lf 828759099802173576) (lf 1157555959674814538) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399313) (lf 130853024677926) (lf 14027399313) (lf 14027399313)) (lf 1702429936633724986) (lf 6862999529118679597084))) (node (node (node (lf 24740957921293) (lf 7600896322462261133356) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 7453376393276635529224) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 137455329034356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 417811) (lf 9150566947541339553850) (lf 417811) (lf 417811)) (node (lf 1564861) (lf 108861046964236) (lf 1564861) (lf 1564861)) (lf 16242262246) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 1157555955648282638) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12249124504285802504204) (lf 747678905359712276) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 134706483601589) (lf 8043699229632225706000)) (node (node (lf 3154436111) (lf 17248977012) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262711230484) (lf 111057922768946) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 114852675792889672658288700) (lf 8043699236229295472668))) (node (node (node (lf 112711552966797) (lf 7896026214343152943150) (lf 112711552966797) (lf 112711552966797)) (node (lf 1007675) (lf 945830695786921992) (lf 1007675) (lf 1007675)) (lf 14832853149) (lf 3522857)) (node (node (lf 117110136283283) (lf 9371909873022863589454) (lf 117110136283283) (lf 117110136283283)) (node (lf 14295867593) (lf 134149814779916) (lf 14295867593) (lf 14295867593)) (lf 68727060930637) (lf 3506545)) (node (node (lf 1319069) (lf 1157533967026012198) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 9076689878363098628116) (lf 114912858300559) (lf 114912858300559)) (lf 1684415537855774774) (lf 8043591147639215128600)) (node (node (lf 3288703017) (lf 5239505895649074839560) (lf 3288703017) (lf 3288703017)) (node (lf 14564384979) (lf 135247849947186) (lf 14564384979) (lf 14564384979)) (lf 140204578824415) (lf 8043555122140730982430)))) (node (node (node (node (lf 872488965) (lf 9371783745845017919518) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 9076437670186895654920) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 8781596046065551425610) (lf 14564384981) (lf 14564384981)) (lf 3260675)) (node (node (lf 113810124955787) (lf 9372026949020989390894) (lf 113810124955787) (lf 113810124955787)) (node (lf 16980091061) (lf 78074720927756) (lf 16980091061) (lf 16980091061)) (lf 17114587351) (lf 3408193)) (node (node (lf 117659959230610) (lf 725160912994074632) (lf 117659959230610) (lf 117659959230610)) (node (lf 1646665) (lf 78072573739022) (lf 1646665) (lf 1646665)) (lf 140203773452495) (lf 3539325)) (node (node (lf 126456052383911) (lf 13288611910) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436448785) (lf 945847186716246054) (lf 5436448785) (lf 5436448785)) (lf 136905775554745) (lf 9297870667660967264284))) (node (node (node (lf 110512261177481) (lf 9371765736944066543656) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639143) (lf 747672312182259720) (lf 12416639143) (lf 12416639143)) (node (lf 8255168603) (lf 1071972167417954386) (lf 8255168603) (lf 8255168603)) (lf 3326221)) (node (node (lf 82209907429036952849055752) (lf 8855355991966666555450) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 9076545758776975998988) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 3244363)) (node (node (lf 1286173) (lf 1157555955514064908) (lf 1286173) (lf 1286173)) (node (lf 129207314784459) (lf 9002956941965119864846) (lf 129207314784459) (lf 129207314784459)) (lf 16846332147) (lf 8043492064049366286352)) (node (node (lf 19998916652) (lf 14094180434) (lf 19998916652) (lf 19998916652)) (node (lf 1522266157846519826) (lf 1071947978162143270) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 140204578857179) (lf 9371756723147742019612))) (node (node (node (lf 42334217805837) (lf 9371783753541599313964) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 8781541966586139164680) (lf 12416622761) (lf 12416622761)) (lf 1126020867820241098) (lf 3293467)) (node (node (lf 14161191059) (lf 9372026955618059157562) (lf 14161191059) (lf 14161191059)) (node (lf 2105535) (lf 7748542315054057996300) (lf 2105535) (lf 2105535)) (lf 16040911015) (lf 3473761)) (node (node (lf 6375858207) (lf 747686058761961492) (lf 6375858207) (lf 6375858207)) (node (lf 121509793849485) (lf 747678909252026388) (lf 121509793849485) (lf 121509793849485)) (lf 139104664330421) (lf 6641530511643681980440)) (node (node (lf 97318524477583) (lf 17249026170) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443416787) (lf 1126010965704917042) (lf 16443416787) (lf 16443416787)) (lf 139105067245757) (lf 8043735265026314502172))) (node (node (node (lf 918828892453707914) (lf 8043618181331607306286) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 137451705696443) (lf 9224317867551502254088) (lf 137451705696443) (lf 137451705696443)) (lf 16980353229) (lf 3309867)) (node (node (lf 954848893111279762) (lf 9372026966613175435342) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1736908) (lf 1125976880844734476) (lf 1736908) (lf 1736908)) (lf 8389500973) (lf 3309943)) (node (node (lf 12081004712) (lf 11141390374) (lf 12081004712) (lf 12081004712)) (node (lf 131405532717255) (lf 8781559987581718446100) (lf 131405532717255) (lf 131405532717255)) (lf 136905775440087) (lf 7896134288639582126104)) (node (node (lf 7583703081) (lf 7453115184498247565320) (lf 7583703081) (lf 7583703081)) (node (lf 14967038163) (lf 1126035154961088562) (lf 14967038163) (lf 14967038163)) (lf 9445881521099197104318) (lf 8855220868584682405918)))) (node (node (node (node (lf 2617319431) (lf 8043708244528061857822) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950966136852) (lf 7305577260705321746440) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564368585) (lf 130855440597066) (lf 14564368585) (lf 14564368585)) (lf 3326211)) (node (node (lf 927828394321764490) (lf 9372026952319524274228) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9298010295745849426076) (lf 666609714020384780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 17114587295) (lf 3522881)) (node (node (lf 10330573028833030774792) (lf 17248092168) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 13490512009) (lf 7748524301755060109326) (lf 13490512009) (lf 13490512009)) (lf 9372026984762366017742) (lf 3506559)) (node (node (lf 1333096279248805896) (lf 1098987171535028294) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 14027448525) (lf 1125991174495420454) (lf 14027448525) (lf 14027448525)) (lf 1153058410315055288) (lf 6862963500321660567580))) (node (node (node (lf 109962438246537) (lf 6862972516317008347180) (lf 109962438246537) (lf 109962438246537)) (node (lf 1107989974287311014) (lf 909801896485994504) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8255135819) (lf 9224471030620763357266) (lf 8255135819) (lf 8255135819)) (lf 3440913)) (node (node (lf 7674566190327676371080) (lf 9298086856935755857978) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 17114325175) (lf 9395650572) (lf 17114325175) (lf 17114325175)) (lf 2105561) (lf 3391821)) (node (node (lf 4093878285) (lf 1157562552583929868) (lf 4093878285) (lf 4093878285)) (node (lf 129206509461643) (lf 130851414065166) (lf 129206509461643) (lf 129206509461643)) (lf 16846315731) (lf 6862972500923845558288)) (node (node (lf 7315234829) (lf 1157555960211685458) (lf 7315234829) (lf 7315234829)) (node (lf 981902380739747986) (lf 909835981346619442) (lf 981902380739747986) (lf 981902380739747986)) (lf 9372081034555501134010) (lf 7600896313666168111132))) (node (node (node (lf 9887797121271134789636) (lf 8855364991469339918380) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711622825) (lf 7748542312855034740744) (lf 16711622825) (lf 16711622825)) (lf 6241869853) (lf 3490079)) (node (node (lf 46731190542357) (lf 8043708269816829296716) (lf 46731190542357) (lf 46731190542357)) (node (lf 2105533) (lf 9224281840953506480140) (lf 2105533) (lf 2105533)) (lf 1108016365720617126) (lf 3211631)) (node (node (lf 14966841503) (lf 10805739540) (lf 14966841503) (lf 14966841503)) (node (lf 1695823) (lf 945837291111596052) (lf 1695823) (lf 1695823)) (lf 1135041812513849524) (lf 8043483061248158040088)) (node (node (lf 131403384938639) (lf 137449758998636) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 1108000964973576242) (lf 16443482325) (lf 16443482325)) (lf 2089087) (lf 9371927859933582409756))) (node (node (node (lf 25840603766799) (lf 7600959373956556062766) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 135249057988616) (lf 4094124061) (lf 4094124061)) (lf 6376087631) (lf 3195187)) (node (node (lf 10671562899) (lf 9371927891819419615318) (lf 10671562899) (lf 10671562899)) (node (lf 1468220762757857351) (lf 7305577264003856629774) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69826572574799) (lf 3449251)) (node (node (lf 1368103) (lf 1157560355305472038) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 8781596016378737475604) (lf 131405532717199) (lf 131405532717199)) (lf 140204310323415) (lf 6420178592157042720796)) (node (node (lf 11879702673) (lf 8781280757807751200776) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 9076707920249398837318) (lf 135804653068487) (lf 135804653068487)) (lf 1056893) (lf 6863008537417445982238)))) (node (node (node (node (lf 4765048839) (lf 8043744273325080887326) (lf 4765048839) (lf 4765048839)) (node (lf 16443220149) (lf 666607518889443336) (lf 16443220149) (lf 16443220149)) (node (lf 14564270233) (lf 9076870052035007725642) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 1187857) (lf 9371846809433940754486) (lf 1187857) (lf 1187857)) (node (lf 8523341883) (lf 81373255860236) (lf 8523341883) (lf 8523341883)) (lf 1056857) (lf 3260743)) (node (node (lf 3959676957) (lf 1157503178955145228) (lf 3959676957) (lf 3959676957)) (node (lf 1663051) (lf 909805197302775822) (lf 1663051) (lf 1663051)) (lf 9372026984762097385646) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 945866983227408458) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432137) (lf 9224263840848648126502) (lf 14027432137) (lf 14027432137)) (lf 69827377979451) (lf 6862972507520915324956))) (node (node (node (lf 13624254603) (lf 9297942734051098345516) (lf 13624254603) (lf 13624254603)) (node (lf 8120639541) (lf 1071931485487251464) (lf 8120639541) (lf 8120639541)) (node (lf 122610245066955) (lf 16778215532) (lf 122610245066955) (lf 122610245066955)) (lf 3293461)) (node (node (lf 1204243) (lf 9150548933142830039098) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 1107962482066341900) (lf 516153) (lf 516153)) (lf 9445732885817342951584) (lf 3277139)) (node (node (lf 846764701413179532) (lf 945844441963970574) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1053962173263995018) (lf 1071934784022609934) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 68727597867093) (lf 9371765723749927010320)) (node (node (lf 103365905588364) (lf 2105452) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 1071965570347876402) (lf 1744981) (lf 1744981)) (lf 9372076526007534436538) (lf 8855274910680699322396))) (node (node (node (lf 112710479093899) (lf 9298239971626505338924) (lf 112710479093899) (lf 112710479093899)) (node (lf 8254906427) (lf 9002920909869565952008) (lf 8254906427) (lf 8254906427)) (lf 8389369885) (lf 3309863)) (node (node (lf 46732801187861) (lf 9298140910026889052236) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450145) (lf 9076743917160580661260) (lf 1450145) (lf 1450145)) (lf 137454927306954) (lf 3408241)) (node (node (lf 270365) (lf 1098966829697499156) (lf 270365) (lf 270365)) (node (lf 61028197556239) (lf 7453376399873705295892) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 7895918115857467949080)) (node (node (lf 1071961176731410574) (lf 1157562559160598638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1761367) (lf 16375513138) (lf 1761367) (lf 1761367)) (lf 115457138711704186634616894) (lf 8043537107742221467678))) (node (node (node (lf 9961593105863934074886) (lf 8855364992568851546158) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094009373) (lf 1125974681821478920) (lf 4094009373) (lf 4094009373)) (lf 6376054815) (lf 3326259)) (node (node (lf 14429708441) (lf 9372063014101892137072) (lf 14429708441) (lf 14429708441)) (node (lf 118211393167559) (lf 8781316789903305113614) (lf 118211393167559) (lf 118211393167559)) (lf 1648386740367253550) (lf 3187075)) (node (node (lf 1324087979945549830) (lf 1318962) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 131406606491791) (lf 130851816718356) (lf 131406606491791) (lf 131406606491791)) (lf 9372063017957968363734) (lf 7379409283991684235292)) (node (node (lf 16174686381) (lf 6124958618387998687240) (lf 16174686381) (lf 16174686381)) (node (lf 5973401685) (lf 9076743949046417866822) (lf 5973401685) (lf 5973401685)) (lf 2105597) (lf 7527109338470707314718))))) (node (node (node (node (node (lf 141838207991812) (lf 8855274911780210950174) (lf 141838207991812) (lf 141838207991812)) (node (lf 1378131176279400466) (lf 78074452492296) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8120901705) (lf 135253218738246) (lf 8120901705) (lf 8120901705)) (lf 3219847)) (node (node (lf 113810124972175) (lf 8855419035764380090414) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091067) (lf 639588116256112652) (lf 16980091067) (lf 16980091067)) (lf 17114587355) (lf 3522871)) (node (node (lf 14429905055) (lf 137449759055994) (lf 14429905055) (lf 14429905055)) (node (lf 126457663258823) (lf 909805195020877838) (lf 126457663258823) (lf 126457663258823)) (lf 140203907735727) (lf 3391869)) (node (node (lf 127005875364007) (lf 141304022384690) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465229) (lf 9224443974938138624020) (lf 5436465229) (lf 5436465229)) (lf 113643749955258445950812216) (lf 8043492070646436053020))) (node (node (node (lf 40133852274697) (lf 9372026940224896368670) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638307680295) (lf 7305658325498614562824) (lf 34638307680295) (lf 34638307680295)) (node (lf 8255152219) (lf 134154512400466) (lf 8255152219) (lf 8255152219)) (lf 3178765)) (node (node (lf 44531361898505) (lf 9372062982216054931510) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 747674507313201164) (lf 8523341855) (lf 8523341855)) (lf 1827025) (lf 3539273)) (node (node (lf 1270046982769180690) (lf 1157540562351046668) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 120410416455883) (lf 115458251046926) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011731607728) (lf 9371648630159615164432)) (node (node (lf 3959808045) (lf 1157559258209747018) (lf 3959808045) (lf 3959808045)) (node (lf 1728595) (lf 134151559610406) (lf 1728595) (lf 1728595)) (lf 140204713140459) (lf 7379508363183486566428))) (node (node (node (lf 42333143965709) (lf 8043618180232095678508) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 7748524298456525225992) (lf 12416639145) (lf 12416639145)) (node (lf 999920078253867210) (lf 137455463252086) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522841)) (node (node (lf 679955) (lf 9298140900131284402234) (lf 679955) (lf 679955)) (node (lf 1564857) (lf 8781541968785162420236) (lf 1564857) (lf 1564857)) (lf 958573) (lf 3375457)) (node (node (lf 1302559) (lf 1098966829294845966) (lf 1302559) (lf 1302559)) (node (lf 14027432139) (lf 7305658332095684329492) (lf 14027432139) (lf 14027432139)) (lf 139104933028053) (lf 8855364976076177129488)) (node (node (lf 7449468967) (lf 16510099574) (lf 7449468967) (lf 7449468967)) (node (lf 14564368595) (lf 1071967769371164722) (lf 14564368595) (lf 14564368595)) (lf 114852675792889672121417788) (lf 8855355975473992138780))) (node (node (node (lf 774704907479523466) (lf 9150404811357684154414) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12752224443) (lf 8781596009781667708936) (lf 12752224443) (lf 12752224443)) (lf 14832804045) (lf 3195179)) (node (node (lf 117108525703317) (lf 9298140911126400680014) (lf 117108525703317) (lf 117108525703317)) (node (lf 14228750536) (lf 135249326424076) (lf 14228750536) (lf 14228750536)) (lf 68727060930605) (lf 3539313)) (node (node (lf 1319065) (lf 1157536166049300518) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 9224263830953043476500) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672231) (lf 9371765728147973521432)) (node (node (lf 3288702993) (lf 6124949611188743929864) (lf 3288702993) (lf 3288702993)) (node (lf 14564384967) (lf 137447141638194) (lf 14564384967) (lf 14564384967)) (lf 140204578824383) (lf 7379481342685233922078)))) (node (node (node (node (lf 1409359877) (lf 7600959365160463040542) (lf 1409359877) (lf 1409359877)) (node (lf 33538661834773) (lf 9224011622776840503304) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384969) (lf 9002956974950468698186) (lf 14564384969) (lf 14564384969)) (lf 3285391)) (node (node (lf 113811198697611) (lf 9372062977818008420398) (lf 113811198697611) (lf 113811198697611)) (node (lf 12684992669) (lf 9076437672385918910476) (lf 12684992669) (lf 12684992669)) (lf 14967038111) (lf 3440961)) (node (node (lf 117659959279768) (lf 1157506477221642248) (lf 117659959279768) (lf 117659959279768)) (node (lf 1477229061658451976) (lf 1071934784022134798) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 140203773452463) (lf 3359103)) (node (node (lf 126456052433063) (lf 17248600134) (lf 126456052433063) (lf 126456052433063)) (node (lf 7583965257) (lf 11140481062) (lf 7583965257) (lf 7583965257)) (lf 1153058410315284696) (lf 9371657643955939688476))) (node (node (node (lf 110512261243017) (lf 8043618178033072422952) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292327) (lf 8781397851398063046664) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694859) (lf 1126015363751706706) (lf 67626072694859) (lf 67626072694859)) (lf 3211535)) (node (node (lf 79724190736521) (lf 9298077849736501100602) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 891789696731332620) (lf 17114325179) (lf 17114325179)) (lf 1810641) (lf 3260747)) (node (node (lf 1946329101) (lf 1098966829160628236) (lf 1946329101) (lf 1946329101)) (node (lf 120410282221707) (lf 9076743918260092289038) (lf 120410282221707) (lf 120410282221707)) (lf 16443662547) (lf 7895963147455695224848)) (node (node (lf 19998916654) (lf 17248698450) (lf 19998916654) (lf 19998916654)) (node (lf 120410953392339) (lf 1107976775717978150) (lf 120410953392339) (lf 120410953392339)) (lf 140204578791643) (lf 6863008536317934354460))) (node (node (node (lf 9887652997286160605188) (lf 7600977387255553949740) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12416622745) (lf 9002902895471056437256) (lf 12416622745) (lf 12416622745)) (lf 1126021967331868874) (lf 3391773)) (node (node (lf 1728659) (lf 9298276008120105762874) (lf 1728659) (lf 1728659)) (node (lf 1548473) (lf 111060070252556) (lf 1548473) (lf 1548473)) (lf 16577781959) (lf 3490145)) (node (node (lf 10551960982613844549646) (lf 88520618557460) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027432077) (lf 9076545763175022510100) (lf 14027432077) (lf 14027432077)) (lf 1135043461982863572) (lf 6862891440528599253016)) (node (node (lf 131403519221927) (lf 141303216980076) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916693) (lf 14093533234) (lf 14295916693) (lf 14295916693)) (lf 1153060609606975708) (lf 8855419025868775440412))) (node (node (node (lf 918828892453732493) (lf 8855274920576303972398) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16778756283) (lf 9127690248) (lf 16778756283) (lf 16778756283)) (lf 14832738461) (lf 3326251)) (node (node (lf 954862087250813074) (lf 9372081009808703979598) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630279) (lf 9076870017950147264524) (lf 1630279) (lf 1630279)) (lf 7315497005) (lf 3375481)) (node (node (lf 1409192) (lf 17248337958) (lf 1409192) (lf 1409192)) (node (lf 113813078204559) (lf 9076707892761608142868) (lf 113813078204559) (lf 113813078204559)) (lf 136905775308983) (lf 9372026936926361485336)) (node (node (lf 7583703057) (lf 7748263089678137262088) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 7748542346939895201862) (lf 135804116164807) (lf 135804116164807)) (lf 9445881518900173848766) (lf 6862999530218191224862)))) (node (node (node (node (lf 4764803079) (lf 8855364983772758523934) (lf 4764803079) (lf 4764803079)) (node (lf 12416622741) (lf 7453151213295266594824) (lf 12416622741) (lf 12416622741)) (node (lf 16711885013) (lf 134153975529546) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 927837190414786698) (lf 7896044233139708969014) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228341815) (lf 7305577262904345001996) (lf 4228341815) (lf 4228341815)) (lf 778329) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 1071945231127920648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14027399305) (lf 108861181181966) (lf 14027399305) (lf 14027399305)) (lf 9372026984762366017710) (lf 3539327)) (node (node (lf 11879653543) (lf 1157559257941311558) (lf 11879653543) (lf 11879653543)) (node (lf 14027448521) (lf 7453376409769309945894) (lf 14027448521) (lf 14027448521)) (lf 1153058410180837560) (lf 7527046286976412385308))) (node (node (node (lf 109962438312073) (lf 7600842279266732589100) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 945830694041829384) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 9224480037820018114642) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 7674638256168252850316) (lf 9371873833230728282170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819226783) (lf 76973062111244) (lf 12819226783) (lf 12819226783)) (lf 1777825) (lf 3490125)) (node (node (lf 85837127663781805736230924) (lf 1157516373229092878) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173398221003) (lf 134149948997646) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1126035163149394130) (lf 7379481334988652527632)) (node (node (lf 11068532865974057410572) (lf 1157559258746617938) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1089988771796639890) (lf 945864778902454322) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372081034555501002938) (lf 7822257242551085383708))) (node (node (node (lf 95117487743115) (lf 9371873825534146887724) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 111059801817096) (lf 1531963) (lf 1531963)) (lf 8389369941) (lf 3211559)) (node (node (lf 29138736029701) (lf 8855365009061525962828) (lf 29138736029701) (lf 29138736029701)) (node (lf 1515697) (lf 115458116829196) (lf 1515697) (lf 1515697)) (lf 16846282987) (lf 3285391)) (node (node (lf 999903581619609742) (lf 17248190484) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 61028331806795) (lf 9932521492) (lf 61028331806795) (lf 61028331806795)) (lf 1135043461982617780) (lf 6641539518842936737816)) (node (node (lf 855780697969049742) (lf 141304022384748) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832803989) (lf 1126015363751493682) (lf 14832803989) (lf 14832803989)) (lf 69827243729007) (lf 9372026939125384740892))) (node (node (node (lf 43432789811215) (lf 9298077843139431333934) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 137448081276936) (lf 8389107771) (lf 8389107771)) (lf 8523604059) (lf 3227955)) (node (node (lf 12282175635) (lf 9372026971011221946454) (lf 12282175635) (lf 12282175635)) (node (lf 1468216364308684806) (lf 7748299121773691174926) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 69826572574767) (lf 3473785)) (node (node (lf 10846928735012546469894) (lf 1125991177113255974) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 131406606491847) (lf 9076743921558627172372) (lf 131406606491847) (lf 131406606491847)) (lf 140204310323383) (lf 6641539521041959993372)) (node (node (lf 16174686383) (lf 9076428662987640897544) (lf 16174686383) (lf 16174686383)) (node (lf 14967038151) (lf 9224281872839343685702) (lf 14967038151) (lf 14967038151)) (lf 1056889) (lf 8043600158137004769310)))) (node (node (node (node (lf 1122313) (lf 8855419026968287068190) (lf 1122313) (lf 1122313)) (node (lf 16443154581) (lf 8781316786604770230280) (lf 16443154581) (lf 16443154581)) (node (lf 16711884953) (lf 9224444004624952574026) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 9346855575561) (lf 9371864823832450269238) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309039) (lf 666609717912698892) (lf 4228309039) (lf 4228309039)) (lf 729121) (lf 3293511)) (node (node (lf 6107160605) (lf 725160913262510092) (lf 6107160605) (lf 6107160605)) (node (lf 50033081294923) (lf 8781559984283183562766) (lf 50033081294923) (lf 50033081294923)) (lf 9372022478413690945710) (lf 6641530507245635469328)) (node (node (lf 101716168335497) (lf 13557309514) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948557) (lf 111061815083046) (lf 16174948557) (lf 16174948557)) (lf 68727731871803) (lf 7600842270470639566876))) (node (node (node (lf 13624270987) (lf 9371729710346070769708) (lf 13624270987) (lf 13624270987)) (node (lf 3825541145) (lf 1098953083654127624) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356819) (lf 134156391448686) (lf 138003676356819) (lf 138003676356819)) (lf 3408153)) (node (node (lf 172051) (lf 9298122885732774887482) (lf 172051) (lf 172051)) (node (lf 516145) (lf 1125976880844259340) (lf 516145) (lf 516145)) (lf 1925351) (lf 3293523)) (node (node (lf 990879889489035404) (lf 10805690382) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173398212746) (lf 1107963581578444814) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 68727597867061) (lf 7527109330774125920272)) (node (node (lf 1433647) (lf 15973228654) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1126008766681628722) (lf 48933972369429) (lf 48933972369429)) (lf 2072701) (lf 9150422815860589019164))) (node (node (node (lf 112711552835723) (lf 9372026947921477763116) (lf 112711552835723) (lf 112711552835723)) (node (lf 483379) (lf 9076707886164538376200) (lf 483379) (lf 483379)) (lf 14832853205) (lf 3326247)) (node (node (lf 46732801122309) (lf 9372026965513663807564) (lf 46732801122309) (lf 46732801122309)) (node (lf 2105521) (lf 9224317869750525509644) (lf 2105521) (lf 2105521)) (lf 8389533805) (lf 3441009)) (node (node (lf 270361) (lf 1157559254585868308) (lf 270361) (lf 270361)) (node (lf 61028197523471) (lf 7748524305053594992660) (lf 61028197523471) (lf 61028197523471)) (lf 66528440148023) (lf 8043492068447412797464)) (node (node (lf 8781505959783715618958) (lf 1108019659557224564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426781003847) (lf 16509747250) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186097745982) (lf 6420241643651337650206))) (node (node (node (lf 9961593105864873598982) (lf 9298086850338686091310) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8389107757) (lf 9076870015751124008968) (lf 8389107757) (lf 8389107757)) (lf 8523604047) (lf 3391797)) (node (node (lf 14429905049) (lf 9372081028500401651824) (lf 14429905049) (lf 14429905049)) (node (lf 127007486189767) (lf 9076464695083194810382) (lf 127007486189767) (lf 127007486189767)) (lf 1648379043718479918) (lf 3219847)) (node (node (lf 1324087980348203014) (lf 2105394) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8781650092566125297862) (lf 134150351650836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372063017957968363702) (lf 7526983236581629083676)) (node (node (lf 11879653521) (lf 639585917232857096) (lf 11879653521) (lf 11879653521)) (node (lf 8120901719) (lf 9224317901636362715206) (lf 8120901719) (lf 8120901719)) (lf 2105593) (lf 7600896314765679738910))))) (node (node (node (node (node (lf 1204363) (lf 9150422816960100646942) (lf 1204363) (lf 1204363)) (node (lf 1378133375302656018) (lf 639585921125171208) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5973286937) (lf 137452242026566) (lf 5973286937) (lf 5973286937)) (lf 3227907)) (node (node (lf 113811198713999) (lf 9371927869829187059758) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058221) (lf 7305550241306580729868) (lf 12685058221) (lf 12685058221)) (lf 14967070879) (lf 3350935)) (node (node (lf 100066162573458) (lf 1157502079175065608) (lf 100066162573458) (lf 100066162573458)) (node (lf 126458200129735) (lf 945833992576712718) (lf 126458200129735) (lf 126458200129735)) (lf 140203773485263) (lf 3416479)) (node (node (lf 100067236446375) (lf 1157536168196784198) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965263) (lf 9224480003735157653524) (lf 7583965263) (lf 7583965263)) (lf 13872528070710259286072) (lf 8855148809891132719132))) (node (node (node (lf 40134926082057) (lf 7600842277067709333544) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424633258023) (lf 7748380183268449107976) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087635) (lf 135254024044626) (lf 6376087635) (lf 6376087635)) (lf 3244301)) (node (node (lf 82209907429036952849072140) (lf 9372080996614564446262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 7305658327697637818380) (lf 12819325111) (lf 12819325111)) (lf 2105567) (lf 3162443)) (node (node (lf 1270064576834273298) (lf 17248124940) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 129206509478091) (lf 945833994321805326) (lf 129206509478091) (lf 129206509478091)) (lf 140753663295664) (lf 6862900443329807499280)) (node (node (lf 163831125229612) (lf 1157560357721391178) (lf 163831125229612) (lf 163831125229612)) (node (lf 1522263958689046546) (lf 135251071254566) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 140204713140443) (lf 7822230220953321111580))) (node (node (node (lf 42334217707533) (lf 8855274919476792344620) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 108860778528776) (lf 12416639129) (lf 12416639129)) (lf 1126021967399051474) (lf 3244315)) (node (node (lf 5570453523) (lf 9371927876426256826426) (lf 5570453523) (lf 5570453523)) (node (lf 1564849) (lf 9076689873965052117004) (lf 1564849) (lf 1564849)) (lf 16577847527) (lf 3408225)) (node (node (lf 4228112399) (lf 1157560353694859278) (lf 4228112399) (lf 4228112399)) (node (lf 14832738507) (lf 7748380189865518874644) (lf 14832738507) (lf 14832738507)) (lf 139104933028021) (lf 9372026932528314974224)) (node (node (lf 7449468943) (lf 17248993398) (lf 7449468943) (lf 7449468943)) (node (lf 134704738771155) (lf 1098989367538040882) (lf 134704738771155) (lf 134704738771155)) (lf 114852675792886373586534460) (lf 9298077833243826683932))) (node (node (node (lf 918820095555379338) (lf 7527109347266800336942) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451705696443) (lf 9002956938666584981512) (lf 137451705696443) (lf 137451705696443)) (lf 16980353237) (lf 3244331)) (node (node (lf 117110136316053) (lf 9371927887421373104206) (lf 117110136316053) (lf 117110136316053)) (node (lf 1671368) (lf 137448349712396) (lf 1671368) (lf 1671368)) (lf 62129722466349) (lf 3211639)) (node (node (lf 1319057) (lf 945847192018108454) (lf 1319057) (lf 1319057)) (node (lf 131405666967695) (lf 7748542319452104507412) (lf 131405666967695) (lf 131405666967695)) (lf 140204444672215) (lf 7822257240352062128152)) (node (node (lf 7583703085) (lf 630578717978099720) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 1108016358136594482) (lf 122609976631495) (lf 122609976631495)) (lf 140203773386943) (lf 7600842271570151194654)))) (node (node (node (node (lf 1409392645) (lf 8855355976573503766558) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 6124985639985762959368) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885015) (lf 9224317903835385970762) (lf 16711885015) (lf 16711885015)) (lf 3293443)) (node (node (lf 113811198828687) (lf 9371765743541136310324) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091053) (lf 9224011624975863758860) (lf 16980091053) (lf 16980091053)) (lf 17114587343) (lf 3473729)) (node (node (lf 117659959279762) (lf 945844441561317384) (lf 117659959279762) (lf 117659959279762)) (node (lf 14027399367) (lf 1107963581577969678) (lf 14027399367) (lf 14027399367)) (lf 131407143362735) (lf 3383707)) (node (node (lf 1384489) (lf 141300532609094) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 91266713272358) (lf 5436416017) (lf 5436416017)) (lf 1153058410315284664) (lf 6641584557038233780252))) (node (node (node (lf 92369178460297) (lf 7896134297435675148328) (lf 92369178460297) (lf 92369178460297)) (node (lf 135802505322663) (lf 9076545756577952743432) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586635) (lf 9076870056433054236754) (lf 6107586635) (lf 6107586635)) (lf 3293455)) (node (node (lf 97316511015053) (lf 8043708259921224646714) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292335) (lf 909804095509250060) (lf 12819292335) (lf 12819292335)) (lf 2105565) (lf 3293515)) (node (node (lf 4093878293) (lf 1157559254048997388) (lf 4093878293) (lf 4093878293)) (node (lf 129207314800843) (lf 9224317870850037137422) (lf 129207314800843) (lf 129207314800843)) (lf 16846348531) (lf 6862963493724590800912)) (node (node (lf 1417261) (lf 141301337915474) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 1125991174495895590) (lf 133605361361107) (lf 133605361361107)) (lf 138004481663163) (lf 9371765730346996776988))) (node (node (node (lf 9887797112474236461060) (lf 8043699245025388494892) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16711622837) (lf 9076689871766028861448) (lf 16711622837) (lf 16711622837)) (lf 6241869909) (lf 3359007)) (node (node (lf 1220629) (lf 9372080998813587701818) (lf 1220629) (lf 1220629)) (node (lf 1548465) (lf 8781559983183671934988) (lf 1548465) (lf 1548465)) (lf 16577781927) (lf 3514795)) (node (node (lf 12819095695) (lf 909815645347594260) (lf 12819095695) (lf 12819095695)) (node (lf 14832738445) (lf 9224119715764967358484) (lf 14832738445) (lf 14832738445)) (lf 1135043461982863540) (lf 7600761203478323494936)) (node (node (lf 105015105872015) (lf 141303619682412) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449557) (lf 115455969345586) (lf 16443449557) (lf 16443449557)) (lf 1153060609606779068) (lf 9150566931048665137180))) (node (node (node (lf 1171471) (lf 9297996778346138517550) (lf 1171471) (lf 1171471)) (node (lf 16778772667) (lf 130851011411976) (lf 16778772667) (lf 16778772667)) (lf 16980353181) (lf 3391789)) (node (node (lf 954862087519248530) (lf 9372026969911710318676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 47834058006599) (lf 9224443970540092112908) (lf 47834058006599) (lf 47834058006599)) (lf 68726792233005) (lf 3408249)) (node (node (lf 1474728) (lf 141298385125414) (lf 1474728) (lf 1474728)) (node (lf 131406606491851) (lf 9224281845351552991252) (lf 131406606491851) (lf 131406606491851)) (lf 140204310421719) (lf 6198817663272125448220)) (node (node (lf 11879702701) (lf 76974940848136) (lf 11879702701) (lf 11879702701)) (node (lf 14430134471) (lf 111063962566726) (lf 14430134471) (lf 14430134471)) (lf 2105473) (lf 7822230222052832739358)))) (node (node (node (node (lf 2617368583) (lf 9371873817837565493278) (lf 2617368583) (lf 2617368583)) (node (lf 16443187381) (lf 7748299118475156291592) (lf 16443187381) (lf 16443187381)) (node (lf 14564368537) (lf 135253487173706) (lf 14564368537) (lf 14564368537)) (lf 3416479)) (node (node (lf 927837191354318991) (lf 8043618185729653817398) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341807) (lf 7453151215494289850380) (lf 4228341807) (lf 4228341807)) (lf 778321) (lf 3211591)) (node (node (lf 10268876937) (lf 1098966828892192776) (lf 10268876937) (lf 10268876937)) (node (lf 14564270217) (lf 9224263827654508593166) (lf 14564270217) (lf 14564270217)) (lf 8855513644349823500462) (lf 5756068777307456864272)) (node (node (lf 12416524455) (lf 1107994368642302022) (lf 12416524455) (lf 12416524455)) (node (lf 16174948559) (lf 108862791794726) (lf 16174948559) (lf 16174948559)) (lf 2056315) (lf 8043555121041219354652))) (node (node (node (lf 900812294652559497) (lf 8043564137036567134252) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 9127215112) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 15972810860) (lf 138003542139091) (lf 138003542139091)) (lf 3490065)) (node (node (lf 7674638256168252850312) (lf 8043735281518988918842) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325167) (lf 1071933684510507020) (lf 17114325167) (lf 17114325167)) (lf 2105553) (lf 3195219)) (node (node (lf 103914386137229) (lf 1157533965415399438) (lf 103914386137229) (lf 103914386137229)) (node (lf 981897982156300426) (lf 135249460641806) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007157) (lf 7600842263873569800208)) (node (node (lf 11879686285) (lf 1157560358258262098) (lf 11879686285) (lf 11879686285)) (node (lf 1089990970819895442) (lf 13288128562) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9372081034554964132026) (lf 7896044218846057807900))) (node (node (node (lf 112709673787531) (lf 8855419034664868462636) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094124083) (lf 909801898767892488) (lf 4094124083) (lf 4094124083)) (lf 6241820701) (lf 3227943)) (node (node (lf 46732801155093) (lf 9298086866831360507980) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515681) (lf 8781596011980690964492) (lf 1515681) (lf 1515681)) (lf 16040943819) (lf 3309935)) (node (node (lf 1318945) (lf 88520619032596) (lf 1318945) (lf 1318945)) (node (lf 61028197556295) (lf 1071938082557018132) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 6862900447727854010392)) (node (node (lf 1071961176731410598) (lf 1157559260625666158) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416725) (lf 884786) (lf 16443416725) (lf 16443416725)) (lf 69827243663455) (lf 9372080982320913285148))) (node (node (node (lf 43433863553039) (lf 7896134300734210031662) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 1071931485487726600) (lf 4094074909) (lf 4094074909)) (lf 6376087583) (lf 3277107)) (node (node (lf 14429659283) (lf 9298239996915272777818) (lf 14429659283) (lf 14429659283)) (node (lf 1468220762355195910) (lf 81373390077966) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 62129856700463) (lf 3506553)) (node (node (lf 1324087980348211239) (lf 1157562554328760358) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 122609439662223) (lf 9224317874148572020756) (lf 122609439662223) (lf 122609439662223)) (lf 140204310192311) (lf 6715326497336932417564)) (node (node (lf 11879686313) (lf 9224002615577585745928) (lf 11879686313) (lf 11879686313)) (node (lf 16577650887) (lf 115462009143366) (lf 16577650887) (lf 16577650887)) (lf 1056881) (lf 9371765731446508404766)))) (node (node (node (node (lf 13745036271623) (lf 9150566932148176764958) (lf 13745036271623) (lf 13745036271623)) (node (lf 1098981675520925844) (lf 9076464691784659927048) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1794139) (lf 9224480033421971603530) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 26939175854093) (lf 9371900852629469298742) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228309023) (lf 8781316788803793485836) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 3342663)) (node (node (lf 6107389981) (lf 1157516373094875148) (lf 6107389981) (lf 6107389981)) (node (lf 181424653697099) (lf 9002920913168100835342) (lf 181424653697099) (lf 181424653697099)) (lf 111225898279995991998988336) (lf 6862891436130552741904)) (node (node (lf 11879653513) (lf 17248632906) (lf 11879653513) (lf 11879653513)) (node (lf 14027432081) (lf 115459861659686) (lf 14027432081) (lf 14027432081)) (lf 69827243499579) (lf 8855220867485170778140))) (node (node (node (lf 111060205011083) (lf 9371765739143089799212) (lf 111060205011083) (lf 111060205011083)) (node (lf 8120639529) (lf 1107960283043086344) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356811) (lf 137454926381166) (lf 138003676356811) (lf 138003676356811)) (lf 3424537)) (node (node (lf 3422724115) (lf 9371909862027747311674) (lf 3422724115) (lf 3422724115)) (node (lf 1056831) (lf 7453376395475658784780) (lf 1056831) (lf 1056831)) (lf 1990887) (lf 3342675)) (node (node (lf 990895282853224596) (lf 17248141326) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1679437) (lf 1125977980356362254) (lf 1679437) (lf 1679437)) (lf 139104664576213) (lf 8043618164838932889616)) (node (node (lf 3288719399) (lf 17248927854) (lf 3288719399) (lf 3288719399)) (node (lf 64327135158293) (lf 945866977925742642) (lf 64327135158293) (lf 64327135158293)) (lf 68727732084845) (lf 9297996768450533867548))) (node (node (node (lf 95118293082253) (lf 9372080991117006307372) (lf 95118293082253) (lf 95118293082253)) (node (lf 8254873651) (lf 9224281838754483224584) (lf 8254873651) (lf 8254873651)) (lf 14832853197) (lf 3424553)) (node (node (lf 83417800140907063963435012) (lf 9372081008709192351820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2105505) (lf 9396125708) (lf 2105505) (lf 2105505)) (lf 7584194637) (lf 3457393)) (node (node (lf 270353) (lf 1107974028952256532) (lf 270353) (lf 270353)) (node (lf 114912858300615) (lf 108861583835156) (lf 114912858300615) (lf 114912858300615)) (lf 69826975031351) (lf 6641584554839210524696)) (node (node (lf 1071961176664227982) (lf 1157562559563251828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 16778215474) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711701987074490430) (lf 6862963501421172195358))) (node (node (node (lf 87420906365067) (lf 9371873826633658515502) (lf 87420906365067) (lf 87420906365067)) (node (lf 8389107741) (lf 9224443968341068857352) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3424565)) (node (node (lf 12282224787) (lf 88520216551438) (lf 12282224787) (lf 12282224787)) (node (lf 127008023060679) (lf 9224038647673139658766) (lf 127008023060679) (lf 127008023060679)) (lf 1648386740299874350) (lf 3244411)) (node (node (lf 100617059377319) (lf 17247862834) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 135249863294996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968232630) (lf 7600770212876601507868)) (node (node (lf 16174686377) (lf 7305550239107557474312) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 13288439878) (lf 5973401625) (lf 5973401625)) (lf 2105585) (lf 7822257243650597011486))))))
set_option maxRecDepth 524288 in
private def p23450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139441f8d171386064c2aa8d1d82d220aa68bc1eb03da20ac015873a991317e42ff88a30bf6229c1718c6b913a138c4dd49df83da0e4429149818e0e1c12497c4b705be0b7403080b8920714b463546458c3e1912450c99f139617e425784a7088626b421688a08a37277c12f89808a33146c25e85188d7717e416984af05be050c3d7892f025a2572304c2d30596265413445df818e32221c3c9a1139a349425784a7135e177c30483868ccf0eac306c0050d761b5430546098bfe17ec2fc84af094e135428984bf088a16c22efc5ff0bf617e420f842d13aa135428984bf0b610e1e4ea8443070d11f62648308870f165c48185ff0bfa17e42f782d3059609ac13180c5035a231c46188c11152199c334847d070e1164304860d0d72192462581290ab234741528d170bbd34962ff85f905ba0b2c69384bd099614640ea896f132a34946544d278bfe17e4289851b09aa349a64eccb305ed197632e8c9d05ed34964ea84af094e0b7c16e82d305963492693c9d5095e129c16f82dd05a60b2c066800918e6263c1ac89411a4b00e404089290376050413584490866098c3dc873f00862112691c42d075134862fc848f0975347e15581549a3b17d41fe8479093d160625385f90b01346e16584a702a9344e2068d129a33102c1744d178e1a1b1268ac67d0425344e1ca82fb063134460f8817f0345343e0b1813e9a1b20342224d0b8a56130a684c1ef0375341e34b82f699fb104c1ec4cf3872a120c6828cfd09760c9420982ea92b717fc679495792ae13144ad45278bfe149a682c45d08be0baa681c32506fd3406251831899ff1a2c1604cfd872a33f425d487383720b82406c3b3076a14cc22447e5901a01dc03a87e4901b2034039887299fb0c441bf458186fe0e0c26b85148aff15fc25f85808da3187c3684cfb8c321bc267cc16308da018c0a046cd8e0e1b0230ec61d0d9a127a35ac27d0ce3116427781b5068619c436786b48e1b1c3c3864cf78832164a67ac6b90c8f1ba43234cf38742149a33fc6f30cfd33c629784c299db105c6764cef89a2130a676c41b05d12f1e5e184c5178d33ae1538264842b0854674c19702dd337e26a8cde99cf1b543344ce5863e31d40d54ce38d561ae2670c4c51569337e26484c299bb136419e4cdb898e130a302c6970c0a1aa418f4cd98be2177a66bc5f308b60b0409a868b0e0e193236fc5f70a420b0436f86e10d1d335635c86ff8dd21bfa669cc750641334601d834900cd333e0d48ccd98da1992665c21d02e123b62ff85fb0bf223b427a88e8994f10c46534cc9896e0b7c16e8061016931c62988c708d3b1b0c34e4cc7838606b263cc0bd001e326c0028c790c8d331608b80ea993702f464d4cc3898a270a660c1450251185630a866c997f19ac308c0050c1f18443074cbd864631d40d649d793ae0bd265cc6150cb932c632e82f9193b185434f4995932a13542fd85f905a60b2c64e852f191518b637e862c995b0fbc0874c9d932a13542ff85fb0bf2327465685130a3212fc26481bd0b6609544c6801b1962089c4e34cb182fa1954302867301860822656c2cb132a13542fd85f905a632b413285b6995b0d4c64e8995083e32b4220836b064a030c4c6801b196226dc65c8cbb8c0a1a5c65a4cb98d6e0ea465bc3bb05d532c600d84d50bfe17ec2fc822719621814339820904aa16cc25f8515037a05f432d86110d3a32d617a8cb386160b9a658c01b0d2e0be4657c3dd135932b6165899509aa17ec2fc84af094e0b4c2228533191532764ca84d5193932ae65282f8995303340044ca787ba0be46258ca58d2e1bf435b46ab8dd21aaa651c22704113276646852b193932861a482ea993b32744c04c9f825a003c0294c9d898a25fa64dc12d024d326629e853b192f081c64383a88d7b1b0c35e4c958daa1aea4cac995192714ac4e184c51375324600d817a991f03240044995932a32362fd85f91909322e13285b299130eac1048c878d7a1b0c33c4c8598be16ca641c0cd076932060be8c4f0ce51bee0658c808c4b1bec3124c81879a03ba63fc6d50ced31f61908c7b800a1aac63cc6e90c0d31de01c809498db313c0bc488d8abe223241dc5ff0bf631b441d4c758cd631a636186ae934b02b418c49958bf617e426084d918be16d44d284af094e111420f84bd132a273463a83230d5e18443358c6904ba25fa63ac35306ae31cc4c749d798c61aa24cac9a5095e129c222817305960b740eb84c10bfa17ec4ca84c518d6275a637c039015a02524cac4af094e111420f84c1097a17f42fd85f9038a31bc30286550d2e1b4c63a857d18ee31e4635899498f3006c1ab817d09fe0be42af89c698ef12bc2538445096e129c06683ef0612043c1c0808b001131d626084bd02e60b641658c71046531ce1f7830898e317f42fc83f10af531be33286a903520c84636c5ff0bf6139c2778888934b12bc2538445098226842fe85fb098a2694635c3cb0a9920ee41d84e31071317e16582d304c9315e62b89d6932b317c4ca4c69989a2732633c0390011319633581ac98c71bf434b4c618dd2199a4d9c9a3085e26ca62fc4c5131d31760d98341109d316e2608c5987de0ee262bc4c51399315627384ef11ed314e0be8c518cca313e37e8654989b07140d64c4b818a0eaa624c01b02f9311e4d981c512d1) (ReplayFast.packedGroup 6 0xb7405b868118ce040c184405f83c209f40708313005e078c056889d03c217e42ff8143104a1a1425b84af094e05b402a805f19921f5417585430c3212f42658383067211143d546198bf217fc0a188250d0a12bc25382dd0596062426181db09ae135422187aa83c717e42ff81e110620b6416981e3043d09f607080350d41078e06785f90bfe050c41285fd11f603843b68241081205742fd88fd0bde0b4c16580c90222002431f861904ca1a34465827505320b040f481e30e8e015442e41e18bf217fc0a188250d0a17f447d80e10eda0904204815d0bf623f42f7882b019e05a442e827d01920444083863f02fe1864445868d05460784160482b8bf217fc0a18825095e0b7c169813f10561f5244ec5fd0bf6240a447c6f30c7d1a0625b82df05ba021c05b41438c42050c07f8008828701743108143001107ae3ea845b01a21bd40f581108c6b1a3416041438bf217f42ff88fb0286157408088f48c430b7c31a41438d0a05cc2fc85fd0bfe23ec070876d048210242fd88fd0bde12bc16f82d3059603240a1813f0a6e1f542c2845b04fe1bb437786210c2e1a0438282290b860a542cb826911951a162ff85f90bfa23ec3428009111e209407f810100ba23d42bf855d12e6260c4ca860913c2226e13088ca911f17e42ff8685001203843b681430a6e17f447d8241081217bc44786170dde1622447c5fb0bf217fc47e82d30d0a002425782df019204fc3ea827f08b603843b681430a6e03342f784a70e0a170c08e8597107f111c47c46858bfe17e416f82dd059600e441f81d51a36222c41280730e8e015c02a838d0cde1a144b741438bf617e42ff88fd0bfa23ec25984af05be0b6416980c9019a087c1ec813f112623bc0a1853d12b920fe2fd85f90bfe23f425784a705a60b2c01c803b126a265413584491292232c2ce88f88d0b17fc2fc82dd059601bc0e181d5111516062ff85f9096e160428c461f82ba045405580e58c7e1bcc31940e181c20392079c5fb0bf217fc47e85fd11f614ec29e88ef01ce224a070c5ff0bf217ec47e85fd11f617bc05d80f301c203dc07a80cd104a1f5447a805d0afe0ff42ae8237053e26dc4c1811d0236326446585850c121be4114861f0d0903962ff85f9001200e4072883f0fa9217e0e38970905717e42ff882a907f17e42ff82df1a362094415c2d30596046c3fbc26511951ebe08d88ca8f57047447c40e1895e0b7c16980e1027d03962fd85f90bfe23f42fe88fb095e0b7c169805b00b204fc1c6866310ba039427788ef0a76273a3b2c4ef139d190e36786428e7700f4004470f8bfe17e426581d30a291c1e4c6899f06ae26fa37ac27f02691bc632786c48c6b00e468d461b8c3618d2327c70f0c9d1b9e37e86e68dbb06640b746db818e17f42fd85f90a5215ec2be854f07b6088410586bb874e321c10246a58bfa17e41fb857a8d47196463f82048cdf17fc2fd85f90cde23f4273885e8cdf17fc2fc866e8d4317fc2fc876d1062234401389128cdf138c277885c8cc70f5c1754639846215fa291c61f0c710e362fc85ff11ba17ec46f830d89ba26ea0f5c64d0e0e18f20f3c2dd05a600240b4803300aa06ea0dac12b035e1394021806d1251050e06b80d30f5501762ff85fd0bf617e42f788a7114622943fb889b071a10140a1883f03ce139429186dd0c321a8418681b5008217e402e87650fee226c25b82df05ba007401280b90e7506d62fc85ff11461fdc44d838d0bf6229c0a1883f09ca17bc0f385230db6185c337827d0369050e2fc85ff114617ec4538c6b0d7617e42fe88a50bf6229c0a1853d111e01743b282410bfe228c3fb889b080a0e340b4830d10561a940f581930c3e198a0a1c5f90bfa229402e87650482050c2ff88a30fee226c202838d0bf6229c2f789cf0b12138c37a889d0c361a8c18686bb8bf201743b287f711360074012892f0e75017668b85f90bfa22943fb889b080a17ec45385ef0f5e017406780e7111e09e411d85890dde185c68a405d8bf217fc45185fb114e050c3d789cf09c622743788d17096612bc1ec80cd0012017435d47af8286345c2fc85fd114a17ec45382d905a614f444780e7043d1bc62fc85ff114617ec64488a6828717e42ff88a30bf6229c2fe88a50fee226c4dd84e3113a139441f85371a2e10141eb83cb028601041a4806100c6228439d87af0a561bc42a7823f1a39050e2fc8955095e0b7c1698927028604b43d74d178fee0ba2644c83f12b313944dd489f89ee27323fbc5f90bfe228c2fd88a718d60b8c2fc85ff114617f445287f7105608fc644801d0bf6229c2f784b305be0b6444f853b080211542c486ef0c2e1b044dd84e5107e24bc39d80230eca046406783c28fef322400e85f90bfa17ec25984af05be0b641698d270fee273c171889f0aaa08744ac81190eca034c68b47f78bf217f445285fb114e14ec171889e8de317ec2fc88a708b617fc451839103da057c2fe88a50bde0b7c2c486f10c3218cc36480a7093e05240378d1b0fed349e2fd85f9114e0b8c44f85fd114a14ec2ff88a309ca20fc0b485551385345e09f87ae991326ec6938c891a2d349e2fc85ff114617ec45384e5107e17f4452823f047620ac0b4888e9a4b01740044d17922617e42fe88a5113e10042fd88a70a7617bc2c486f50c3619842ff88a31376)) (q (ReplayFast.packedGroup 6 0x6ec1a880a2847f19740bd421192fa17ec2fc82d30596099412e88ce832708fc0c941eb8d9e18da053c1ed0722029a0f3c3ef0211079618982e683c314a4261419189a225b20a1c0fd0fa61f04091878c81fb03f4405811d118d04fe02f85fb0bf21f5c3e987c10b3a138c4ea413584c609744c240a3871a19bc05140fd823e046c41140fb85ba0b4c0dd40e18bf203843d040f784c606aa079c4c90a2503862fc8887023e21c2052c26310e1028e2fc82dd05a624a40dd80a181421c94025873081430114023879880ff25b44e3822712f9017e2ff85f9095e0b7c169805f00fe05043ea409f809624a203fc07f0142027c30b86c10bf617e42ff88fd08b6017c2fe88fb05ba0b4c05182e311de14ec20083c301a61db401681bb02d9028e2ff85f90bf623f42fe88fb05b20b4c05185370a7a224c05280cf043d02962fc85ff0bf623f404f8617071a193422d815b00be0b7416986f5009606ec42e40a38bf617e42ff88fd071a09fc04f86170e0a116c2f784e90b8d01fe174809f0c2e1c1433e85fb0bf217fc47e827f08b617f447d85ef00fe224c29e823b0b8608442cb85f90bfe0b4c1658269113501fe03f80cf013e185c38285fb0bf217fc47e827f08b617bc07985370b860f2c2cb85fb0bf217fc47e84af094e0b4c16582671196167441f407f8142027c30b867d0c9a17ec2fc85ff11fa09fc22d815b00be17f447d84b705be0b7416982cb0dea029444980a30e8e02d4070853701e6038c004807f04ca1ebc41240f385b20b4c10f40e1814217e42ff85fb11fa027c30b85fd11f609fc33e80a5112603840f380e312a903862fd85f90bfe23f413f809f0c2e1c1422d85ef0b8e056c32686f503662172051c5ff0bf2026c02180a310b9029629e823b0425028e0b480328143027c30b864d0bf617e42ff88fd08b6056c02f85fd11f612dc16f82dd01721d1c05088ef01c214f444980a30dea010c42e816901e6234435080e7014903ce02f85f90bfe12dc16e82df01721d1c2fd88fd08b6056c04f86170c9a03842fe88fb0a7a224c05186f5008a0e3405082e311dd028e2ff85f9014223bc25b82dd05be017c05c87470d6619342fd88fd08b612cc16c80cf014604643b682e3071a01141c580f3068503862ff85f9013e185c05088ef096e0b7416f805f01721d1c382864d0bf623f413f845b0bde12cc16c85c30b8e038406781190eda034444980a305c60e3402280f38cde241c0b480231061028e2fc85ff05be0b6425980cf02321db40688893096e0b7402f80b90e8e234435080a302d2010c42e40e18b2e17e42ff84b705ba0b7c02f80b90e8e17ec47e845b02b612bc25386f5008a0e3417188d1014a0f5c1e68447136a10c447c40a58bf217fc25b82dd05be017c05c874709660b6408c890d004a1db2050c5f90bfe1b042fd88fd08b617f447d853b08020f0c2ff85f909660b7c16c80cf01a60282051c5f90bfe12dc16e82df00be02e43a385fb11fa09fc22d815b09660b6409a8907019e0094050c1190ed9027e2fd85f90bfe23f413f815b00be17f447d84b705be0b7431e809f112602843b684090482044c088801d01a602e447787470046009441888d102d2217402181e505c60e341c586708143017c2fc85ff096e0b7c16e80a10e8e02e408b80a2814317e42fe85ff11f6038447a83fd013e224c36386510bf623f422d815b00be17bc07d80f3057608fc11b883100ba03f407c8117104a11ec24f814d014a028448340f38dde17e42ff809f112617f447d80e111ea0ff407d868b0bf623f413f815b0bde0b4c16582c101ee03cc2c2855d00ba03e441282990fed03de345815b0bf617e42ff88fd04fe17bc37780fb05821b1c07e82df05b212cc08c809b0bf217f42ff88fb07fa17bc1698033027e002407b821f0a6e161209fc5f90bfa17fc47d83fd0bf623f422d815b0bde12dc253813f104a11ec151849f11160e2c1c4838d11d60234194831306fd04fe2ff85f9094e0b7c07c805d052a0a74465888b0112347a07ec2df05b212cc08c801d0bf217f42ff88fb07fa1b1c31885fb11fa116c0ad85ef005a23441c7849f015211ec0378d1b104903ee2ff85f9027d03862fc85ff013e224c34585fb11fa09fc0ad805f0bfa23ec2f784b705be0b7407d80fd104a017411b829f0582038408b80b90e8e04fe0f481e5106205a442e40e180be028e4aa812d124d027e34586510c7a17ec2fc85ff11fa09fc0ad805f0bfa23ec2f784b705be0b7411d80e10eda04fc24a83fd11ea03ec07e882500ba0a7c160814d00de02d43a380a30bfe17e415e809f029a03ec41240a38bf217fc2fe88fb027e101446883fd11ea125431e80e10eda08ec34586510bf623f413f815b00be17bc07d80fd104a017414f82c1029a07a40518831005a241a09fc5f90bfe17f447d823b0bf623f429e86ef0bde162207bc5f90bfa17fc47d80f701ea23d42ae805c81c308ec0ad840901a2044202fc5fb0bf217fc47e85fd11f60104070876d02ba1024120805f112607ac25782df05a604fc64785fb0bf217fc47e85fd11f6017c449853d00b2016c42e838d0cc61d9202fc6850bfe17e40f084b704fa12cc02f831909a206240c588310d0a13440b985f90bfa17fc47d80e10eda0904204815d02861d1c01181e90226064432081e38dc219820a1c4b705be) (q (ReplayFast.packedGroup 6 0x19bc0e386f101c213dc39b879d10d2020c02189328cdf12bc16982df02821b8433787930fbe1cbe08e88448d8312bc16982df028201bc16e84b7016a0b2c1358d1b03b617fc2fd80a309de06d60e384f70d8221ec43e8737036a1e72360c4f30e7201d43f544f7907213cc41a44ef895e0b4c16f81410dc224ac33788410f260114397405b80b20b4c165826b05ba0284037868b03b6015c27789a3135200fc4d081c709ee098c41d805b10cd0166050806f05ba0b4c02c86c109dd016616982dd0d820162310c5fb13b61b8431046f181c217fc37884f31109016616982cb04d60b74050806f0d16076c02b89a3007e016427b46c1807606ea345c0a100de12fc25e85ff0bf617e416f84b7095e0b7416982cb09961984326850f00760ca419880b5028216c40dd826b014603ec34581c30d821c96436879b10de06d439946c1814201bc33085fb097a193419885f9097e16c409a468b923e06cc4b740fb85be01bc68d80fb038620dc3ee8123106503ee2fd80fb12ed020e0d2859b10f9015e16e80a100de0b2c18d866103b6020c25f84bd0bf617e401f868b132a16cc2d88255083e1b0419186af0d8619ac0d581ad038e273427080568d830d6c1ac897109a22642345c2dd00de0b2c0ed831b095e129c169826b08921a2c3608869115e071c37746c1863612bc253844905be01bc68d835b0dde200c03c886a8d170c6c25784a708920b7c0378d1b0dc2071c1ad868b024621e2342c4b7094e132c268837c81431a1401e80a10106267a342c0a1010612fc25e85fb0bf20b7c25b84af05ba0b4c165893900760ca419880b5123605042d881bb1282252413580a3036603ee13187410b322122041c4b7095e129c18d84ef0072020c045808d01f60df417e835105cd03ee25f84bd0bf617e426580fb0d0a26542d985b1123e25bc12a841f0d1b0d040d987248d0b0c6c25782d305be050413e84b706a217fc2fd84a7059609ac22486850d1a1b04398873d0f6222ac0da88ac8e6310cc39846c18bfe17ec3b2468d8d0a12dc18d84af06a217ec0d2867110ea166c3b64685863612bc25384490bf61a143a287308d0b0c6c25784a7089212dc1a8878d0ed919c6131873089df12dc25386610701028627780a1007a267a27bc9a904c612bc25384490bf613dc2ea89a7099e25940e2862190d6166443744f78bf2017c07084f71169028627784bf097a17fc2fd85f905be12dc25782dd05a60b2c32681db128624e401d80b51236050433889410366028434285b1065a028c31088508d0b17e416982cb129209ac1318833109613e442140a18bfe17e4050883b09f213d4429467185a600ec16e81ba89df12fc25e85ff0bf617e425b84af06361b04346803906a21d1c33889950b6616c412a841f09de0e3419086af0d8619ac0d581ad0cde13e427a88d48cdf24ac0d989cc89df12bc16982df02820b74165874309de06f40eb8cbd09a20d5c4908341131d13be2ff874306361a1433784ef197a20ec279892900961e7a277c5ff09f213d447687c909de027a337c4b705be0b7413e866f017225bc3ccc19902d91a162ff81ab0cd61b0c35783230d0a13cc27c88388e8724ac1a089cc8d0b17e402f866f113e20f2338c747095e0b4c16f8039028212dc18d8351094e0b2c13584490f321e8437786710de2020404487428ce317ec25b831b095e0d441c686850ce11e861c685ff11b222a446984f30dc11e6618d84af094e112416982df028217fc2fc873104c610cc45788c10f72231c42284f3009624aa3a3c039097a17fc2fd84bf0bf2132c28c81bd010202243a189950b6616c448f896f04aa107c1a08cd303591d0e18d84af05a60b7c0a0827d096e0d442fd84a7059609ac22487470eda1e343a185990b3e22b23a1c5ff0bf623643e188db036a1d0a3c6c8410b3e213a3b6c31b095e129c22484b706a224cc4ea8c5d0366210409187e08e8f0c6c25784a708920b4c16f8141096e0d442ff85fb0e621d1c13184330ecb23043dc88c5036a1cfa3a3c31b095e129c22485fb0e8b10cc3a0c8450b362162398c93306822752346c4bd0bf612fc2fc82d30596322c18d86610d191b0625f84bd0bf617e416982cb191603ec01c86c106361a3625784a705a60b2c135844912921a341318433115d1c9666981aa8e0b0c6c25784a708920c8418f86ef0de31bc437ac4f909ee017a378c5ff01c213cc436811f0f3d1bbe21989da8dc3098c4ed46c186360b741698661007206ea359c31905cd1a8603a80770fd11a362fc82dd0596250c4a48357086624dc26884cd03ba251c2ea805f09ee221a338c933096e12bc1a889d5068219c2345c5ff0bf2205c40a84f50fcd1a162cc88d68d0303141d4467d91b62364272884e8ce30e342ff85fb11aa1886279884d09ca235a02bc6210bfe17ec43d881511d201cc3a2805700aa235427788528cc312f425b84a70c9a13241bf465d8fca1d02326c5ff0bf20b7416585190a26132c0ea463f82b6034c11e81148a7f14fc261463d83f202d231bc4fd063e31a436b4631890a17b230cc865111a220230bcc51034d17be1c98d028a770e6c22f84ba8a4317dc290447b874602d2202c1f90375100613f85c487fb12842528350871f1034244839509750e2e24f86f102990d0e01d8336853b26fc0e2896c84fb12dc25782dd05a6) (ReplayFast.packedGroup 6 0x10c2658057038e26fa021c04300ae01bc16e82d90596075427f805d099213341f786e10321017616982cb04ce015c02e86e1094e12dc037838305ba0754051c1350ab621a202ec2dd0596015c03781d50bfe17e416c84c70a32028c4b686c1131a01fc119835301fa0f6c02e40a385ba0b2c02b806f03aa17fc2fc84c70a3219844b9898318be0c040e189e104be028a303c607000919361a483388c1322744e14301808612fc25e85fb0bf211042d840fb8daa1c02021c05700de0b7416580fb0992134426681dd00860f6c370830100ba271a180c0fb099a134416c82cb046506460c889c68087015c07d84d109921b8402184bf097a17ec2fc84af094e19c4180896d137e1a141ad899f067a18243264685899a271c26489bf09a225b402b806f05960b740ee85f90d0919c602b806f09a20b2c16e84c903ba13342fc888312da26fc33889c68d0b21fc338c5d5132a272a0c8c23300b903ee07d84cf0d16129c25784bd096e015c03780fb09960e0c02184b3099e0fe416e82cb03b60644338833d0bf212fc2fd8c5f0c9b16cc2234191899606444df455b931a0d744df40fb897e12f42fd85f905a60b2c64582d30596099c02b80fb098e1b8403782dd03ba129c25b8383008612f42578135088e21a419e867081f7134c16582d9046612cc25383f900ae01bc25f84bd0bf617e416e81d50cc2193462f85b301f61a1436981c300ba028c12f898281f717e425f84bd0bf6317c2d982cb05b208cc25984a707f217f42fc84af094e04d422388bf1176225407d855b13c11a164cc868513c11b4e36989728d17263465789c68ce31a2c33889908ddf17fc2fd887b09ca21f2370c1c310bd1b4e4b183dd12d11b060e1896c84d70b2c169826a8d5f0be434bcc630cc91a2e1ad835d130d1a161ee89b88ce30d644d1466f895e129c224466d8862231a32ac5ff0bf6017c47b859b118103ee2fd85f901f6027c45f859911791886108861989ba017a307c5d50b451566042899e81f717ec2fc80fb1171143e002860f0cb503f600d80fc832317fc2fc819110ed015e02b84ff8bf212fc25e85fb19090c762d18cd50755029637a85ff0bf222c427a88b480af015c05284cf1396271c4df85d5061b017c186821081c319b42d186870e05029616982cb04d6015c2ff85fd0bf20b740eb80a5099a272c4df829d12da263413181ad063a006c438886d0cca088427986fd0afe1a5c07040a585ba0b2c02b81d705a609ac4e585f9137e0a744e385d5014913be17c82df800a1a5c37e860281470b2c16c82330bfe17ec2fc887110de21b4430859910d60c9443384e30145015e02b82df127d0e1e37e8d06863b272c4c6801b04c6314c0d642df897a010c1b9833d095e129c2238043195109f62fd85f910fe21f42cd8599197906d62ea84fe80bb17f42fc805c8323238c27a88e080bb186402e855b0ab2218a02ec5f90bfa186402e855d110504fe37e86d281fb32c40be40fb91e2166c47940e187b60be2051c96f13a2089c4bf409f8b3e1674108405980360bd202bc05700b1016e04188e70b36239202cc9cb00b612bc253844905a60b2c13582dd013e134426681d700b21884050c5d5138d027e4e5805b095e129c22482d3059609ac25b837d04c61c1c041405b8996131c264805b135225944d3898704c6006c0d686650dfa19540be822712f1016e25784a70892272c27882d3059609ac2ff85fb04c606b433586c30d5e10cc4358cbd06422304462850f067e138c1c3405785a60b2c135805700b612bc25384491352268c13181c50dea2594342808280b7015c25784a708920b4c165826b096e016c4e58263013e071437a808303220df204fc5ff0bf6273437788451182139446240838bf617e445788b50b3222ca02dc057037a12bc253844905a60b2c13581af1396098c0d5866b0d861abc02d870519f2027a02dc0850bfe17ec2fc831d118e230446284f909c6273202bc99f095e0b4c165826b099219840de85ff0bf214641a9805700b6020c19f84a7089217ec4e5813519ca10cc46089591189027e2fd838d115a16644544083808612dc25982e7134a01a202dc1bd0bfe17e428c8353035e020c19f813500b5020e0d781bd0bfe17e428c83530992132c09a8083133e06ac33586c30d5e02162198322810726644bb801b035632ec3324057837a17fc2fc851900ae198202dcce5133d015e25782d305be05042538449059609ac2ff85fb096e0b740dd835100ae016c0d28083013e166404288c9115a139c4d0409f8bfe1ee446088a909ce027a042c5fb0e6216644564083926606cc4ea405b896e12bc1a884a7089217ec02d88451092210439885991351016e25b84af06a20b4c16f8141094e112402d867104c626a202dc84f023e1e5202bc4b7095e0d4416982df0282129c22482cb04d617e413e838d027e021407e4043897e12f42ff85fb0bf20b7c25b84af094e0b7416982cb014201bc34581db008616cc2d88d1f00ae00ec198832d016a05040dd80a3036a1a2c4df405780ae267a02cc5f90422221c2ce887080870b74050806f05961a2c0ed85ff0bf60b7c25b84af094e0b4c135805900b600ec05a814100860e0c194833109a2028c27780fb038e04d43924043895e0b4c16f803b028201bc16e84b7016a0b2c1358d1b03b617fc2fd86c1065a)))) (q (q (ReplayFast.packedGroup 6 0x232c5ec48d9997e06a2364c18f0d912356113820491530a1445484c911aa231c3b648d7818e089c0bb86570cb2318463f81a90daa081246ac4ed11a706a41cec7f70cd507fe45281ff05ce0e7429348d18626068a465c0c7044e1b22457c4c515c522a626a8d0b11511b260b7816d041606bc1028677035115762ae86c89117082c0b7478d844e1984061825d0ce61b4462781af0dfa05ea142c8af0f1a0a146114823817a208a142c8af0f1a06f426a88b517ee342c2658b9f0386006c4658285111619a463f86611799222e44581b3035609745e6488b964a2b544458c6718de31fc05d80c914c2020c467c00d16e1232e4258bcc91171b645e648158032222a3c6c55d0d92070c0de878d118e232c40a830b05ce0cfc3b648159066205434d48cb8eda1e7419f834106a60bac1738ac3082631dc63780b10631231e1ee88bf8e7a2eda3c6cb1507ba1e32142c353050a1a5c367483387ba20ca142c4bf09aa0d4c285831f06460cfc20f82eb0b7616c412a828508ce06ac2e881af0a9605c245ec0c111750e5e1cb83049177004c3ea48af915e308c39c88b5898a3092458c24b034522be457873d17b122be39c88a98e7a1a1a453c4c5166922964ad81ff03f605b2451c21702dd22861cf863c8e7b031c3fb866b0cf21cf244fc0c701822d0a425c6b10c2a1ab463f86d981861cf231bc84b0d6113f631b84df09da13f40d486150db1226e63f80828c6316e42d982b30c6122562dd85b1050a1742449c28b0ba12236124859091170d643674887835619dc10348858642220e19f82ea91030ec41ed82e9061620ca367c6cf05e91986061866080fb048c03e487f87960ba243cc3e7097521de06683b6886f10dc21e84ba90eb16e42e882c30bd9219e12e8b8c90cb0f2c17548638a660ee2430c62900a5217e67183a890bb1354685479d885e1e7202ec05d0cd5213630683a68c6f0c7c31b86b109c2212e30a81a890930c4c17445b7861e0c122dac5b7098216d2421c42f0641157e2af84fa907f071c0d4483b87260b9a41cc35705e520de11386d2906b194c160417d8386005c0be483380360bda418c0c1152520ae17482e70816119425d48258616205e1dd82e88f1b006c3c688169047003c3084817885e177419086b7067e318c64e4815992a1772405c1c303511fde35e8c690c1710bc062860a8dfb063c0b645df833205aa2aec55d0bbe30045ec83dd0df91fae33581a88fcf0b9c175830b07760bdc65284fe8bbf15745ec858f89a2177c06383db06120d4c2c787dd885e0c8a3ebc6110cf208123eac00d0c2515762ae87c90d0d15762ae84cb0f921f4c1ee85de8fa7131460147c989aa1f0e2658d0a8f8314ac26a85bb0b7217942e582e08f63085c674455d8e721574343c4c517b5157626585df018e1ce40e684cb07b60c1c23e895b06a6157418f858f8d5a1ac463f86150e79157626585570d0e08842ae855f031a062c28881970b1e137c47d468786a61a1a0e6c4cb039a1ebe0ca81888f570d3c1754051813a01423d0c39703fe149a3cfc32307b60d4c184479d86461e3667185dc8edb10bc2ee8ce306411d960e981888e8f0a3c2e84745818e0efc10786ba8bbf10bc2ee825d0d72177c6308221035a06f40c647438022027400586070c4e0142343c0c70d0d1d0612e86d08e7b0974374473989aa13246854283850606ea399c61d0e251b265c68ba117461b2437ec42f04ba177435c8c610d5606ac27683208dd306ac10386d5835e082c0b846cf863e1b2e185833f05cd0e1e1c386028d9313541ee8b970992342c363c4c517491b0e18980308d0f10bc12e8323041218fe33d86b08bbb10bc625415b82b6335a2edc4030c7d10062f984008b1317d42c445878bea161a2c2c5f10bb5057e2f885dc82bb17d42c240ab82be02aa08ac15d022904460ae81108227057408945c38be6170a2e3c5f30b8d17162f985c48a3f17dc28f46538d9e194a309c6870c2519ee343867a8c571a1c315464b8d86192a31dc6c30c7518a636186288c931b5432446278dd2189a311c6fd0c45127e365849e8d8b1b2424f46918d8e127a347c6c5093d0b0634882c08c031a3c16040058c020012309c6130009180e30180048e6317fc02185f90a2502a60af80a8829b05640a645ef890617ba318c5f90c611c962fe8cf68c7b059c31e447b82ce11ea382c2831a11029e0af80a68e0317dc4ef458180861602352c0430d4902e60b380b88167059c05940b782ce02da05ac167016904f60b1813c8277058c09d414182c60502379c04318e114962ff85248233059408c45d18bf617422cac5fd0b2917b62fc85ec8b2717f42c945918bfa16422c7c5fd0b1d16362fe858c8de3033462d415582c205522f5c5f90bd517a62fc85e88b9f17ec2e745cd8bf61732370c28d19f1197e379865e8da3082433b81aa8d270b0424f86d10d251a2634482c08d2b0b0434a86928da70824360c1ad0cef339c33b468589920de41844671807202b4034466184ba328a317c25d0355182e190855b8752077e19f8cb683b3076416381de847f006c11f44ff818e0e9a180c2310af906462948c5681fb14cc26140838c16001202dc083013e17ec2fc805a814710c41d4405d8d8618ba02bc4311895010e02b806f096e129c16e82d30596010c26584d10706076c27f82670146) (q (ReplayFast.packedGroup 6 0x6ec0de8c67127e076c1ac84fe8b0326344cf84b7096612bc18c82e7067e0d44633893f0b020d640de86368a8726ec4c6899f05ba0b2c0d781b3124e1e640718c67127e16041ac81bd03b613fe46f873109aa272a071c0bb131a06bc3cc8913002a12dc259831902e212bc17487d90776038c4d6895507b200342a18613060225f435f868b09fd1f6616c82d3113a032c10f472d8fb220bc03a872c90fb0f34175487b8bfe17ec43e863709c621ea2c0c98d133e24fc1ac89bb096e12cc18c8581137e1bbc17348e1918a046c3e848df8866098c65e467d8bfe17ec33e48dd99f61b12180c0430bfa17e4180405f80be138c10848d78baa0c7241ec0a51079193601d864c89cf139c27288ac8ddf12dc16e82cb03b6129c1c088d7038e1bba46ac30b11a9235e19f81c70c6d23561ac801913ae0c7a469c04309aa130a465c1d50a29050625782d300720502463c199006918e64c685fd0bf20b7416581d705e600241ed80cd0c721a2a2acc559139521e60638c9690db063c44546378c6e0c7a434c0430bfe17e41b5851281c303840d6485581f619a2429c9810d2120f643485ff0bf221c4279886c814302844e544f78bfe17e427b46f58332062227bc6f509ee20f237ac6f50bfe17e442984f510a904f612f86d0816702d405981fd006903b609e8141051203b2439c4ab0946105c2088d0c90cf1174224485b811e212a408c28d03751f1e408811b0f8d212e15a8154906f00b412881188f870c4417446fd85be0bd227cc0c309f11b5e04c80930ac707cc05c44fd80262912276c357063d0e760e2835709f905de02c878d09e2155c1ce8177164a26ac4d688b50dae2e7c5e680bb000e212c12e86eb032a07fc3d8831b0ac605c4276821b063e0b841a981cf029e0262375c16d02de06bc10588868daf02ec0e28bcd09f3097441b4177873a1cf402c84c509f2063c0bb8195032e07fc003878d09e20c6c2ab897b17b62c244be856302e213b410d876d05c2231c0e7822d0c5713440c64563832a065c2b186fd045a21ca27cc4f90f85158e0ca81990f621bf40dc82e1039e053c04c8091031a0e6403084d106fa340417344ed82e20cfc26f84e909da0bac2a5885a8abf071446b439d80b21e342ab8009073a2c9445a803915aa06cc1a08bcd10960974061831f03561b441ab86690442089c5fb8c7f173e134410387b1031a062c10581f10dfa05c21cec00900b21e342628557073a1cf427c8197033206542af842f17b6158c58481b300722aca2b1c21d16122d5451b8039001a2acc1a0812d0642014c31586b08abf2f6c0b886fd00722c2227cc16d035e1fdc33586eb035206f40c4818709a20884463879d09f2158a1cec73d0f86063c0bbcb8d038a0e740d484e109da1fdc3b6865b0dae157c0bb47c382da06bc5c681c511a51e361ad81c709f91bf629581690376172c2a9854f079e164a2f7c411023116a606388d48b4f170c4c08cfe855732fc0d54285825a014c101c6270c0d016602c82850aae16a44de8043097a14cc18d85ef098a30f41e588e1043a085c10d820305d20bac1058bd916f630042d38725067e0e6c05f854d040e172433986790cea0d446318c6918c2205418f8321035a2ccc1a9841f037a00e404c85bb055609922f7c25d17b116a602c82850a66155c26184c5187a0f2c470821705d21c942a685a910ed080e29983cb05d20c441878725086e15341d885c910f106960d786fc80b30a140d2805909aa14cc26184c9040617bc0d481ad035e06cc12a816d02e2232c0ff850d0a16131427087d30f860d6443d45ef8cca313c26287d31892089c5ed42038a660c6c2ab83cb11c2169c10b82e905d6082c392839b067e15342e483510082080c0d481ad035e09540b685bb031e107c19086a9189e05e40bb801711b9080e29986650cd619a46318c6918fe0c8420f85bb11020edc12a8bb70176081a0d2c05909aa14cc26184cb0aae1b1c29988e1043a082c5c68b49017e069443381ac834b2e343348c7f10ce081a02cc4d50a66130c2648557037a131446f81c311c601640d781b3034a13b40b6818f03fe1e3410584d50a66130c26485570b4e146446e8353063e1aa43568c4f18fe05ec101801b176d016602c84d50a66130c2648557098a1e3446f405989aa14cc26184c90aae131446f81c311c6082c0de831b0796169c10b82e905d61c9418588a5067e0e6c2a685190b920d4c1a88ce5063e010412a86a90d5a23742dd8c6318fe17bc63380bb040a01645db48e3898a14cc2ab88e10f1b1f4c00d878d17b523861e588e105d1237e0de84d50a66130c2658ba507960ba417588a5067e238410585a7043a237c28c8b8d169206941a980bf063e18fc10348e182de1544129872491bf0f2c175833f09aa14cc26184cb0b4e14641a9886719c923761138b090aba2aca46dc24d0486055408347c395c6157459a45a78a660f2c10b82e910ee1c942d3854c8abb033463342858aba0a146114659850e07bc170465789920c12142c7c30aba0a1446d818f116a1ce45fb801b02f2195c32c8c6118fe06a40d781711996082c5b88bcd017e235246dc7c30aba0a140b681af0352199445a8c4f0e722fdc5e682271891232e2dd85b308c2224a3e1c55d09aa22d43e18b9e9153249449182e08abb0a14454855d1196063c46b8bd89197) (ReplayFast.packedGroup 6 0x19665e2835917751276265849c8cab173c2a94639961a2c0c1ab8b048c6f149c28a44158832105417446198b6a16ec29585d08a270acc2f441f58a2614740fa85268c131204050840d1a3117fe108848905d2102c05045fd85d60cec1738413090611741ca80a089e7120427945fb891a212a2fcc8530b8516be0b8824b02d906860d0816e8b4f02740144581833215f22bfc4cb03a606322bec16d050e05ba2bbc3f7021515661c983808a8306740c3453b87ba1e7228dc28f00fd13de220886289e7103411444e786b60c8a26fc3470622028225dc16702ca066401742d9899a0b62259c16702c205943b5871900ea1d6a257c4d10609129e25e831303ca0ba41838305069e0e4c20584890141127628a851d0f420622221c441067510de01c80ad0ce2019c146c28d1a1d107601e841189b20cea207c40f0b250e3e24c849b093a166c14d85a6871b03341f8853107690cce1298594847708ec29e815c861b122c1864327820a025a186c2b30aee17a2180c28f0b9d0b8620e84110afd0b7668585d085b30fdc18442d38ebe20a4069878e8597150414584c309aa173a13ec52f19b509be22f8465076d09b6035806703f202da021c0430cb109ae02187c084cf010c4154237808610da114c0430a750846021838e826b010c67940a1808612ea03fc04305c1016e13682c304dd010e0218c9300b6010c26c8c8c808704d402d807f09820284434898d00b601fc26080a10e620dcc49f89bb00fe13042ff85f90086028428a81bd0e620d4c02d8869003206b43328c6305f213144e18529113a1a2a0d3c01905e90286050830c8323107c1a9833c814326ec16982cb04ce272c0c880a10b36016c2ff82dd05a613ac274884711560d240dd419189ba028603f80a1032214a4262851a8323272c0c885d90bae0b4c16580a104ce17fc2fd82dd119213d4279886f1166075c0ed817300de023c40482310bf617f44668557113208dc114814d0ca61a0a0c8c07f0322028605089be8283238441040a5823a1efa03fc05b008601fc04fc4d7098501fe03f89cb013e09ac4bf825f014a03344e585f9095e129c4d784470cd9029603f89cb139a027c135897f04be010c26180bb0bfa17e42ea89d10afa0884104867518c206b402d85ff0bf6029427a832f1192166432a40e3834a069a04fc09f00fe27344e5805b05ba0b4c165897f04ce097c41e873b03b5027e02d804309860ccc004409590de21c42cc886a80ff010c261807f00b6135c4df407f8086130c4e5807f012a166430c40958422272c03f809f00b617fc2fd82d30596099c46484f311660c9c26f88ac80ff131404a89c30bfa0b4c165826709e217ec25784a705ba15341dd830103ae1bcc03f8447026a21aa03fc6f309e2010c0e28c470db6258202fc36d0679016e03f827d0c6e26ec02d899f095e129c16e82d905a60b2c004838d007206ec02f834103ca0bac0a08445115210bc071414180b6010c25982d907de31cc1e6808b0232042202fc05b008618dc004838d0886130c16e82d3007206ec0a089bb04fa017c63986f1011616bc273405f80b618dc004838d08861a9427b82dd05a600e40dd89bb04fa017c4cf85ff095e129c22280e3136616040d985588b03160442844438bf617e425784a705a60b2c221438d89ee0e322acc99f137605dc49844b7836606a21c6c05b008612dc253838118e60b2c2fd85f9095e0b4c1c6427d8c6e156413e805b096e267c4dd8043094e0e04304830918e60fdc0bb89468ab312dc25783510ab219ba304c05b096e267c4dd8043094e0e04304830918e60fdc0bb89d88c6f17ec2fc84af094e0b4c16580cd07191886152815e8c130d6c377458189e613d431b4559896e129c63384f70701150e11083db0e89139e2ff85fb0a86156427388aa8ab317fc2fd87c709ca203c08d87c48a8721043ca811b0fc113fe3b887e3023e1f7a27bc5fb0bf212bc25382d30596234c221c533071b099422285b4853b0eb4222407f80fe272a13ec4b7095e319c1a8405f80be0e32071c5ff0bf6038c427885909c6215a071c1af0bfe17ec62a867c80ff26ec661889d00fd0256050862080ff26b44cf842d137612bc2cb84a7088617ec16982cb04d225f413080e280b7010c2ff85fd0bf2016c0b9898d1376006c03f81bd053a145428c84c106a602543548c6305f20f6c2bd868b098a182204ac5ff00fe06f42fc805b02e60a7428c8353012a156203fc0951396016c0b9899f096e129c16e82cb00fe0df40eb870704f901fe02d898d0036267c27b86650cd601fc6318c6909821cc41a986ce89ef02541bf89ca80ff05cc02185fd0bf219946278c49044215f403f437f84c606b2071c8c509ba195204ac99500b712dc253805b06fe25b44dd80950366249c0718c66812b12dc253837d06fe1c3c26a89cb133e0d4c04a84f719ca097c4be44f79376267c1a08c67124d025625b84a706fa0dfc38784d51396074c05d8043031a088409e897c80b7267c4b685430b0213fc003805b0cde26fc3ec8095037a06a431b8665067e318c173830b0c71025625b84b305a6025427b8405015a24bc35947d9937e26ec16e82cb127e076c0e3887a8cdf1354398405b939619bc135805a8b0326344cf85ff0bf21c1c1ac851903a624fa27fc543131a267c02182dd05a60b2c2c087990dea))) (q (ReplayFast.packedGroup 6 0x7a4011812d022a19040f18192857f08f40f48023058210ac0f585228153059c0b0872b02ae12e416d85250a06100440980970fd20e24350829711fe02a215dc3fb047a059c0b0811b0e5607a4011827302ae12e416d85f1053610ac34a82c1025a1c540f580ab092e0e440af881d09e21492109c16102ba046c0b3872b07f602540ab816305a212c415f8213057608d412082390fea207c3f8859b103a0e4421281430ad2155c2b6881b08f21614389861d0b32161e2a385d08ad312d416b8592884b12d416b85690b25084e0ae811b02c202540b18213052e0a5414d87e90fea050c0bf8401103a109441085050b0e167616b82c90465161e2f084dd89ba274a282c2db0592075a212c4a905a212c416485cf0ba2169421285ed0aea342a200c4b905b61414292421382ba046c0b381610e56084c14cc1ed0531084e0ae811b057e05841398095096a055c34a870b04261fc4200881f066614dc2a385990a7b170c410440182ba046c0b08157057e09cc2cd881d0d2a1c2c37c82d1096210042e885370b1110060ae8273023602540b081630b32208420085c30a7a13943f8816909fd148e09680aa857f05842fb82998b362072109c16102ba046c25c82db042617dc293881c842705741fd80d104e6055c31a888f022105761fd816702c2055c0b182d1096205943c28723053205743e885d10a6e0afc2a385450f5203c43e582710472035c480859b0f9a07b431a867f042510ae01181e90eca045215fc4b105a2058c0ae87d10ba205843c2829907f612e416d87cf0a4e1f3415f825784ae25ea15fc16302ce1c8c0f68409048217d429b8157057d10962868d0a857f1a5437c858882bb05840b1878505320fec13a815d0f9e16f41208409057e16d42f9816302ce1c8c254815709720b6c16485270f9a07b41c886950df2161c36f855709e217b215fc095139105762de809502ba09662da89c882bb16f425a84a905ae0b240ae85ed0bd2164426a852b0b7105760b0816504b102562548161059205942cb80950bd2057412cc5690ace04320aec09509620b442cb85cf02c2058c12c815d0246047c2ce878a82bb165c25482c90bd2155c2f5816702c6180415f815d0a46047438f839107121eec28187b282bb147c204824109620b442cb85cf014a17cc215842502ce055c0b184b905b6187437b852702ba170434985bf023a1c7c0f687ba8b7f059c0b0872703da201215fc4b105a2165c2e780a50a3e12a416485eb09e217a42ab85bf057d18060b08163100e04743de40a582c2058c05245bf82ce058c291811d05461c7c3cd83910a0a1eea291c16702c21c9c1c88389100a140c3fe451f82c2058c0b2874d023a1d5a15fc2bd05760afc215842502c2055c0b184b905b6102430e86f70dc6149c0ae85bf0a3e201408e87ba84b3165c25482c9012a17ac27885e90aae12c416885cf02ce05840ab84b905b60594293875d04b2200c39f88c50ed2230c46085f304fe090420481ed0722180429186450d2a051c12dc0a7025a044212cc16702c2055c12c825b07f6046c40f88210e561b9440e475d82ce055c0b181650f721f443e787230ea61f3412c825b0dcb17cc120840903da0e4434a86018df21b940ae85bf0a3d166608d845b10410fee0b0816302ca1d7408d8752828317d4120840911ba161a04ac4b105a2165c2e7816702c2058c25c82db028605042cc873f012a0fec0f6873287f7058c3dc84b105a2165c2e788c508b609fc0b0880308fe0a942f8815709720b6c1fd86950e2a33642ab86010e67149c460460182ae05943b481670e7e12d416b83910d2610242c988c287f70584401847f054a05943b481670e7e17c425a82d702ae08d41208239112e230c448859b11820e442c9880f0aae15b445b8cd911720fec399459b89720b6c293409589620b442cb85cf02c2058c0a181410b321ee4462827f100611fc15281670e7e17c425c82db09e2149446084f503da0e442cd80948b3f193c0a6459b82ca1da40b3873f02c2200c0ab82db0592075c0ed806f0b36225c0bf882d004608f4054c0a90c3618022cdc235106a05320a0c16102c6167c2cd81408b3305840b18599014b02944044839838a13e2417c3490c9a0cec352813505cd18161ab82e905d60c2c19f8605107120ae15b850d03ba133c2f6446388c60a32073c24d01ce20a620b8118901f093c2a485948fc70f3c1e980a08ccf031c33347e18036184a3efc307072a0c223ecc33b07260cf23e3c313060d1f1624985e88f83117c174839b0c111e861a483368f3b136444a4331865e0c9419885fc8f2b135c19e478f82ce0584049477182ce0594017476b82ce05841b6809283cf05840b280cd03cd1d9644786348ebf09fc2e1475b8496090c0c5429d88ba120414e463d805e00d41d1863c8e8b00641ac84ee8e63090c0b7411383da0e4429040e58482102408980e501511c6620683f88e1f01cc151814c8e0f091468846f384820572378c01700222892051c0c501451bbe1a482e68db7104c20583068d6706dc0dc807e85f70d941bb82fb01420c441834327864e0c22352c03d06da0ce217dc2fb0bfe0b9c23282e88d170c2428b851909aa0c321cbc95b072e149a341c4cb0ec919f626b8373067119be116818c8cdb07e40b64659805e11ec46346398c7219641ad835d1765) (q (ReplayFast.packedGroup 6 0x15240c98775028608e41c74047808a058c05480210246059c0b0811f0e36166c3c3839103da17dc0b2874902ae0b4425885cf0a56011c2a3854b0f121e0426182410812113c2d2861d02860a6c12b82c0808f12c416885cf008a058c05480210246059c0b0811f0e36166c3c381ed0bee05943a4809502ae12e416d82c90eea09c411c80a50286186414d84d905821a540f5871502be13d43b981db00de029c020835103761df402384fe814b12c416885cf0a561694261404581520084091816302c2047c25482c908e211d4214842708e61e0c0a1877f01ca058c0548021023e048c0b084730efe11d40a182d10962142c022827504e21e2c3ba82cb0ba1011601080a90246047c0b0816308ea050c239877f0a221dcc14b84f102ca1d24238878303261e2412081670e36166c3c3839103da055c36f402182ce058425c82db00421c9c099859b0152147c02286010812055c0b0816300421de422980a50222050c23a861d0dc61bdc12081670e4e20142c484c50e010446054851f008a18040b0816300421de422984a902ae0b2408881210bda155c0a0412189720b6c2938161004213c405280a90a3e0114300840902c61de422981570222187437188050b7e1482088c0a902c2008425482c908e210a4213847310021ff409085070a16051c08885e90ade130a088c5e10221051e1b5899c822312d425482d109620fe429980cd0b7204441db412189520b24072c5ed0bd615cc2b780e509b2130a072c4a909720df41f6899a808b02940b080210152058c0a3804501ca11c423a88010326050a052c161004212e416d85f7024101160b0802102c61de4054851f096a0b5c20183ff080e1ffc40087f90326050c2cd85bf008a164c2ca880f0ada15143f687f3014a09e406882390542056a022c16102ce1c9c0b18779008a0b8c3fd414782c2059c39384b905b604ce1c8812081cb02a40b0816300421de422981570c3a1a4438486cd01c90486293880481cb02a40b0816300421de4229851f012a12d416b80e50a6e1652072c16102c61de416884b10ebe20242e885450ffe034c1e140218152147c0b3816102ae058c16884b102ca047423b871f0042050c2f8859b0f760e4407285cf0ba2186429b84d9024218042a285470f6a1e8c078844f0806035c348894f0d9a10bc1e0412182c602a408e859b0f7611dc0b08021028617c40b3871f072212c416880e50ba214dc2e7861909b2147c120840902ae26742c4842311b90396010809504b101ce16884b109aa1862010c1630152047425c82db0042149c3dd4021815205840b28021028e01cc099860080e7059c0b1811d0e3e1e6c03983910bee11dc28f815708120484072868e8243058c0b3816105a212c4228844f08421efc3da85cf0ba21694090850b012e0f2c49d4147815204740b180210f36059c38f84770a3e12a416884b1059217b40a385570c0210240a484510f7e174429b86f30dda0396327870e804300840548477023a147c254816305a212c416d82c901ca17b42f58557028e1804204814908a21efc2e885a50a6e0484379882b0dda01bc2cf41498152147c0b38163023a1c7c1c8847702ae05020a3c16102ca04ce2128193021903960b38163023a1c7c1c885f708ee147c0ab84f10a12143428887b300ea0484072860103261edc1ff838a81cb1024072412182c60b442588451089e1efc3da81118a7e1742072c16702c61c7c1c881ed0bee055c30e86e30a4100860b381630152047438f81210a3e02540b082bd054a051c151829f02861e6c3d68401084a1eec300839101ca007c01180210c221e4432d817f02ea14144ba85e10b3902a605484b905b60444399411588fe1882088c16501521da408a88c3081209040ae81630f72059c39f81611006055c0f683910292044413b827b025e04cc44888450c3e008c0b4882c829305943b481670e7e0584401814705460a7c072886b112e00740118707105904460a4839103da1a4c16081310c8604420a4c1ed0296052416081eb0c86096a08ac15d015205943b4816302ce1cfc0b08803012a12d40f48115047a08d411c882d112e22442cd84251182050c1c8847f066605943b481630f72058440181570a6e15242a388b711c2115c20185f882bb02a40b08803012a058c16884b909620b6c2fb85f10be62414460814311c21694292850105b90456054821303d204540b2876902c61ee40b3873f02c2200c04a84b505ae055c1608cff0c8626040f1882d0046176c45b815d0b29078e054821303d2045404a81e2842705844018163054a0a7c0a18425112d07a60b180a90f72058440182d1096209dc13f88910b0e23820f1c1650ed2058c3dc8161100612d40ab82c119fe190c4c0833302ba22dc20180d30221057629b854511c2116c2e1411582ce1cfc0f6859b118102a604a816702c2055c0b183fb02ba046c139872b0152125424d849908060ffc20488191036207c08a81930286078c0f482990d2907a625a8161047a08e43ed87f10a920cca0f1c4b505ae058438a870b0b0a155c2c885370a8a14f20c9c4b505ae159c2c9411582c2058c14a829b0fea10940a140a982c2057408d81670e5609cc1fd809502ae058c10987db004607a411e82bb028602a440e85f707220afc14a87f5084a207c08a80ab0c66197c0c94115847a) (ReplayFast.packedGroup 6 0xca2d2c16502c603ac4a5459f8bee17c427d428f83ee0a3c0dd459d86d611f22cdc36d06111666113817c8b2b006c04141a1842e06822c8c3570a75080634d869f18fe32e42d482011945162612e858689df006c1d38ca505ed06461ee80190176001c30984ef0d7e064214cc3dd05320e9c35b86bf189e19ec10085a88b0f006c0e280e28403082c100816f031e324214cc3dd0532328a071c5870416081c3398675189e318407181788b0f05bc0b8818f035e185c0bc457582de05c40cb86b2845f08bc0e7818c8ae711e453a456f89ae01122b6c3dd11ad116e32889810b8d03ee63f80fb040e116c2d0456988622fd22b3c3dd00ad15262e485b48a8f07f405b45458baa038229fc1bd06fd14f60648b8085730ae42f64537838e0dfa297c4310c1d149667a8c9a8a4709840518c871945148622280208a2310bc42f884288af071c0d64269802e097c22b4245859212c416882690489023e266808e847b083c11e450d86da0b62047c0c9011d03f626a80fc892f033424b4509819a03245ba450784420432282c0c916fd140e232850188d209b227ac0c9169112660648a1888eb19ac24c4337895a12941cd8447066d020e041861108e911e625d847889cb03245ac449b838a184432d866b0935138e26c8cf0847705041b6823b0d49137610e84dd1995137e05184738d7211cc35f44dd82de06bc0c78cce893f071424dc1a9034a05e224cc6790db1125e0648b72892b10cc19040e58aa203942a744798b021bd40cc8799031605bc0f782af0eb601fa021c75b008511d663f866b0db10ab615685ec88a3086c0b8408f88a2029c04782d90922212a239cc6108e319ec36c445b8b7a116a230c4d901f9116e1058552811f0b64228808f014d0e3e00b838e88af32fc663445184620fdc228825688a70954104445183160444086444f8502087a211c1af084511361bb836501410fce1f9837706110f0e1e18208889710bc35f86b10f3e17721c7c611071d110e05680668857071c46c442984ba3132082c0070d0a074c2bf8379020a026219cc33d06720c9425784f30265109e0668bce884b03345e64249849216521fdc0cd07f5108e19f8670884303640934407819a101a204c0c916d1101e0648b708807097c0d64401819203345b342f185e217721ffc6b109d9014e0d98052835706cc0d543fb81922d4a0fdc1fb0a4d0e46185839087db1a8c0bd43c38252192c33c43c1841e09ea1c8c09b00650e3e335880a871306f4053434b80321842199c5e909390c06056802e85bb066434142cb99560e9a160c0c916a90afe0648b4a857b0f7417b42bb81922dea109c42f04250a9e25084ad06f90a8e1ee82f885430194034846d1a1d0a7e241886685370f6c099429785120a1c14b82cf05120a1c05b80648533321c1d3429780d60e7c032428d851a01a213ec2a704f90a561328ceb04fb0aa4315427b84ba081a13cc16502c603a213bc2b70bd509d623085cc84e710bc340427184c63132135c45d08ca0cea12dc2f9032306441d54259885e31f212bc3f7060d09162238020847b09842188878847713cc19e4239807611040a3834b0f3908d609581af00d5084e30683a883d7066432c41e9807620ba0f1c4c90d15078618784de832717f419c4175804209aa055c3930155057e122873080a3002c028415d89aa09f20adc3d705d1055e00c86f08297033462c414980761e820a3c4d90885050e00d8178828300f43b5413389a20c22090c2b90f89047e2688306822711ac1804111883620da072c28f08ce173a055c39505cd02a622684a10895029e26782310319029625e8095868a0b9c1ca833880e700ec19d404787ba1f9a022c4c703c101061b98794804312d416b816702c2055c0b182d10962059404a80a90042048c08f87490e36166c3c385f70722011402084f1008e050c039829b0b9e057c3c587110e1a114413a89810d1e170c20485370b2a1e22023c04109e201140b180a90042048c0b38161023e1c6c2cd8787072217dc0ab82d10962029c02381130dc61874228844f0f161e042e785d10b4a14fa023c16302ce058438d850d0a161dcc04b877f00ee24f2020c16102ca12a41648041008e17b42b985750219011e02084bd012a0b44258861913910106022816301520084091816702c2047c38d859b0f0e0e440f685f702ca1d2404a82d10962011c2e8878b08a209d402081430b6a0a6c4e984e30efa029420184070f020b8c3bd40a582c205940b18749096a055c34786930e1a08d412085850eee1e242ab888c8083058c05480210246058408f80a50eea12c416885d10f1609d4228804502ce1c6c2cd8787072207b42fb81650e920254254815709720b242f685eb014e14bc2dc8691093e13644c0861b0b8a138c272877d09fe0d4402081690156008c3b740a5804205840548123023e058c25882d10ba21e2c13a8451008a059c38d859b0f0e0e440f685f702ca1d242548157059208e405285ed0aae029c362869319f60a5411d8777084a1e22053c16302c205943a483ff08121e0c0c98788814b02a4010812302c2058c08f84b105a217443c5859b0f0e02542da84dc808f01140b180a90042048c0b38161023e1c6c2cd8787072207b42fb81650e9202540ab8537008e1e2c22882750b861c2430e840307fe10243c087830f12))))) (q (q (q (ReplayFast.packedGroup 6 0x72600f82668323007c11b417d803e08a209ac01f0269028600f80a080ff007c03f4167861e05961a282e682c7007c01e83030b9a0cf2020c03d0081058600c82df034d0506084811d848e046206ac01f019a0c4c1f78303060e12fc06882e9029609bc1c983c50b89034617e82e680f30d5c0424075807a19f2038c61118c900a63258c9a804f0f2c2ea40258a0e00a200fc01f12f5008e0be8cc68043070c27c401f80420b5c00f80cd02ca058408382c902120fc425d82328043007c01081e70d21008600f80cd02c2059408482e905a20b241d6867e803f26ac03c8027096a0b5c16884b1003e03241ec821f12a60efc10786a2803f01d40b08165020e08c4110810907b601e4011801f02ce058c012801b047e0084038890b001624746688520804b1694012894a8043031c3338611083e19e4229802080f3009c4e0407585a20b2433f801f05da05940b084b509520fe408680d50192088401380bb095212c4222841f02ce058c668825d05ae0b4416d82c9041219e432586bd00ea22a464d895080eb0eac1d483dd13ba0efc4af4027803e05840b282450a560474013810d07b6041c05d8693099e15ac03a89ab12d6006c277881705ee1f9c34d82e318fe32542a883ab0416107c340820680eb1a4c26780c90176059c0b2830b00620ba406883bb074e1afc4b589111176254a013c11d02c205940138007021215e403a4027823a08c4110801f02ce0594013802f031e323c32e816702c60b4416d852119a206ec0b8820b040a19cc6278c9112d5009e25c82db0a4e047400f82ed096a059c0b084b90632056c32e80270f1e024403c83730a4101e60de83530462088417684a909720df4173832500420954104867305f225aa013c11d0462091401382db0592131c26a85e11195009e08e823105b612d400f82ed09720c6425482c903ba0e0c03c893d003e26ac25c82ed09520e0c16d82c9023a08c40ee84b50632056c32e82450d2a0b5c11882db034612d417684b9063215e417483bb004e0bbc488868f12d607244de40278032059c0b084b30e5a0b2c013835d12290476122852b003e0bb425a84a902ce05840b283f9023a043406a8075000e02ec06484bd0306132c0c2877101221a2c17483bb1356050448c8909122a0f741ae80190595050605d89c512a624f41ee800d03221d144ce407980f224f208ec4b509520b5c0b082c902ca0fe4119810c81a318dc487401f803e09144c480d1099a1a52068c9891356007c16b8161059205940688233021a03441ed80c705ae059c16d81650d8601d417f82e903460eec1d386bf0cf6222c13d40d789b2342a06ac4b5095205840b283f90211034e12e81b30da1034626880758d2a0912038c0250d41007e4d5816302ca007c06480eb004b09e41dd820b018e05840b28107021208841ed86ba803f007c4ab402382c2059408385430211007e25884b507b226ac0b082d10592059400f820f1326008c06880db0eb2046c13287668047083c25884b507b2031c0b182d105920594011875101aa009420f867e804b058c0b0878102ce1c8425484b10f960ea422286bf0282184c038894480470b4416b821f096212d41ec84a902ce05840b182db02ca035c38b874905d60ba40b788d100461d4c222832502821d3c03a8944804705940b181610e920b4409182950a3d007e16882d7043e12c425a83d9018e059c0b0816305b6059435183bf13261b0c48b800d01a61d2c38e87750046007c01282d30f4a2344175811d02460a6e44d8206823b12a40b184b10f521114192829b0ccd034e254816702c2058c258816501a604b43aa892d023a334422287628d4705840b187a70fde047408d88788d43058c0b280ea8d2b342c26c8520848b12a4122423f82ce05940178031031e0c2c11f46378192254400680bb000e00540ae8637099e1a4e27186928c6f26c40b3816105b60b244b386371276075c04846378c6e0d7417c86028c6f12e416d81bd039226c426385e109aa18da283c6230c0505f6628817c85f3006c0b0816518c6313c17c8c4907b6141a349c0cd0a4312a416884b105921482348c4b509720c62347c16702ca1d8439b8023104d1a2e25a84b919de0c62290c2650a411976061865c80f3059c0b080788cbb02f44a640798fca197439a80790e5119760b381610cb91a0612a80208cff0994010467187a21eac3e180a087a30f441ea80a08cdb094c32fc1f70345196623283d88a3705bc0b881950a35191620a8592833f19040c682b500fd00de0cf866d006d190e01e80988c83062c0f8818c83fb07f405c463d8562042a2b4c63d0ad22fb231ec42f08662ff231ac03b001118ce06683b2873f0e7c1734621833e05b230fc1f71021187626884788c37003c301461984ba221a30bc0c50c21183e0e587ae8c03226c330423d877e08f22fec1d10cdd17e608b863c8bef031c005838e8be708c40c543ed82e205b4105818f07d917ae1f583b8836b04fc0da45e99a0a111a2edc5270a31175629683b68ba30f9408c81068b9b11742058481014117262e482e889e71f64690833c842313cc1a382110679172617584f3076d171624180a08b8708740b7425b8d3e1afc12d4523818a148a288c0c50a210cde1ca8336847700f411d42398a6608e22e0c7c105d508be267822e8b7f133412b45bd815a) (q (ReplayFast.packedGroup 6 0x44e08985cf051605c2366c25d04c62ef2362c28b0b9d1abe192828703750ece1e680cb076519f61e5852d0761113e0b885af089d0f9e205867087bf0f9c1ef85710d5e0f9c1ef85710cfa0baa359c16703ea0cd2357c30f05cd0a0e0fb82828d17034431a466d869a0b9a2f5c2c503b5171e1e487aa87cb2254156887484771364352823b07c9139e18a80a0889b15c41e484e7089a0b9a2cec5c710ca084443f454981421acc2a44571868e19b229fc48109120cd2290c52101411476352845f00bd0f961b685ab068a0f94181451b861e0c44050826f07ea05441cf810887cb0f9405041918a6602840c885ea8a27052c1f784bf0611069e1ae869d034d10d6062807086d715c4289431d886203141318057063a1ae42e98c610a7e1472182c1b30c5d07d621d843481e703cc28d836b09920c142ce81f505d503ce1b584c901e60c142ce81f589920774245868a81e70dac26b833501e6167424085e881e70dac264830509ae337c0798335073607d42f181dc81e70dac26483050b3a103426b843f01e5046e27f811b0e5d12e6182830907ea12e214bc00700fe0a5c13d45d5832a065c03f45cb832a065c13d85a5843601fa283c52b0b96153a280c2e90cb20b9a23dc1f70a0d111e0b6816f035e082c2ea43c3807a01d4020837308be02640a8844684d709ac20980a083e70b140aa40eb84ba0f0a040c4ab01d500d601a802f010207cc23d419b83361692253c01906ba1abc22b4023844e097c011425b87ba096a1adc28119d5018603088a08687070c6368602865f0d6c0e38cbc83d30d04029c12d001e014a068c0070692328437781e90686079406886db061e0db41b48501014107a60f484bd065e129a361c26b08260f861b880a0878f0f1c1f083b0860f0c441ef830680f70dbc050405d80ba01ea33bc67717aa10cc5df4677885e10c45e546578682003c12c43c1885219dc1e04641883e01022fec145012103c637080f0886b10d405045d18ba2043a2c2c45f07fa11222b1c231021d07263e383130a8e07241824547815616da1b3c0c30c010cee01d833a83a3132c0e8416386da058a12cc0c504b1084e0628212854b0a941b3447f88fe16122a1c5330a850de61bc86568927132c2fe42b989260ae21f9c4cd07e50a6606382988787030c1e140b3874600ac2a340318e760024018803b01650e7e0038099012619041cf85628c83001c32086d6877f0d042168c7c86f7030c12e83bf03590b3e1678d0e852b030c12e807082cb1b0c0b2829486cf11fc0a6429d81260dec1b3416582ca0a72361c3ad19f91aee0e181c717450aa60c8886283ab0aa40ea826486cf0d9c05042ad89160ab230cc0c30c311ace22f8481014101460d980508d470c5c17484170061139e26c8441066901f61ad807d09cd1a860e48306836b115c0e381b50cc91a6e29883b88a4b10c429280a28d2f03dc13183be8d17129426b868a8d2b070c405801719991a4e268818887270054005861082f7089c0bd435f86d20d7c16b83930d23077417545c7800e0bba22ac4550b8d1a3e22383348d170dbc0fa4585854a16120bec17d087e0ff2340c4d9066908ce1d682328cff0cfc65a466d868a028219dc4d90c9a1bbc65083950675154610e8ccb0b8619b42a8467d87ce19c61e480a088c7019c23180688ccf12fc2a8465d861e0282320c3950746024a281c4ad0a0518f61e682e88c6f14cc17f446f807611ba304c0ab03c112be08f82f7095d17fe16985548bf30f741d344b1897e12c22f0c4cf045e190403f42b3839e19ba0e8c1d1093a0acc0c645d58006097c44345cd9492131452645c98d3a31a440a44a7861216dc25345c5890e212a02fc03d00bd072624481c88b830b8c21b451187760cfc28845ab87ea0da4181433b89b2099c171843f067516960e5818683ab0b0c16781d4855f20fc1ae8697034d06160c282ae896b13440c541f182e216bc0f884b48af309440d1457587360c621d0c4cb08f10e4e17382e907260b5a079c4390b5602841d080f2873302441cc80988ad719bc11682b5020d03b6058806681d703b4075454388820eda0f7cd0903de0b0c0ed452187920baa28fc2270fad146e0b383c9078a02841f3859c8a0f094c03f44f398f60c7a25dc48702a912e61cd80a0896b0a04154807e83c713440f1818c89671344258c189031605bc0b682af855e010a254c3c50141129e6508295029111be26b84538692064a1ccc39903f911361ca80a0888b0b5c17443d18c7a05521dfc66b0c96049a1d5c0c7040d0cf612e826317c90ce6131825d15790cc633d844a864b0b3c16a821e85ff032c1e6801e85fb134409987df0906028202ac1170bf2015401742fb890611741e2826f014204d441d42f9800e0c2425f83b4823b042408784170239038613180e0833b066c0ce807e852311bc1488d0e85ef1224173839303910a7e1da829f07710bbe29683cb003d0b7e20583f8803f007c1da42db85d60ba419f88d4803f007c2e44043803e010a16bc01f07a10b4e00f851a85a3007c33842c9803e13ca14ac01f0b99084600f8210833f007c0cf427b803e15d213cc01f067109be00f844c84cf007c3f141e9803e07a2122c01f05f508fe00f86b2846f007c1984233803e1702114c01f0c11079e00f84a683c3007c2ff41dd803e07820c9c01f0325) (ReplayFast.packedGroup 6 0x15b216dc3bb05b5171606c80a28ac70fc4053869b0b8a158a0dac35d03691b8e00682128d370fc434d46c98d3e1ac440a43f787ba0fda349c6130d3e1ac4276464d8b9219aa279c4f30d961bf20d5c1ab001632fa30fc03d06c633722d6c3cf07a6099c1b1843f19b9166e005859987ba16b22c9c2610aef10c464d4523801e148a21bc34919420f4c21b455f866e0c6217fc52d05fd156634f88808a4732fc25b4513802a31e2151c35d054504ee144813a8a230d4c0a442a9878a0aa2287cca50bf1120e060800f0b59023e04782310aed11c61dd888486630cc41f0445f87321a4a1d8c0170a1e16621d3c25f0a410de60e280c7044e1b242af42f9843a187a010c02105f22f02010c45f05f2008412b831306f21c22010c25705f2117c1d88313018a03540e482e903ca12f425f84c9077600840a586bf074e0ea41ed841f0606156424785bb0b620954194854b02e205bc0d7818f0d2a1b441138b20804305cc0ec80a900b6008413084310a461bcc4354021983e0084591445f85f218745ce43ef8cd60dfa1d8c2f901aa302217cc5110c9a03545e6831301aa095c1d880d5095e2e7a0a5c61508e1035606683ef029603541b6859b09060c0c25f82e30769035606680d508be164c00483ef0296022c28983c505f1164e06683ef02121b8c2c988730de90f8606183e088bf1c3c22f471b8866098c34646e98866098c64d467f8cfe1314571800f16f919fe56f800f16f119c63748ba4840706f41a9867e83e7080c0f4414b829607ca290c0170e350f7e144821e865330542628c10829714841ef8167019a0ca425f867102950ca606683090652002227bc14709ed04f6110813c8e4709742bd471f8e3e003400789f28cdb0c3c33647218e42003400789e68e4328440058a928e3f2a7c0058a1c8e3b2a440058a0e8e37070c07143ed8da206bc1f6424784be038a0f9c1f3048d1c5e51b800b15651c5638a89f5001e287a38ac00b001a2a82388c00b001a2a6a32fc22707d9196e4538b30893f196c335849e85f705bc32f8170848f03341f780d5048e12fc1dc82fb003d1c3e25f82fe8c3f0e0407741f3899207ca0bdc51f10da05ea1c7c38f08fb069409a438182de187c0b843078d0e2f5a123c3ef0fbe31cc1c084a30922117c06a86e283e70fbc23e80cd07de035418383d108be091c0f9811885f70bfc17d83c50a260502386c4c518851c2e02a816c889b19e4335844c8dd313145d0444d84be1ba2100c3c5089904ae0638200823704ac08d43c1817e0f02078c0f1199511ae1a282ea822711ac089402d805a170a2f9c34705d5117626785f2871705641c5416588ba05922dbc4db19dd1676062859c86cb0d942db4709982620e460b46e581561b92380c2c917b919fe66080988a13057457244978a12057424b44ed86ae19fc27646f981822d422dec039191d16e60c785bc855b16c415685b88def293c0ae8a4a8d872c9431b8af68d4b057450e469994ca0574534464d89920722302c3570fb9167630986b10fb914fe58f84c51635144618982e70a222122277cb7302ba2dd2205c15d14b90f960ae8b6c876f1a64630883e84b316fc59b421384260eec175833f04b101ee06280bd16b9009e299844109b20ee41db840b04220f24013853f00f60fc41f241478a66110426c8146891714cc22080cd07720edc1f1848a859f0f7427740b784da0b3c05b451d803632cc37e44cd81862d4a232c03d191d0b260ae8bd8804f0d142328441004e001c164448b87d61132013c441004e13dc1f3823b89161e720eec4cd09c5017e26c805f087e14741b686a5047607741814343802627fa039c59d00e504d600b834280e71bbc1a4864d026a01ca2cec03b0dde328432680a50d850ec66118839184d08462ce867c828f001c0a387d9068e0b2417482110761139e2f1879c832303340c843f786ae0b2c1dd860485b3029c118808f05b20fdc248885a88730fc427343c7887214c425584a308920f1a124c485049118363068d2287ff1f841ff445f90fa0fbc22f8c728b7b0c2c2de45fb820e17ec0854299829e0242016c21d1996056c01680f084af133418982568403080414c40f187ae03c417542998532209441945ad909a20941c344e7899e14c4066838d04621a6c27385828aeb12142d6886689cf121443385ad098510e61e588650aea0ba20cec43f08720ba40cdc31709cd00d6633819b033a002403f8187049a00d2164c53306a20f2c1e284d905921e7237ac3ef0c651bce0e28c1a8de3121c22446718dbe0ed214ec15105390f461e8810886d7123c1b5457b838e01c2151c019054501260248126849315ec12485828a2703341f78c730606144c25f830f090e19c41da46e387de03340a042478232091c371447d86ea11f2376c8a505cd19561e78ca087ef0fdc08744638076118a03dc4d7066a0d8403d43e184c2081a1b1c36307c1104e17382eb08f2104c18c45218caa1482372c09109220df2371c0cd19591b6625084a307b11ace25f84c10a2d19561e2831105c9148632a81670d660da4290465587be12f417583c507920b9c18780a106d20c22241c6d90d4905060a0810e88bf0ecc1e680cb08be120c6864593819a0472254c4650951093e25f86c50b260b3412786548d8b12fc33386c50a991b7e1e281f48db7017c36cc4bd0b35))) (q (ReplayFast.packedGroup 6 0x17a4243832e877f2c0c5838599161d0dc65f48ab706e22f820d2c675078e1a6c04087210026184c35886e1077e069436183410cee0c82370caad1562166455d43c7878e004c04086750e42184c35886bf0dc22ac43058aae8dc31c8430986c3000a189436acb5503d22f02361c6b10d7e2f3c3058bc2877f2ef45da8bb9077e2eca33ac0810e2219d235ac3cb05de2194174814707360d4425583188cf3054419741a382e2068c0b746758026020a31fca8d02562a2231ec00b010517de0098081010600340058a9c8beb02042f9c0bb05de17c606284c288930c64251840d089219f22b2c25f0537159414d459b94fa0ec450445798be217d44cb82270ac1159636a82aa8aa3031c0608a10898702f4266448184161862017c16d0afa101401742498492219a1f8c53107e2160a23ec0c30535092625184810491114e00d80131485100e1dd84de870b08640dc8170851f10b4063825f040e221c33c867518d2318437f870f0646100c2d08385037e1ad20fbc1f709b2130c0dd828f0506141c2b285b2834707dc0dd82cd03450f5611383ec86bf08fc0b640cf818e0ea2040c0810c6e033a18acce11571033e04080cf02e60c541834303802e004c50342e59872131462040cf819e1544040805f08a508ee39e846c819f1544067817301020c54172853f04760c0c06180cb0af10c0e061847c84770d7c0e4884906261b1425f83d5060610fc11d42e58b3602040b9831505ca032c0bb873d164d166e0408173062a033c17280cb0e7a2cb22bcca051516004c005860088fb309c5398b3708fa2b922a8c1730aa2020229fc03b088911f6005847d0bed033e067817301020c5429f81dd08c9154618a80cf08c914fe040845388a605cc18a846d916a3082229c73d08a511963e98bfe88a702040b983150651033e0408173062a033c183444589b2114a076c039069a03b2067c0cf08ca111417f873d07da089c61343ed84ba030c00d83ec888b033c232808102ba1114367873d1845111606183e184ba161c60943158a560f5c0168550819f0c5401680cf060d0c5618a80cf8102033c22280c302ba0f82222c0cb0d8604ac59b43e1819616245994369979a2f7438b80c50b310c560b98579060d0bfe60b812b181106965df8a33155e2f24062859a8197030c12e852081030694065808118ce069443e808106920cfc17f81f506d2082c183831507671c3461d4369978e0b96061825d0a4214fa0fac87d02e21b8437d4081834a0f34174887d0736032c06a81f506320b940404315892a18fc1f041f5834a0f34174887d073607d41e6831483eb069443e844507d607d218ac35108da17ca172c0d506d218f20fac3cd05ca18f41d9831703e90b9618a834505c9137651e84c514710d0e00b8342834b069426e47299672097c584472794c6131453346cf8036127c1ab869d18d21b3a391cc19074e2c62238c42d089a31a435e84708e3711d406186108d0f1cf460e44dd8d0e3084064873b02e616f418380c709ba30ea343c1730b7a1a1a387c42d06411a1e61083290e7a0c1a26ec25f0a422cc20d2c173034a16f426e84650d0d1c262628c3c8d0f05cc45385bd805a15e226ec68709ba1c242de84c515b21c6c606434380360d0a384c4c516551a1e34385c38e7a0ca22bccccb0b8603c40fb85788d8b111417382eb07aa066a222c347068a066c22243bf80160efa26ec4c51865069600b81c309ba1c34343825f0386005c36280e282f3070c00b86c9197218540bc81a510151b1606388b48d2b05c40b781af031e1a522d6c03d0b590276005809c888700e422140f1843a03c22f9c0c9198916a61e485f28a370c4c28d41df83be348a2b1c227190216a2287c00f0b3110662988cda842314b41e58211098611ac2f981f50d8a106443f43598a1e0af218ec0cd0ac50b6e65383dd06a60c72165c35900320f7416d82ca8c2f02f45aa44f790622ac2100c3c9088213dc11d820085e331a435e861705e21f7237ec0190b311be634f86bf0d411b5e37c8bbe86bb2b44567815d15a5017600c835d038e017441f428d8f9228ea05bc0b7051a09b204fc4cb013d1a8615e88250bf11a4e00c80c70e4501ce25e80728d230d6404246438866326a317c0a7046217ea238c4711a4517661e58ca086d3106c18c409d8022027213cc0c90c69027604e802484d7134400384d902ce09e41b486a104d61a422ebc0bf018e2d722a9c6f50871145e00a85528a2b14541b5851686e7132c07e42a186e61cea057c0af0541170617583d30b81156e05d8843085e156a2a9c0bb0d2515162198495067e08d605d800704c603dc11a812686e7074c2bf837301fe190a29dc0c3197e18ba1fcc14507310ef629d835717b10e2e00a8a5e86e3098c0d5436d8862098c2a243558436154a197c03d094a0dc436b4271894212ac1fc8140826300442bd40e186da058c345839e814710b406081c504c609c407088df065e19ac2ec85d706aa192c35e81270252028c09883bd07151a6e06682ee8cbb033434d453799fa0baa1f9c3f304ce19721bdc4310a6e071c335866906f61af463f83a901b60f8232ec2e90f861eac1f9865c82c70c4c0e4884902ce12f40b146f5819a1cea244c4a3091212440a0456d818e15b22cec357001a167230fc19d068e0c5c30f46f3894604622b6c43104c2) (q (ReplayFast.packedGroup 6 0x2b84013815d0c7e010403a81a5033a0d142d6404d809a057406e40df809200a409f83d50006162404081b1001e0f1c39e80df092e0bbc33f41b180061624040859706ba1cf406f850915da0e341e581a4827f012400180010052020409f81c501ba05740268159844e197c0a6c1af0e8104fe02480030002045612e80e281bf037c00784ee81bf2b6c0ae8ad681bb2b140078b60809b2b1c0078b62809300a40408049004e091c0148049004e16540408b5f0102175c1c7817304ba11d4325804d08ca13c4214852b01ae19a42698c7f040e082c0b881f702dd01366008ac3162a190464d40498092013400d871a809b02045ad873d041e2d72024c0bf0b2a00a41078269009220e402481c5017e0e3c2cb825d08ea04b421486d30c52192c09381250cca19a4112822302b211dc0a6813f18fe193c329859f040e1c4c105820d08fe05c434484fb035e07b40264049817e0e3c2cb80490aae089c12e8475025a198427c86d10c76192c09381250ce606fc0e081af0362056423b86e7029a05c42bc864f0ca6082c344871301be090408a8560809301240ae8bf30e7a2fea024cbf10e7a2fe2014c0490052000c0008081042203740078b6504ba032c2c380e315fe06f437a824881bb00a402482110006000419c8ac90a42038c2c38a8f037a037457742118006000412f852101c606f40e2821101020a3c1d284070e762bda147c08115ee092639d83c305750846001800104be038c0e281bd089a192c34e8521001e092414781a5042221941e5852d06562202147c00f0006097c1478ad484932a1c56280dd8dea0f0a024c0290006020406e80490492003c5b786cf0e7a0f541f68b8516ee2e1c110865d098e10641c6857507e1092619c8ad30b0e1cf41ea8aef15ba2bc4066865d098e14c41c682ef0491012604080030002001412f844d02f61484071864b18d206f41818049150600ac54b4049800a02041818003089a31a4325825f00922da2181c0030002097c07181bd02f61134634864b001e0c0c56a8acd005600fc654402b800610cc191849502520d4c19f814505ce00ac04b430384be000c147c4df0862108206ec02901021b3423a864b18d20c0c0018ac3001e01245ad40cf801e0a3c21680dd019d0c0e5b2800f159100a60618595005202043668ac316be0e3c58a84750c96301c37a8c9b08622fda014c5950d9a00a4107c0cd041d00a6040826900522d6c39e8b5c84d32afc39e8ac0841f0bbc23240298ad200a45fe873d17e900a6014844c826b005c09a886d0403097423e417b888e15920a8cb6b0e762bea002c005146e0544002817b018627bc0408201001e2862100c0d50d6a08040408269142a296c229820f0c22147c24f836684d3035435a8081060609a41ea85cc86070da450983c1149909a62ca86f682f70544002808104d205ec4f6830313d21cf44f580f303ba27cc1bc89f4860704ac4fa815d0b1227ca0bdc08102f6003c50b830314261cf450a80f303ba1c7c1bc871486070204095871502ba162438f417b82f6298439e8a5501e6077402f859b071e0de4505417b810205ec1818a13003604ac3088a1f093e1a92181c59506050d9e2058a58860705ec39e8a4309b20c0c1a1849b06ce1bda181c03d0326292419f81b308ea18a464f417b8102285c522801b0c361844627849f02f61a620a8c00502a2030c4f780810606003c510825f089a14843258c6913f21bd450a80498866012424a430381aa0c0c2ca8a5086070354040825f089a192c308801b0686284c37a864314850546002808102a209a62a880bf142d0546040854302a20004181800f13ee27b412f844d0a42038c35e826913c50c0e0008081142e288412f844d0a42038c35e89f904d307142fa871e82a305444fb89ed04d2278c070873d13d50546181815114d629fc1bc838f150217dc2868a0c82a3020412f8269089a192c63486bd14c2182c070857713f1038639d80e102a204042f486da8c17097c040860b0862326c50a430381e60e3c2fb844d060618422fbca6b0e7a297a181c0f304be113435e8a610bea2804216868d060517d634283db00ad150e0408543000217d400789e913ee27b412f844d0a42038c2c38c690d7a278c0de871f0786182c4f545f58002020450b8a211426097c226852101c6161c63486bd13f206f438f83c30c1628522a1c5430b2a27a22a1c5950102284c5288a4504be11343258576828f00340058a98804f051c013451d97fa30c43678c0e86e3184424f8370877f0e3c1df44c3976616645e442018a66051c100854287ff004c006808286d30d5c1b483fe87cb033400f43c787ca2daa002c005018619d4002c005060d0dc61c78b0c86d30cfc28e41a5915e2b7a002c081034a03542f88013034a001439c867501021c84308849f17b100160d28005010203542f84247818e130a002c1a5048e020439080130c22127c00280f317b1001600981a5048e020439080050c4a184c55980d5065f020436a86c2848f004c19780f306d2020c0098081001a1c7c55181c5048d0da6009863c865f17dc1978013001606cc29d432f81aa004c0408083001a2a6439e8a96834b17d40d242c9810217c20d2c675034a004c04087210c22127c5db86b505920da20d2c675034a0204390838f0026184424f837109ae15bc10883bf0082) (ReplayFast.packedGroup 6 0x1912009c01301022da401580930e7a004c0224093827e0bbc1d28013080d01160408b708057004c0408b548027032c049808100560354022828f004202b452a80130c01032e0228bc0812704fc0158045012619b406583f3182d032e022802b0102035414780ad071e2c62056c045005600840068a54812700ac0108004808b011405f802b00420ffc06a873d14c10116015802101aa033c51b801304262f32015c02b17de00ac02281e705fe2f02022c02b17de00ac02281e717820204015828f07c10116015804517dd01d6294817101960bea022c13f00ea131c42e85290056020402280bf0126067439140a3834208fc22881348127006c015813f02e606c41058a55001a0802022cbc10057028c01581e70e7a2fda015c0e3014601d401581e7008a024c0bc86cf0e7a2ca2049c13f034205cc01c80ad015e06f406f835301260ad411f862103ad0116040813f09aa06740228179166e04ac59240e38056028c05f80e302ba03b4006859481db1b3c53740e38056028c0f3801b017e038c00686010e7a309a071c6cf057604ac53040a381462eda06fc1430cca1aa40d48423063d028e05e825100ea04fc04080a3033a1b3c5ec40af815a00e43728c6e814701d4015801b0d9e033c279835317b2033c09f81730102028c0b681710b5e086c05740a3827e217400d86110cd6020430986b10a5606bc0dc81a9055606f412a80a3058a085c451847b03fe199c2a7851907a60f3c2f180a1052203b2067c00d146d028e0db8175047e107c2f283210a320cfc376402b805601d405180df017e033c0718c0704be113463486bd01f6077c38740fb8a422c4a071c13f034214b443283cb0b8e0cfc08982e90a9a066c366864507d219f420f83210d5a1ac407d8615198e2c5a067c0a3068600ac06780de8147020403a802b027e1574071819d180e262c60080a317ed038e01580df00ea1574067873d03c9033e60380bf0aca003452340af815e22c2015c02b01be079c05f81790b2a033c39e8b2e819f02fc22686bd019e2c92015c081027e01d40f9855d01be02fc0ce86cf0b2a00ac343851c8057006c05f825f02f61134071864b18d206f401541f381be07cc136800d017e1652136c01b017e09b42b285f684db02fc2fb844d0d7a033c53041f380ea04fc43283cb0b8e0d3422482e881bf037c5db40af858e02ba06fc1e7059201d40f981e701be020400d813f0c260da434f86b1102a2c240ce8bd883e701d400d800d03ce28dc136827303e62f62139c6cf17a109b6040813f033a09460bc8b08833b02b4351819d0b820b9a0cec039069a0d3c14e80a08197162c072407580ea06740148bc280eb067403a8029177101d6014801b00ea03041d2819d156a1b3c007859917c22f8c0ae80dc80eb00a40ce8bb9027e02042f980050036067455a800f0c261a7c09f8bcf0a5a032c03a41f386ae181435486ad18c6325417a882504e506760148bb703ce067406081f300362f041ce80dd0b321c020f9c00f1565067601481e7176a2ac45df801b001e06720f3c69b027d07061a284a9009905ae128816a8293003c142413f838204fc1838029050600ec0408349194211bc0c981630db207cc2568469029201ac0d781e7088606fc0098239801a14ea0f3c38303ce09b209fc13f04720c1c01482830036020416f869d08e90b7e01d83490dde064c18581f30a220bd211cc2ed05060c1c014803b01020c0c26c82390882118466e87d9091e142c16f838286070c1c0148283017e0204181852104be0eca181c65b05bf0b7c65041a7834e127a16fc3c50b520d241b181490dbe02c423140df946e037c5e642bb94e6057453740df81be2f7a0a1cc4f18c6006c17a85b902850a0e194828304760c1a141c28301aa11940bc855d0cb50a3e05f86d6850700a41834269801a003c4f44259948e002c56142299a0a08a2129cb67001a294a124c06701660b9a0f6c00d0b31051e0a381ed142d06c60b881b102dd0906055837c844f33b408c42258e320b7c17442238bde043a108c00f001a27da106ca1303ef002c54a41f3865634140b1c53705cd02d60b3831302c6212428086a3082e00dc05a41ed828e003c4f641e5803613f20e0c0810381037e00980de83832de42628b7c837f29c42628a6c8363039412982fa81bf030400688bd01bd067605e81f282b305c4141816e827704ec1c04151801a27ba057c03900fe08fc057413f81aa119209ac07f047e188206ec02901ba2acc040800f16a90376040802901ba17c45db801b0c22127c5e6859917ba0c1c2b78bd881bb00a404080dd157a2ac427b8aad155e006c3f080df8c1a1ac41dd88830e1d037606e80290592006c30386270fc20cba06ec029176d029656e800f16ed012606b84d9007a02940c985ad0091032e1778865079602ec17487e1062e05f42ac407590ca0f2c2c2888080c316ac133404d85d60ba418b85708093187c1744029800a00a401082570626058c0f280f301860124000804d0cbe018435185ab0ae10136026800f01962a32026c08101962bf2024c0c300920ec4545822704ba20e436881b316750126061813504b100a60248003000205640248003000200a40e28114805300a402480df06360204026800f019601d40ae82bb02a101d657e85050e75013604080290092013400280df0196)))) (q (q (ReplayFast.packedGroup 6 0x1ac438186c90c961bac0cb81990c8a03d45bb8a6b02bb005400681a081eb10cc24a85a30b42049c09488c3054a1164274827f0a72116a029c05301ea02563cc81af09021b72029c0f5034e05dc0ae80c90176014c52a80150296068437c800d16d9014e003844509b2032405d8053002a052c0d0825b0e29014e00384d903260cfc04a8445017611d412e86290c961bac0df81fd01ae1f240c08053143629e453b89f107ba129c0968a070bfa0492029ca1900a627ba0d3c0cd14c205dc07a8015034203340648007001a051c2228400834302ec041417782ee03340d08c230f92033423641a182ee03342038a61001a145a0cfc0150dc505de39e80f582ba03340cf80f502ee28fc51a8591051a13720bbc0f502ba11e42658177077a2f720bbc0cd17a605dc21340af839e02ba07acbc1033e001c2228a37005f06643cc8581005e342407a8186833f03345e6815d002a032405d8bdd03da2d520aec0cd033e2f340cf84cf08f228dc26784e3033e05740648bc1002a2d542ce8bd8833f029c0de84cf08f20574271819f0e7a295400a8295001a10220cfc0cd14c209740d6866b18d2199463180c9019a005414a800d16e613b4200419d84ba0044006857a83370974098401f814e08c40de801f10aa0dfa00fc43100ae168c09483db0ba6051400f810c82fb12442468132806712bc18783111a0a00ca0bdc073000e0d243778337082505d605d826302ea049a0bcc12d03661a5a0bac6470c921ae4356855a82e710bc0f483410c4a1a9c190413f832a05b2026c71d009a04fa0b5c2690419059e13481f682cb2efc36b872109850566008800b0b4d055616182b1033d050e34d8670827f003c4f241358d360c1a091c44f18ce1abc0ac411b823613fc3c981230f2d04ae1178040823f00145c4411580f231d407b40ed849a092c18040e3881e1c9408f403384520bf200fc2e10231006e06685330c6e0bbc00f8009079200cc252803f069a0b9c1d180e3037203b40668533003e0f24019834d05ce0bbc1b980fb0c6e05bc13d81110ad6006c25e8165055903b610f82c511b5038e0b885af07be01b200dc0cd0036218a06fc6f302a9037600a8200806703340c883e30065032e00a8598817b031405e8b46816f041c08785ef049a05aa034c1cd092601fc11580688147073c14c408583b617ec16282b5044501a626584930baa062a026c01d001a1c72020c7b10b960d7a01bc15902260a041ad8265030e053c0cc8398806714cc15483b480632174015c005099602145ce80b70062131c265802b05d20bac18b8347049e19c2015c031097a00dc01583cf07a600cc2b8868e806700dc01581a1099616f41dd846f0062028c03484c7094a00cc0b886210416086c03f85e70bb606f444f8ba70bf21ae435f8c610cf601041d5833d096e0ce2020c37f172500ce25284c7006e0684322802b08de00c425f84bd01ca07ec10d81691a12101428c8485066a0b8c0194037899619c2018c4cb019603740188d05087e01340cd82e7068a099c3384031897e132c25e804100620ba402688a506de178c28c81d50b7500c625f84bd01be00dc01885e30d89037e237802b079e1a042b885e30b6216ec2a58158806300dc285868119ba0d141718659000e105c0184037897e11bc06f84bd01c61b1407682371a0a058c1ec8cfd068a105c01b85db01f616cc089c70503e205b207dc747112605c2076c4bf097a16c4233879c81c7128421f879c81bf0ba4175804d062e05f41a384e680570d841b7802a81bb132c0428b9c819702142658b9d016f02dc265846f155102de26584c700d2028c06280cb016e005451440cb972228bc12e801503562eb205bc599001628a2056c0c708e10216034873d0109028e26584c9172d024e0728170810b132c5c640818b7a19c2034c4cb000a2e7a024c0c3018a2e2a014c0490ce1008e51689fb02ae10aa00dc43d07a1005e2198263010a080c1bf401380760d2437780b300d100160148005002604fc040801700e6024a00bc013000a14fc0f380a3015a02dc34a81c30416006c0118c29002e158a00dc0a3003602045bf8c45017e0e9a05bc0a3005202043948247162a161c59940ad802611bc00240a38036004c002813f01020cec0398ca10dde17641dd830b17ba2f345aa80c1059e2edc0e480e100c1024e0e480608053004c002868b000a004c09f86550102176421b86ef067600ec2af401b8052095c0408013027e15bc04981e716aa2dec5af8b71038a006c06381148127004c002853f012602fc009813f0ade001401480810dde10dc18580a3015a301c1d38b14815b006c2c381a70e51028e61f83a71665024e5db8013027e15bc5ec81c5000a2f5c014808102e60d2465086ef01460f4c21b86ed06160b0c0ec8b09055e173c27584e1111100a6009813f000a0204014850d00c300ec1a48ca102ce0f4c05b40298026001429f80050026079c09f803b0dde19542af4005810200140148b54804f10c432586bd0b8a049a002c029004e04fc0098005008b059c424831300c100ae133804c804f2edc00d813f005600140408013004e17c406e80491566003c1b8402b976e004c09f856f003604fc00980050056012404080270be22acc00783be80570374013c13f002600140d0852d10ca0f2c01381c1022610ec2a6867d07d2) (q (ReplayFast.packedGroup 6 0x12bc08884d10c3a00bc05d806500d609742368c2316e229840068131164a01ce15985d50082086c28d82d3015d01ae017842480cb033402884b3032a065c0c784af0616187401780bb0926041414b80a680a300bc00b80cd17ed00be00b806500d6300400b806b00ca01cc064802f000e028c26b82a103260cfc058816700a22c0c5798a87015211d2058ca31142627a423a8269015304b40d9886080a302ec0b380110c22181c23a862700a22ab2051c06500d6028c039c017019a04ac039849300821192039c01717761cf45f8406b8192001c30e84d1095e12cc2a383110222065c0ca806b02ba010e26882b3008602c2035c2d9019a12cc0cb80e3019212bc088803300ca001c03585d500e6041401b80d680e701940648073015203cc59940a995ee2a2c0b98b1880e712cc0c784af0616187403280bb00e603cc07b80650c3a12bc18584b3031e01cc07980f480e702ec537809d15c101ae2598195032e063c06484af02220c4418584d10a8e1874161822d092609f415981550cde06ec38f810d056e05c41ed83f50416087c13382eb067e15c42a4806b0eda02a452c406b96822c341988b1c80cb005c064800701b201ac017813b014a019416182c7037605b40398b1509a200cc13e8155151606cc08d4073839e053c1cc406580d600bc06c8017019202ec003806500e62c545db8b5f158611d412e812d0c9604941fc86ea80e700bc05d80070c56088407f845f1612034c5454065819a01ac05284f10192044c03981cb00ca01fc16c84af096600cc071811101af146c25085ed01560b4c2da80e109b633bc29a80af87a61552055c03305b2033410d828b010f16d429a80e10b6d01ce0ed81ef027d01960de806b014a00bc0e5807f0afa06040bf8073010e019410d852905a60d541e980ab08260d4433c8266815714a4035802f09e21294055839f0202160c13b80d70147005c0648b5f158605cc5f74065819203342808065095a0e6c0b14087802e119400b806b014a191410d8507180a0db4603407380d6029420a807304360f3c2ff4073802e1f4a035c0d909e2005c05780ed00e6010405880430145019606480cd06321402021c27b000e134425784b300860c442ea828900d601941a78087097102c613d8041000e028c26884b30c5617540b4810305120c24035834f0489028e00b846480e7032400382c5045a0acc0e780a3029e134403980b10132090415381e10946046408640ed81da034458c858f161103b6066812b022902be066861d0dba0664095811501da02bc1af411596061cf458840d9802e033406c81150c3a04ac5db873d17dd045606c806f0192001c08a84d1095e12cc3368311032e0654088815d852e08b40aa810d07ea028428187aa822b036400b80cd02560454521873d146104563c681148257001c222817a822b005c06480bb176606745ad40d9802e03240178115031e036418584af148e059c00880bb0c22005c23a8bb6822b00bc03784f1019205b40b784b3035e07bc10581870442045430c8a30822b02ec0b380110fae2eda06cc02f002e02ec06c8115148e09640cd4115817628c404e8aac81b300bc26880bb01b209ac07a80f7813a2acc2c78acc81eb28dc2c78a5481b3032405d80d9013a15cc51b837b0931036605d8a9b15ce0dec55940a98176004404e8213159d029e5928ad5013a2982038caeb167e027453d405394362be404e8a9c809702ec51c8b0b013a2ad200fcae914ee027459d40178096033402982ed002e05ec038802f014a02a426b80a70996098406680c9017600040a3844d08e60b6c00f40a9819a005c02982ed02f6012c052802f00e2098406480bb014e051c38f844d08e615b400fc64b003e1c52053c0cd002e014c176817b009600bc038847504c2033406480bb0c96029c00a8610814f298450c857713dd029616a82cd037616ba038c04b04c6012c066805305da005c0bd8425086200bc51b8ab30a260b02025c0cd002e014c176817b005e012c53a853d005e0844573801501760e4c065866b00e211d45f2407181760c14291838917d5012e06682ed02f6032405d8bd5185a2b74052802f04ba06cc53580150555005e00b8053019a012c0388bd509ca2f2c5f584cf08f2067c52040718096005c06680bb04c603640548bd307f628d403880a681b3012c00b84790f32132c26781af17ce04545e440a984c6012c00b80a9147e28cc05387f7037a0fba054c04b002e0054054800d058102a6109843507122f22025c01700a6032405d825d0096113423986eb0c96065c0cc80a90e7a137c218801f024e2db452e80d9002a0682054c0cd01760974029801700961bac0cc844d18d2192c06480a9142e294c53486e90d2227b4501812b0e4d02a606680c90176005446785648097097406680c9017602a461a8b77099e029c23c81bd009629aa054c25d019202ec39e86eb183e2dbc0cc80a714be01c60de804b802a00340384017819a014c05480bb002e012c0a5847304ba1bac0cc80f50df2159c1c540f581920334529815d16cd012e066805301522f0400bc053017603d439e83dd059616443fb876d0bba19ac19f86b70d720b9c63186470d560c2c15e8015002e2fa41d08a40802f10bc05d800702ea03dc00b854500962a1207ac557084a014c02d80cd019202ec0a5847504ba) (ReplayFast.packedGroup 6 0x1ae26880170035016e008805a80d3184c35f869f0d422ec2032c3db00bd004e032801317dd019600388bf17ed00b6078866302b600b420d834d0631016e06087d480272edc02d8033000e0974032807b0dd601a414d816b00760d2465080130492140c0dc8d0e80d3291c0088b1480cb09e400d846480b700145cb819902de05b410581af0c322eda02bc057006628dc02d82dd17b22f045ee8591176d016e0028b8c80af001c5e64043800e11b201cc5bf08ba04440474031894a0ff4209401b87ae02ea00bc385096619b42ea82d100620fd41168050800f04040748007099603f400384cb08f2001c0348017043207d200bc017000e01a42be801b07c600e41668009023200fc00d83eb007203640524017800e124c0348385002e09ea00dc00700d20b3400d80570c6612c4021817f00be0f3441440438982001c0e680428073001c0e6801b03a600e402b84c1008701e406b809e8073001c0e9857f061a0fac341809f0036130404c8876803708cc00d80070012016c01c803f03a60b740328121090e127443384c1190500e602d8007039a00e416e811703d500e600d823300b601ac00384cb031a06240348219001200fc1c08043006e03e41d788670122129401c406b800e016c004801b03a600fa02dc23300361a6c13a805b009e001c0348493037212ec029806b01aa005c2ef80a881ab06e410c81370525029600384d7013f001c0e883328037001c04f83af099611e400d800880f3001c265818d09821acc1b5849c802f001c26580790afe11e4249818d002e1d6c05b80df015501e634d8243043e0a1c00384cb06e611e403c84c102da07fc383851480f3001c34d8373099611e4121821f050e05b4383807900ae21dc18683eb0133001c0ff83e70a320e5417b4079800e027c265847906e60f9468280e7075a1bc40294039812e026401c81fc800f0354003820e8037035417482eb08d60cb40778318800f04040038079091603a400d405d80ba0e441574079820203a434d800701fe0b941d9865b036a097c1834007800e00cc07f813501861a6c1d980790651001e080804f0d3614cc31b80f7014a0f9400383c901f603ac081882903321e64082c5811a12061a081c07100be0ae41d685b481d714cc08083e5079204d41e28191094a1a6c07d8637000e03dc110822d0c6217b425e85b508f2107c1d68087028a03aa080c005028503fe34d8709186d01e603c8c69089903de00285530285019605480870956128c032400f801e054454d400f801e002c50c40ef881a18ca076c1cb039e01fa074c4390dea0c72020c4930081038e3a186cb013903862a68555097e005a06dc22b045a01fa06cc17f0155035e252852681a7069400581be81a302045a540cd81022d2205ec143017900a60148670800f001c09140c9800e122205bc007016d021600380848177001c17c40b5800e09c2058c0070c5d02be00383d0806b001c01a40ab800e17ea054c0070281029e00386348147001c2e8409b800e15aa048c007053d021e003811c80e7001c6924071800e041a035c00710e50196003880c80bf001c0854057800e0ee2029c00702110146003810e809f001c6334043800e03a201bc00701dd002600380088067001c39d4031858a0552014c69b0061009e0028b9c803f0664375401782d2062c0c28188800f001400b8007019a2e7a003c007000a007a003c005002e001c01380d1005d009e0198005000e005c06480cd017609740528aa9004e19a463f820704160bec02280b4804f001400b800701e611d4325825d060a0afc5d5859308ae2ebc02f8b00803f005c5c64007806e007c0148005004e010c00384448087010c02780171551013e23a864b0c52097400b80bb000e003c0968c9b0696049420f8b01028a107419f8c9f009e06bc04d81710122082c0de804b8d82081a021c01709e9009e01484750c9602ec12e86eb08e6001400b80c9004e2d3c21884df00ae2d2c09483bb07b605141748ca102222a4408681b30279009e0148005002e2ea40a5870308ea192c12e80bb0862137c11e80270b461684093812906960a9409780db0ca218644c084eb08a900a60028017019202ec5a18b8f00522e4c2188043077632840bc8aa48087098c21880bb0752149435c8aa50c8e31841a482348053001400b8b8f01922d0c05d8007088a1364552819303660cfc0a480150032288c0148b00806f005c0028b8d0067001400b802f8e7a2e7200fc005003e005c08f873d1729007e00b811f04ba0324003800508ea2d14314864b1732007c55381b30b26326c64f8b9b083e0cfc208401f800a047c00384451942100c5cd4017803e00bc00b8bfe803f00bc06680c9000e0b6426884af096600cc088819701c60194051801f056601442ea8043006e146c25085ed01560b4c043401f803e12cc0ca8197019212bc088831109a2151c30e800702b9007e16c80a300e212cc0c784af0616187406480bb003e012c029806b00e60dec1358a7a80e312cc0c784af0616187405d8b3d16162cec12e873d02962c6c381826b01a214bc03840a3896606540cb818f095e0c2c30e80c90176124c0798105052e012c029807300d61cf458d40738b1e295a035c0bb001a00440414065819a00bc61040518966065c25784d100e500be02882d9019a12cc0cb80e30192))) (q (ReplayFast.packedGroup 6 0x288c0658b908013055c0048b01007a00ba008c007000a000c5cf8011041605c40d7800500060054019802e802b0bb40018b0100461a4c0658bb080230014001800f00222c0400c869300d100460028003040200540198a2f145a16445ce400f800e00145cf8003800605b400881710436175400d87990f6200c404d84cf000e003c001816d002205c410d85d500361e643d88031002e02dc02f81530449000e0018013001f00e40084003800e006c2f8801f002e00b400380350032000c012802b003e06bc00d800f00b6299438f8598806b000c01284cf003e005c0168a05000e29840198a5505da1cf402b402d83320412007c0190856003c0cc805c8007001c01284cf0056007c00d801d002a000c01680a5000e0bb400d86070c261aac34f803502ca01541ab8bd10b322f9a01ac01b0066035a016c1af002a14ec001c007002a007401284cf0056007c0d7801b0006051c005800d0e3e1c5404883f7150600cc54b4025802211e400d802500de1ec400b818b007e0632012c479003600443d88017004a00240c5818d006202240384025800e005c00f801b0be211e40d7818d037a06a43358a8b0726281200fc01f061601cc173401f800e00940b484b3002600443d8823f036e013c0d7801b002e010405381870be206f404282b50352014433283db18c60bcc00f8638804b06e4008804f003605bc01683d300e60b9c05980251a1e019a012c0110072001c008801b0be200ec03982e7061600b41dd86dd0f6205bc0188017009e06bc0098043055e006401280350cd606a40de818d097e00ac267872501ca30ac6058059185d00960038013009e1b740b7818f003600443d880310076010c00c82af0be2005c1ac8053004a016c0c681bd006e19340d4405b800e00ac2678a7c804b006400680bb02c201dc0124053809e006c008804101622e0a021c007003617c400b8043002a014c1ac805b001a02c457e405b80ca0e1a029c007160e08e457a40378dba295201ac007003618442e48252805b01cc175401b8022198c1eb8ccb043a006c0318036802300d4008800903321c2c016403f806202aa008c007060e11b400880a70b850046003830708da031c01a865b037e00440698082806b005c0278009006a004c25a862b095e0c3c0cb80ed011a04cc029821907020fd401f4053806a004c00b862b0012022425a81970c3a028a01ac01700a600d400b857f0066013c02d80330652001c11d4053802e15fc019804f042a014c02d806b041608642f0806d00f2001c39e872700162b5203cc0070002030c60b8a5508ea11cc005869d0d422b2a036c06d01ba2952036c00700f6080400a872680d7013c01980170afe0854029805b02e206bc0df80d3002a14ea02dcbd9062a2f1c26e800b06ae005406c84f280ab0bd418582e7067e0c7c5e040538332160403c40358b021b7404c82c50069010e0038a0314021cf44fe4031822220a4174402d800e005c23c86dd0132150401583250bd5005e1188007002e013c004803300d600b400d85f1007208b4009804300ae007400a872100620594279808901160d5c029802b0d06073442e81ff011e1acc0494053800e2d5c55b8bd10cae2f82021c007045a005c027802d003617c411080bf032a023c06a4031800e00b411680170072013c00d806b02be00cc021857d0436060c16980310aaa08940434043800e005c0168039009e006c05a822d02be03b42ea807f02da07e411380970c12014a016c02d002612bc00b861d09a212cc0bf860f009e0d9405c83271a260024045831104de0ddc06d80a9043204e401fc2d7006d00b61838007002e00cc04a802d002a1c9c39e8a54805b0884061825d041219ec060401f84ba007a00bc007008600fc01684b3032a063c25780b30616187401c822d01b6005c0df846d034a031c04e40178966065c257830f06221874268801704f608fc144806d069e028406484b8808700b401c865a807f2c2401680430012015401f861d09a2005c052809f17822d5400881c7001a184c30181310d6218b403e4055800e00b4021861d09a2015400b80af17a228ec5e28b5700b6112a057c02d095e12cc2688017022206541cb817f0c3a078c1ba8d13015d01560168043007e0022021c4b3031e12bc18580090c3a03cc01d8b09008601540038a39179e2ad4062809c80ab06cc5594043808620fc3328623146e05645594043800e2adc5e88a3b018a038a016c0070026010c016800908f2066436e87990056133c12181af045a015411f85f11612006402e8be7156e2f442878b56805b010c067802d060d036600380c51799033e11880cf0086004c06bc0070c2e2c245e686fd17b9033e0218307008600b40678b548087010c05fc16d02de06bc2404043844202fc02180d5829a05c2021c1950086086c06d4043817e004c06a820b008608b413d4043802602fc06a820b008608c436e865b0032034c2cc82e481ab0884102867b0cb60064060c00708da1be411882e4817f02fc00380c708d902fe00380c7017e00b426640bb86961faa052c0070be1027e00380f514c102662c0821f0db902461db82a2811f1ec42d2407b85e211d203cc0ed030d01ae32284150f621632016c02d003500e625984af00d604440cb830f09a200e404d86450baa086c0b882d301c2099c0be83f500a5) (q (ReplayFast.packedGroup 4 0x32000c003000a000400381dd175200cc580825701e6002c2de801500ea02f412f820b1746071c0254007814e00240038013000a000c0198b0100320124008800500062e3c23a882301a100460098005000600cc5808019000219c42de856f0d76148c5a44009800a000c55440018002004400580050026002400185bd0066018405e80f3160200540d1820b1746071c12e804a802b00140018b8c8023000c0138007000a000c5cf800d8e7a2e32004c021000a000c02286708003000c00280090002003c0068b0100320044013801507ba2e3402383490ce22aa42de8483169100560018005174d0046004800500060b2c2e4847517210036007801d05da000c02b80330e7a009a005c005000619c2004c007000a000c0244001800e0034000800b000600145cf800505da000c004800500061664517801108de01ec5ce4011800a000c555839308e9002e0038003000a0052000c01b001a001c0008003000a002c513801f145d002e00280010006002c0078011003e2aaa008c005000611bc5ce80ad00522ea2006c00700060014008801b173e00040028003001a28bc516804707ee009c1a48a2b002e0132006c001000a000c006801f01022d3200fc14b0df1006e00280031446003406640178b7a1b1a008c007000a000c00880159716) (ReplayFast.packedGroup 0 0x1e000c0008027000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23450 : (runProg 6 (evenMask 217) (s23450,get4 s23450 0) p23450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h13 h21 h50 h52 h66 h67 h75 h77 h82 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5262,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1255,Z6740,Z1255,Z1255⟩,⟨(R u48 Z2254 48),(R (R Z7783 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3317⟩,⟨⟨Z329,Z5574,Z329,Z329⟩,⟨(R u96 Z1546 96),Z6883,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3572⟩,⟨⟨(R u75 Z551 75),Z5887,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1808,(R (R Z7101 u52 52) u116 116),Z1808,Z1808⟩,Z2818,Z3870⟩,⟨⟨Z969,(R Z6524 u89 89),Z969,Z969⟩,⟨Z2027,(R (R Z7282 u52 52) u116 116),Z2027,Z2027⟩,Z3050,Z5066⟩⟩,⟨⟨⟨Z152,Z5305,Z152,Z152⟩,⟨Z1360,Z6763,Z1360,Z1360⟩,⟨(R u13 Z2302 13),(R (R (R Z7818 u52 52) u116 116) u118 118),(R u13 Z2302 13),(R u13 Z2302 13)⟩,Z3341⟩,⟨⟨Z357,Z5701,Z357,Z357⟩,⟨(R u32 Z1579 32),Z6915,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2472 112),Z3654⟩,⟨⟨(R u13 Z631 13),Z6068,(R u13 Z631 13),(R u13 Z631 13)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7150,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2865 u52 52),Z4761⟩,⟨⟨(R u82 Z1029 82),(R Z6612 u118 118),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u112 Z2073 112),(R (R (R Z7618 u52 52) u116 116) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3130 u53 53) u57 57),Z5114⟩⟩,⟨⟨⟨Z247,Z5455,Z247,Z247⟩,⟨(R u32 Z1432 32),(R Z6838 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2338,(R (R Z7840 u52 52) u116 116),Z2338,Z2338⟩,Z3436⟩,⟨⟨(R u1 Z415 1),Z5743,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1642 32),Z7002,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2515 113),Z3708⟩,⟨⟨(R Z721 u77 77),(R Z6152 u118 118),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1934,Z7169,Z1934,Z1934⟩,Z2979,Z4860⟩,⟨⟨(R u21 Z1159 21),(R (R Z6662 u52 52) u116 116),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2159,(R (R (R Z7706 u52 52) u89 89) u116 116),Z2159,Z2159⟩,Z3165,Z5147⟩⟩,⟨⟨⟨Z289,Z5521,Z289,Z289⟩,⟨(R u13 Z1485 13),(R (R Z6863 u52 52) u116 116),(R u13 Z1485 13),(R u13 Z1485 13)⟩,(R u112 Z2377 112),Z3512⟩,⟨⟨Z486,Z5824,Z486,Z486⟩,⟨(R u96 Z1658 96),(R (R Z7023 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u50 Z2747 50),Z3830⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6408 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2006,Z7261,Z2006,Z2006⟩,(R (R Z3021 u51 51) u57 57),Z4971⟩,⟨⟨(R u32 Z1203 32),Z6712,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2218,(R (R Z7723 u89 89) u118 118),Z2218,Z2218⟩,Z3248,Z5213⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5266,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1280 u17 17) u57 57),Z6744,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R (R Z7797 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322⟩,⟨⟨Z340,Z5582,Z340,Z340⟩,⟨(R u96 Z1557 96),Z6894,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2432 112),Z3614⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5958,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R (R Z7122 u52 52) u89 89) u116 116),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2828,Z3878⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6578 u52 52) u116 116),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2039 48),(R Z7579 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3078 u52 52),Z5070⟩⟩,⟨⟨⟨Z164,Z5345,Z164,Z164⟩,⟨(R Z1385 u11 11),(R (R Z6812 u52 52) u116 116),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u13 Z2310 13),(R (R Z7822 u52 52) u116 116),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3378⟩,⟨⟨Z378,Z5720,Z378,Z378⟩,⟨(R u96 Z1600 96),(R (R Z6965 u52 52) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2476 112),Z3663⟩,⟨⟨(R u13 (R Z644 u5 5) 13),(R Z6084 u118 118),(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1901,Z7154,Z1901,Z1901⟩,(R u113 Z2921 113),Z4774⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6628,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z7622 u52 52) u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3139,Z5122⟩⟩,⟨⟨⟨Z265,Z5462,Z265,Z265⟩,⟨(R u96 Z1446 96),(R Z6851 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2345 u77 77),Z3446⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z5748,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1646 96),Z7008,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2613 113),Z3760⟩,⟨⟨(R u13 Z739 13),Z6168,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u98 Z1957 98),(R (R Z7221 u52 52) u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2988,Z4904⟩,⟨⟨Z1167,(R (R Z6670 u52 52) u116 116),Z1167,Z1167⟩,⟨(R u98 Z2167 98),(R Z7710 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3190,Z5168⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5534,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6867,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2387 112),Z3522⟩,⟨⟨(R Z506 u66 66),Z5833,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7027 u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u50 Z2751 50),Z3854⟩,⟨⟨(R u82 Z920 82),Z6424,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z2014,(R (R Z7266 u52 52) u116 116),Z2014,Z2014⟩,Z3032,Z5007⟩,⟨⟨(R u32 Z1218 32),Z6722,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2227,(R Z7729 u89 89),Z2227,Z2227⟩,Z3260,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5283,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1329 u18 18),(R Z6753 u89 89),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 Z2275 112),(R (R (R Z7803 u52 52) u116 116) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3326⟩,⟨⟨(R Z347 u67 67),Z5603,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1561 96),Z6904,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2436 112),Z3618⟩,⟨⟨(R Z588 u11 11),(R (R Z6006 u52 52) u116 116),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u98 Z1846 98),Z7137,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2833,Z3882⟩,⟨⟨(R Z1010 u18 18),Z6588,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u48 Z2050 48),(R Z7586 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3101,Z5077⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5414,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u75 Z1406 75),(R Z6830 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u13 Z2314 13),Z7829,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3393⟩,⟨⟨Z383,Z5728,Z383,Z383⟩,⟨(R u96 Z1604 96),(R Z6985 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2480 112),Z3670⟩,⟨⟨(R u13 Z678 13),Z6096,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1912,(R (R (R Z7158 u52 52) u116 116) u118 118),Z1912,Z1912⟩,(R u113 Z2933 113),Z4812⟩,⟨⟨(R u21 Z1103 21),Z6638,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2130 u97 97),Z7628,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3152,Z5139⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5477,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1456 96),Z6855,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2351 48),Z3462⟩,⟨⟨Z471,Z5785,Z471,Z471⟩,⟨(R u96 Z1650 96),Z7014,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2617 113),Z3764⟩,⟨⟨(R u75 Z768 75),Z6206,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1974 u118 118),(R Z7240 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2996 u114 114),Z4914⟩,⟨⟨Z1192,(R Z6684 u118 118),Z1192,Z1192⟩,⟨(R u98 Z2177 98),(R Z7714 u89 89),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R Z3210 u118 118),Z5185⟩⟩,⟨⟨⟨Z305,Z5541,Z305,Z305⟩,⟨(R u32 Z1520 32),(R (R Z6871 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2402 48),Z3533⟩,⟨⟨(R Z511 u66 66),Z5855,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1783,Z7036,Z1783,Z1783⟩,Z2787,Z3860⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z6436,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z2018,(R (R Z7272 u52 52) u116 116),Z2018,Z2018⟩,Z3038,Z5058⟩,⟨⟨(R u96 Z1232 96),(R Z6726 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2231 75),Z7772,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u48 (R u32 Z3274 32) 48),Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5293,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1350 82),(R (R Z6758 u52 52) u116 116),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2285 112),(R (R Z7807 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨(R Z352 u67 67),Z5661,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1575 32),Z6910,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2461 48),Z3645⟩,⟨⟨Z617,Z6022,Z617,Z617⟩,⟨(R Z1869 u116 116),(R (R Z7146 u52 52) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2837,Z4745⟩,⟨⟨(R u82 Z1018 82),Z6600,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u112 Z2065 112),(R Z7600 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3108,Z5101⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5427,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1425 32),(R (R Z6834 u89 89) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2329,(R (R (R Z7835 u52 52) u116 116) u118 118),Z2329,Z2329⟩,Z3399⟩,⟨⟨Z405,Z5738,Z405,Z405⟩,⟨(R u96 Z1608 96),(R Z6989 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2485 112),Z3701⟩,⟨⟨Z716,Z6140,Z716,Z716⟩,⟨(R Z1920 u97 97),(R (R Z7162 u52 52) u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u50 Z2957 50),Z4822⟩,⟨⟨(R u82 Z1138 82),Z6652,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z2135 u97 97),(R (R Z7700 u89 89) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3156,Z5143⟩⟩,⟨⟨⟨Z281,Z5501,Z281,Z281⟩,⟨(R u13 Z1476 13),Z6859,(R u13 Z1476 13),(R u13 Z1476 13)⟩,(R u48 Z2362 48),Z3503⟩,⟨⟨Z477,Z5807,Z477,Z477⟩,⟨(R u96 Z1654 96),Z7019,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2724 113),Z3825⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6216 u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1990,(R Z7247 u89 89),Z1990,Z1990⟩,Z3005,Z4930⟩,⟨⟨(R Z1197 u85 85),Z6696,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2185,(R (R (R Z7719 u52 52) u89 89) u116 116),Z2185,Z2185⟩,Z3226,Z5202⟩⟩,⟨⟨⟨Z320,Z5561,Z320,Z320⟩,⟨(R u32 Z1532 32),(R Z6876 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2407 48),Z3560⟩,⟨⟨(R u75 Z544 75),Z5865,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7048 u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z2807,Z3864⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6504 u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2022,(R (R (R Z7278 u52 52) u116 116) u118 118),Z2022,Z2022⟩,Z3045,Z5062⟩,⟨⟨(R u96 Z1241 96),Z6731,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2236,Z7778,Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112),Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1276 u17 17) u57 57),Z6741,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2255 48),(R (R Z7784 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3319⟩,⟨⟨Z330,Z5576,Z330,Z330⟩,⟨(R u96 Z1547 96),Z6884,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3578⟩,⟨⟨(R u75 Z554 75),(R Z5934 u118 118),(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7119 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2821,Z3872⟩,⟨⟨Z971,(R Z6528 u89 89),Z971,Z971⟩,⟨Z2028,Z7288,Z2028,Z2028⟩,Z3051,Z5067⟩⟩,⟨⟨⟨Z158,Z5306,Z158,Z158⟩,⟨Z1362,(R Z6807 u89 89),Z1362,Z1362⟩,⟨(R u13 Z2304 13),(R (R Z7819 u52 52) u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3352⟩,⟨⟨Z359,Z5704,Z359,Z359⟩,⟨(R u32 Z1580 32),Z6916,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z3656⟩,⟨⟨(R u13 Z634 13),Z6074,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7151,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z2866 u52 52),Z4763⟩,⟨⟨(R Z1040 u116 116),Z6616,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2074 112),(R (R Z7619 u52 52) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3131 u53 53) u57 57),Z5116⟩⟩,⟨⟨⟨Z261,Z5456,Z261,Z261⟩,⟨(R u96 Z1440 96),Z6848,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R (R Z7841 u52 52) u116 116),Z2342,Z2342⟩,Z3437⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z5744,(R u13 (R u1 Z423 1) 13),(R u13 (R u1 Z423 1) 13)⟩,⟨(R u96 Z1643 96),(R (R Z7003 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3756⟩,⟨⟨Z723,Z6156,Z723,Z723⟩,⟨(R Z1950 u34 34),(R Z7216 u89 89),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2982,Z4871⟩,⟨⟨(R u21 Z1160 21),(R (R Z6664 u52 52) u116 116),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2162 u34 34),(R (R Z7707 u89 89) u118 118),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3181,Z5160⟩⟩,⟨⟨⟨Z293,Z5526,Z293,Z293⟩,⟨(R u21 (R u13 Z1486 13) 21),(R Z6864 u118 118),(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,(R u112 Z2378 112),Z3515⟩,⟨⟨Z495,Z5827,Z495,Z495⟩,⟨(R u98 Z1749 98),(R (R Z7024 u52 52) u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2748,Z3831⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6416,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2007,Z7263,Z2007,Z2007⟩,(R (R Z3025 u51 51) u57 57),Z4986⟩,⟨⟨(R u32 Z1212 32),Z6713,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u75 Z2219 75),(R (R Z7725 u89 89) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3251,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z6746,Z1307,Z1307⟩,⟨(R u112 Z2269 112),Z7799,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3323⟩,⟨⟨Z341,Z5583,Z341,Z341⟩,⟨(R u96 Z1558 96),(R (R Z6895 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2433 112),Z3615⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5962,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1818,(R (R Z7123 u89 89) u118 118),Z1818,Z1818⟩,Z2830,Z3879⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6579 u52 52) u116 116),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u48 Z2045 48),(R Z7581 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3082,Z5071⟩⟩,⟨⟨⟨Z186,Z5362,Z186,Z186⟩,⟨(R u75 Z1394 75),(R Z6813 u118 118),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u13 Z2311 13),(R Z7823 u118 118),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3380⟩,⟨⟨Z379,Z5721,Z379,Z379⟩,⟨(R u96 Z1601 96),Z6969,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z3665⟩,⟨⟨Z671,Z6088,Z671,Z671⟩,⟨Z1905,Z7155,Z1905,Z1905⟩,(R u113 Z2924 113),Z4779⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6630 u52 52) u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7623 u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3143,Z5126⟩⟩,⟨⟨⟨Z267,Z5463,Z267,Z267⟩,⟨(R u96 Z1450 96),Z6852,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R Z2346 u77 77),Z3447⟩,⟨⟨(R u65 Z441 65),Z5749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1647 96),Z7009,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2614 113),Z3761⟩,⟨⟨(R u13 Z740 13),Z6182,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1959,(R Z7222 u118 118),Z1959,Z1959⟩,Z2991,Z4908⟩,⟨⟨Z1180,(R (R Z6672 u52 52) u116 116),Z1180,Z1180⟩,⟨(R u98 Z2170 98),(R Z7711 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3191,Z5173⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5537,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1516 u77 77) u85 85),Z6868,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2388 112),Z3524⟩,⟨⟨(R Z507 u66 66),Z5834,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7030 u118 118),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u50 Z2752 50),Z3856⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z6426 u52 52) u116 116),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z2015,Z7268,Z2015,Z2015⟩,Z3033,Z5030⟩,⟨⟨(R u32 Z1219 32),Z6723,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2228 75),(R Z7732 u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3261,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5287,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1333 u18 18),Z6755,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2279 112),(R (R Z7804 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3327⟩,⟨⟨(R Z348 u67 67),Z5649,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1570,(R Z6906 u89 89),Z1570,Z1570⟩,(R u112 Z2437 112),Z3619⟩,⟨⟨(R Z590 u11 11),(R (R Z6008 u52 52) u116 116),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u98 Z1848 98),Z7138,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2834,Z3885⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z6590,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u112 Z2058 112),(R Z7587 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3103 u116 116),Z5091⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5420,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1408 u89 89),(R Z6831 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u13 Z2315 13),Z7831,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3394⟩,⟨⟨Z401,Z5730,Z401,Z401⟩,⟨(R u96 Z1605 96),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2482 112),Z3672⟩,⟨⟨(R u13 Z679 13),Z6100,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1913,(R (R Z7159 u52 52) u116 116),Z1913,Z1913⟩,(R u113 Z2936 113),Z4815⟩,⟨⟨(R u21 Z1105 21),Z6640,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2131 u97 97),(R Z7697 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3153,Z5140⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5484,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1457 96),Z6856,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2352 48),Z3465⟩,⟨⟨Z472,Z5791,Z472,Z472⟩,⟨(R u96 Z1651 96),Z7015,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2626 u116 116),Z3820⟩,⟨⟨(R u75 Z769 75),(R (R Z6210 u52 52) u116 116),(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1977,(R Z7241 u89 89),Z1977,Z1977⟩,(R Z2997 u114 114),Z4916⟩,⟨⟨Z1193,(R Z6686 u118 118),Z1193,Z1193⟩,⟨(R u98 Z2179 98),(R Z7716 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3211,Z5186⟩⟩,⟨⟨⟨Z308,Z5543,Z308,Z308⟩,⟨(R u32 Z1522 32),(R (R Z6872 u52 52) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2403 48),Z3555⟩,⟨⟨(R u75 Z539 75),Z5856,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7044,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2795,Z3861⟩,⟨⟨Z936,Z6444,Z936,Z936⟩,⟨Z2019,Z7274,Z2019,Z2019⟩,Z3042,Z5059⟩,⟨⟨(R u96 Z1235 96),Z6727,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2232,Z7774,Z2232,Z2232⟩,(R u48 (R u32 Z3280 32) 48),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5298,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1351 82),(R Z6759 u118 118),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2286 112),Z7813,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z353,Z5671,Z353,Z353⟩,⟨(R u32 Z1576 32),(R (R Z6911 u52 52) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2466 48),Z3647⟩,⟨⟨(R u13 Z621 13),Z6032,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1871,(R Z7147 u118 118),Z1871,Z1871⟩,Z2838,Z4751⟩,⟨⟨Z1021,Z6602,Z1021,Z1021⟩,⟨(R u112 Z2067 112),Z7604,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3109,Z5104⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5429,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1426 32),(R Z6835 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2332,(R (R (R Z7836 u52 52) u116 116) u118 118),Z2332,Z2332⟩,Z3418⟩,⟨⟨Z406,Z5740,Z406,Z406⟩,⟨(R u32 Z1628 32),(R Z6990 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2487 112),Z3703⟩,⟨⟨(R Z718 u77 77),Z6142,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R Z1922 u97 97),(R Z7163 u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2958,Z4848⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z6656 u52 52) u116 116) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2136,(R Z7701 u89 89),Z2136,Z2136⟩,Z3157,Z5144⟩⟩,⟨⟨⟨Z282,Z5504,Z282,Z282⟩,⟨(R u13 Z1482 13),Z6860,(R u13 Z1482 13),(R u13 Z1482 13)⟩,(R u48 Z2364 48),Z3505⟩,⟨⟨Z478,Z5809,Z478,Z478⟩,⟨(R u96 Z1655 96),Z7020,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2731 u85 85) u118 118),Z3827⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6222,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1993,Z7257,Z1993,Z1993⟩,Z3006,Z4931⟩,⟨⟨(R Z1198 u85 85),Z6700,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2189,(R (R (R Z7720 u52 52) u89 89) u116 116),Z2189,Z2189⟩,Z3234,Z5203⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5562,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1533 32),(R Z6877 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2408 48),Z3561⟩,⟨⟨(R u75 Z545 75),Z5870,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1796,Z7049,Z1796,Z1796⟩,(R (R Z2809 u51 51) u53 53),Z3866⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R (R Z6510 u52 52) u89 89) u116 116),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2023,(R (R Z7279 u52 52) u116 116),Z2023,Z2023⟩,Z3046,Z5063⟩,⟨⟨(R u96 Z1242 96),Z6735,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2243 48),Z7780,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z5264,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z6742 u52 52) u116 116),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2259 48),(R (R Z7785 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320⟩,⟨⟨Z335,Z5577,Z335,Z335⟩,⟨(R u96 Z1549 96),(R Z6890 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2430 112),Z3579⟩,⟨⟨(R u75 Z557 75),Z5951,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7120 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2822,Z3874⟩,⟨⟨Z980,(R Z6532 u89 89),Z980,Z980⟩,⟨(R u48 Z2032 48),Z7289,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3075,Z5068⟩⟩,⟨⟨⟨Z159,Z5309,Z159,Z159⟩,⟨Z1371,Z6809,Z1371,Z1371⟩,⟨(R u13 Z2305 13),(R (R Z7820 u52 52) u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3372⟩,⟨⟨Z360,Z5706,Z360,Z360⟩,⟨(R u32 Z1582 32),(R Z6960 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2474 112),Z3660⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z6076,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1899,(R (R Z7152 u52 52) u116 116),Z1899,Z1899⟩,(R Z2890 u118 118),Z4767⟩,⟨⟨(R u21 Z1044 21),Z6620,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2083,(R (R Z7620 u52 52) u116 116),Z2083,Z2083⟩,Z3133,Z5117⟩⟩,⟨⟨⟨Z262,Z5459,Z262,Z262⟩,⟨(R u96 Z1444 96),Z6849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2343 u77 77),(R (R Z7842 u52 52) u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3439⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z5745,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u96 Z1644 96),Z7005,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3758⟩,⟨⟨Z724,Z6158,Z724,Z724⟩,⟨(R u98 Z1951 98),Z7218,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2984,Z4879⟩,⟨⟨(R u21 Z1161 21),(R (R Z6666 u52 52) u116 116),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u98 Z2164 98),(R Z7708 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3182,Z5161⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5529,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6865,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2385 112),Z3519⟩,⟨⟨Z498,Z5830,Z498,Z498⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z7025 u52 52) u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2749,Z3832⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6420,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,Z7264,Z2010,Z2010⟩,Z3030,Z5001⟩,⟨⟨(R u32 Z1215 32),Z6718,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2224 75),(R (R Z7726 u89 89) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3252,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5269,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1313,Z6747,Z1313,Z1313⟩,⟨(R u112 Z2273 112),Z7800,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3324⟩,⟨⟨Z342,Z5585,Z342,Z342⟩,⟨(R u96 Z1559 96),Z6899,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2434 112),Z3616⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5964,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7124 u89 89),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2831,Z3880⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6580 u52 52) u116 116),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),(R (R (R Z7582 u52 52) u89 89) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3099 u116 116),Z5072⟩⟩,⟨⟨⟨Z187,Z5368,Z187,Z187⟩,⟨(R u75 Z1403 75),Z6814,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2312,(R Z7826 u118 118),Z2312,Z2312⟩,Z3384⟩,⟨⟨Z380,Z5723,Z380,Z380⟩,⟨(R u96 Z1602 96),(R Z6983 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2478 112),Z3666⟩,⟨⟨(R u13 Z676 13),Z6090,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1906,Z7156,Z1906,Z1906⟩,(R u113 Z2927 113),Z4793⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z6632 u52 52) u116 116),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2110,(R Z7625 u118 118),Z2110,Z2110⟩,Z3145,Z5127⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5473,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1451 96),Z6853,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R Z2347 u77 77),Z3452⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5750,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1648 96),(R (R Z7010 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2615 113),Z3762⟩,⟨⟨(R Z749 u11 11),(R Z6190 u89 89),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u98 Z1963 98),Z7225,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2993 u114 114),Z4910⟩,⟨⟨Z1181,(R Z6676 u118 118),Z1181,Z1181⟩,⟨(R u98 Z2171 98),(R (R (R Z7712 u52 52) u89 89) u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R Z3205 u118 118),Z5183⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5538,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z6869 u52 52) u116 116) u118 118),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2389 112),Z3525⟩,⟨⟨(R Z509 u66 66),Z5837,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1765,Z7032,Z1765,Z1765⟩,(R u50 Z2753 50),Z3858⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R Z6428 u52 52) u116 116),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z2016,Z7270,Z2016,Z2016⟩,Z3035,Z5053⟩,⟨⟨(R u32 Z1221 32),Z6724,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2229,Z7769,Z2229,Z2229⟩,Z3262,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5288,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1347 82),Z6756,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u112 Z2280 112),(R (R Z7805 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3328⟩,⟨⟨(R Z349 u67 67),Z5657,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1573 32),Z6908,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2457 48),Z3620⟩,⟨⟨Z591,Z6014,Z591,Z591⟩,⟨(R u98 Z1857 98),(R (R Z7139 u52 52) u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2835,Z3886⟩,⟨⟨(R u82 Z1016 82),Z6592,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u112 Z2061 112),Z7597,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3104 u116 116),Z5093⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5423,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6832 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2326,Z7832,Z2326,Z2326⟩,Z3395⟩,⟨⟨Z403,Z5731,Z403,Z403⟩,⟨(R u96 Z1606 96),(R (R Z6987 u89 89) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2483 112),Z3677⟩,⟨⟨Z697,Z6120,Z697,Z697⟩,⟨(R Z1918 u97 97),(R (R Z7160 u52 52) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2942 u89 89),Z4816⟩,⟨⟨(R Z1121 u18 18),Z6644,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z2133 u97 97),(R Z7698 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3154,Z5141⟩⟩,⟨⟨⟨Z276,Z5487,Z276,Z276⟩,⟨Z1466,(R (R Z6857 u52 52) u116 116),Z1466,Z1466⟩,(R u48 Z2360 48),Z3500⟩,⟨⟨Z473,Z5792,Z473,Z473⟩,⟨(R u96 Z1652 96),(R (R Z7016 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2718 113),Z3823⟩,⟨⟨(R Z774 u77 77),(R (R Z6212 u52 52) u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1980,(R (R (R Z7242 u52 52) u89 89) u116 116),Z1980,Z1980⟩,(R Z2998 u114 114),Z4924⟩,⟨⟨(R Z1195 u85 85),(R Z6688 u118 118),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u98 Z2180 98),(R Z7717 u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3222,Z5189⟩⟩,⟨⟨⟨Z309,Z5557,Z309,Z309⟩,⟨(R u32 Z1523 32),(R (R Z6873 u52 52) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2404 48),Z3557⟩,⟨⟨(R u75 Z541 75),Z5859,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7046,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z2796,Z3862⟩,⟨⟨(R Z957 u17 17),Z6446,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z2020,Z7276,Z2020,Z2020⟩,Z3043,Z5060⟩,⟨⟨(R u96 Z1236 96),Z6729,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2233 75),Z7775,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u48 (R u32 Z3283 32) 48),Z5253⟩⟩⟩,⟨⟨⟨⟨Z141,Z5303,Z141,Z141⟩,⟨(R u82 Z1353 82),Z6760,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2287 112),Z7814,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨Z354,Z5679,Z354,Z354⟩,⟨(R u32 Z1577 32),(R Z6912 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2467 48),Z3649⟩,⟨⟨(R u13 Z622 13),Z6034,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1873,Z7148,Z1873,Z1873⟩,Z2839,Z4755⟩,⟨⟨Z1023,(R (R Z6606 u52 52) u116 116),Z1023,Z1023⟩,⟨(R u112 Z2070 112),(R (R Z7606 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3115,Z5107⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5430,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1430 32),(R Z6836 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2333,(R (R Z7837 u52 52) u116 116),Z2333,Z2333⟩,Z3433⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z5741,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u32 Z1629 32),(R Z6991 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2511 113),Z3704⟩,⟨⟨(R Z719 u77 77),(R (R Z6146 u52 52) u116 116),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R Z1923 u97 97),(R Z7165 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2959,Z4850⟩,⟨⟨Z1148,(R (R Z6658 u52 52) u116 116),Z1148,Z1148⟩,⟨Z2140,(R Z7704 u89 89),Z2140,Z2140⟩,Z3158,Z5145⟩⟩,⟨⟨⟨Z283,Z5505,Z283,Z283⟩,⟨(R u21 (R u13 Z1483 13) 21),Z6861,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,(R u112 Z2375 112),Z3506⟩,⟨⟨Z479,Z5813,Z479,Z479⟩,⟨(R u96 Z1656 96),Z7021,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u50 Z2745 50),Z3828⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6224,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1996,Z7258,Z1996,Z1996⟩,Z3009,Z4932⟩,⟨⟨Z1199,Z6702,Z1199,Z1199⟩,⟨Z2203,(R (R (R Z7721 u52 52) u89 89) u116 116),Z2203,Z2203⟩,Z3235,Z5208⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5564,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1534 32),Z6879,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2409 48),Z3564⟩,⟨⟨(R u75 Z548 75),Z5871,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1797,Z7051,Z1797,Z1797⟩,(R (R Z2810 u51 51) u53 53),Z3868⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R (R Z6512 u52 52) u89 89) u116 116),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2024,(R (R Z7280 u52 52) u116 116),Z2024,Z2024⟩,Z3047,Z5064⟩,⟨⟨(R u96 Z1244 96),(R Z6737 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2248 48),Z7781,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5265,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6743 u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R (R Z7786 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321⟩,⟨⟨Z336,Z5580,Z336,Z336⟩,⟨(R u96 Z1556 96),Z6892,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2431 112),Z3613⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5956,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7121 u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2827,Z3875⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6572,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2038 48),Z7292,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3077 u52 52),Z5069⟩⟩,⟨⟨⟨Z161,Z5332,Z161,Z161⟩,⟨Z1375,Z6811,Z1375,Z1375⟩,⟨(R u13 Z2308 13),(R (R Z7821 u52 52) u116 116),(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3375⟩,⟨⟨Z377,Z5707,Z377,Z377⟩,⟨(R u96 Z1599 96),Z6962,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2475 112),Z3661⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R (R Z6080 u52 52) u116 116),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1900,(R Z7153 u118 118),Z1900,Z1900⟩,(R (R Z2892 u116 116) u118 118),Z4773⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6624,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7621 u52 52) u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3134,Z5120⟩⟩,⟨⟨⟨Z263,Z5460,Z263,Z263⟩,⟨(R u96 Z1445 96),(R (R Z6850 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2344 u77 77),Z3445⟩,⟨⟨(R u1 Z426 1),Z5746,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1645 96),Z7007,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2612 113),Z3759⟩,⟨⟨(R u13 Z738 13),Z6164,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u98 Z1955 98),Z7220,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2985,Z4900⟩,⟨⟨(R u21 Z1164 21),(R (R Z6668 u52 52) u116 116),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2165,(R Z7709 u89 89),Z2165,Z2165⟩,Z3184,Z5163⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5533,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6866,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2386 112),Z3521⟩,⟨⟨Z501,Z5831,Z501,Z501⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7026 u52 52) u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2750,Z3852⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6422,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2013,Z7265,Z2013,Z2013⟩,Z3031,Z5005⟩,⟨⟨(R u32 Z1216 32),(R Z6720 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2226,(R Z7728 u89 89),Z2226,Z2226⟩,Z3257,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5281,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1317,Z6751,Z1317,Z1317⟩,⟨(R u112 Z2274 112),Z7802,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3325⟩,⟨⟨Z346,Z5597,Z346,Z346⟩,⟨(R u96 Z1560 96),Z6900,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2435 112),Z3617⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z6002,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u98 Z1845 98),(R Z7126 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2832,Z3881⟩,⟨⟨Z989,(R Z6584 u118 118),Z989,Z989⟩,⟨(R u48 Z2048 48),(R (R Z7583 u89 89) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3100 u116 116),Z5075⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5391,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1404,Z6816,Z1404,Z1404⟩,⟨(R u13 Z2313 13),Z7828,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3388⟩,⟨⟨Z382,Z5727,Z382,Z382⟩,⟨(R u96 Z1603 96),(R Z6984 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2479 112),Z3668⟩,⟨⟨(R u13 Z677 13),Z6092,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1911,Z7157,Z1911,Z1911⟩,(R u113 Z2930 113),Z4802⟩,⟨⟨Z1095,(R Z6636 u118 118),Z1095,Z1095⟩,⟨Z2115,(R Z7626 u118 118),Z2115,Z2115⟩,Z3151,Z5137⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5476,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1452 96),Z6854,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2349 48),Z3460⟩,⟨⟨Z459,Z5752,Z459,Z459⟩,⟨(R u96 Z1649 96),Z7012,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨(R u75 Z767 75),Z6202,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u98 Z1968 98),Z7226,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R Z2994 u114 114),Z4913⟩,⟨⟨Z1191,(R Z6680 u118 118),Z1191,Z1191⟩,⟨(R u98 Z2176 98),(R (R Z7713 u89 89) u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3208 u118 118),Z5184⟩⟩,⟨⟨⟨Z300,Z5540,Z300,Z300⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z6870 u52 52) u116 116),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2390 112),Z3528⟩,⟨⟨(R Z510 u66 66),Z5849,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1770,Z7033,Z1770,Z1770⟩,Z2754,Z3859⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z6432 u118 118),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z2017,Z7271,Z2017,Z2017⟩,Z3037,Z5057⟩,⟨⟨(R u96 Z1229 96),(R (R Z6725 u52 52) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u75 Z2230 75),(R (R Z7770 u52 52) u116 116),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3264,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5291,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1348 82),Z6757,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2281 112),(R (R Z7806 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3331⟩,⟨⟨(R Z351 u67 67),Z5658,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1574 32),Z6909,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2458 48),Z3644⟩,⟨⟨(R u75 Z593 75),Z6018,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u98 Z1859 98),Z7144,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2836,Z4733⟩,⟨⟨(R u82 Z1017 82),Z6595,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u112 Z2064 112),(R (R Z7599 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105,Z5097⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5426,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1420 32),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2327,(R (R (R Z7833 u52 52) u116 116) u118 118),Z2327,Z2327⟩,Z3397⟩,⟨⟨Z404,Z5733,Z404,Z404⟩,⟨(R u96 Z1607 96),(R Z6988 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2484 112),Z3699⟩,⟨⟨Z714,Z6136,Z714,Z714⟩,⟨(R Z1919 u97 97),(R (R Z7161 u52 52) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2946,Z4818⟩,⟨⟨(R u82 Z1133 82),Z6648,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2134 u97 97),(R (R (R Z7699 u52 52) u89 89) u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3155,Z5142⟩⟩,⟨⟨⟨Z277,Z5499,Z277,Z277⟩,⟨(R u13 Z1472 13),(R Z6858 u118 118),(R u13 Z1472 13),(R u13 Z1472 13)⟩,(R u48 Z2361 48),Z3501⟩,⟨⟨Z475,Z5794,Z475,Z475⟩,⟨(R u96 Z1653 96),Z7018,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2719 113),Z3824⟩,⟨⟨Z777,(R Z6214 u118 118),Z777,Z777⟩,⟨Z1989,(R Z7244 u89 89),Z1989,Z1989⟩,Z2999,Z4926⟩,⟨⟨(R Z1196 u85 85),Z6692,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u98 Z2182 98),(R (R (R (R Z7718 u52 52) u89 89) u116 116) u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3225,Z5192⟩⟩,⟨⟨⟨Z310,Z5560,Z310,Z310⟩,⟨(R u32 Z1531 32),(R Z6874 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2405 48),Z3559⟩,⟨⟨(R u75 Z542 75),Z5864,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7047 u52 52) u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z2797,Z3863⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6448,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2021,Z7277,Z2021,Z2021⟩,Z3044,Z5061⟩,⟨⟨(R u96 Z1238 96),Z6730,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2235 75),(R (R Z7776 u52 52) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u48 (R u32 Z3284 32) 48),Z5257⟩⟩⟩,⟨⟨⟨⟨Z146,Z5304,Z146,Z146⟩,⟨(R Z1356 u89 89),Z6762,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2295,Z7817,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z356,Z5692,Z356,Z356⟩,⟨(R u32 Z1578 32),Z6913,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z3651⟩,⟨⟨(R u13 Z628 13),Z6052,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7149,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2864,Z4757⟩,⟨⟨(R u82 Z1027 82),(R (R Z6608 u52 52) u116 116),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u112 Z2071 112),(R (R Z7612 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3121,Z5111⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5453,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1431 32),(R Z6837 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2335,(R (R Z7839 u52 52) u116 116),Z2335,Z2335⟩,Z3434⟩,⟨⟨(R u1 Z414 1),Z5742,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1631 32),Z7001,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u113 Z2512 113),Z3706⟩,⟨⟨(R Z720 u77 77),(R (R Z6148 u52 52) u116 116),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1924,(R Z7166 u118 118),Z1924,Z1924⟩,Z2978,Z4854⟩,⟨⟨(R u21 Z1149 21),(R (R Z6660 u52 52) u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2146,(R Z7705 u89 89),Z2146,Z2146⟩,Z3163,Z5146⟩⟩,⟨⟨⟨Z287,Z5508,Z287,Z287⟩,⟨(R u21 Z1484 21),Z6862,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2376 112),Z3510⟩,⟨⟨Z480,Z5816,Z480,Z480⟩,⟨(R u96 Z1657 96),(R (R (R Z7022 u52 52) u116 116) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u50 Z2746 50),Z3829⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6226,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2004,(R (R Z7259 u52 52) u116 116),Z2004,Z2004⟩,Z3018,Z4939⟩,⟨⟨(R Z1200 u85 85),Z6708,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2217,(R (R (R Z7722 u52 52) u89 89) u116 116),Z2217,Z2217⟩,Z3236,Z5211⟩⟩,⟨⟨⟨Z328,Z5565,Z328,Z328⟩,⟨(R u32 Z1535 32),Z6880,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2411 48),Z3566⟩,⟨⟨(R u75 Z550 75),Z5883,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1799,Z7052,Z1799,Z1799⟩,(R (R Z2813 u51 51) u53 53),Z3869⟩,⟨⟨Z967,(R (R Z6516 u89 89) u118 118),Z967,Z967⟩,⟨Z2025,(R (R Z7281 u52 52) u116 116),Z2025,Z2025⟩,Z3048,Z5065⟩,⟨⟨(R u96 Z1245 96),Z6739,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z7782 u52 52) u116 116) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5261⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23450 ok23450)
