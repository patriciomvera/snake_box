import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715371533333206204444) (lf 90117) (lf 90117)) (node (lf 16174686383) (lf 1157503178686709768) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 891789699013197836) (lf 5973401685) (lf 5973401685)) (lf 3277077)) (node (node (lf 9961593097067841052682) (lf 783718702595293224) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094009373) (lf 1098966829697499156) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 9076707892761608142868) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 12550660253) (lf 819750798149206062) (lf 12550660253) (lf 12550660253)) (node (lf 14430101703) (lf 141300532576326) (lf 14430101703) (lf 14430101703)) (node (lf 69826572574799) (lf 11409358890) (lf 69826572574799) (lf 69826572574799)) (lf 7527055287578597376016)) (node (node (lf 97318121824421) (lf 9298086856935755857978) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965263) (lf 91268592222216) (lf 7583965263) (lf 7583965263)) (lf 1153058410180837560) (lf 7379481339386699038744))) (node (node (node (lf 108862792384648) (lf 900805695837372444) (lf 108862792384648) (lf 108862792384648)) (node (lf 134702322458773) (lf 725160913262510092) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794139) (lf 747675610448707598) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 44531361898505) (lf 819747499614322728) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309039) (lf 1157518573862993958) (lf 4228309039) (lf 4228309039)) (node (lf 2105553) (lf 765702103586127908) (lf 2105553) (lf 2105553)) (lf 3277175)) (node (node (lf 14832345237) (lf 8855401021365870575662) (lf 14832345237) (lf 14832345237)) (node (lf 1486237360290619402) (lf 115459526295634) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161131920359472) (lf 1107978974741200938) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 1116971880881782800)) (node (node (lf 102816082665643) (lf 8855401035659521736776) (lf 102816082665643) (lf 102816082665643)) (node (lf 8855378520966094717072) (lf 7748542312855034740744) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727732084797) (lf 7600878297068635340824))) (node (node (node (lf 13490266249) (lf 9150341752166807830558) (lf 13490266249) (lf 13490266249)) (node (lf 135252682399910) (lf 1157559254048997388) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241869909) (lf 7748542316153569624078) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 29139004497941) (lf 918826691416653864) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 11409825834) (lf 1564857) (lf 1564857)) (node (lf 1108016365720617126) (lf 909817291662245924) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506557)) (node (node (lf 1319065) (lf 918833288486420532) (lf 1319065) (lf 1319065)) (node (lf 14832738507) (lf 6051162634893771505672) (lf 14832738507) (lf 14832738507)) (node (lf 8389566517) (lf 130855977467986) (lf 8389566517) (lf 8389566517)) (lf 7379409281792660979736)) (node (node (lf 11879686309) (lf 1135019264740130892) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 1056881) (lf 9150485864056349065240))) (node (node (node (lf 42334217707533) (lf 7896125284738862252062) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 1157559254183215118) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 747678908983590932) (lf 14832803997) (lf 14832803997)) (lf 3260747)) (node (node (lf 5838921753) (lf 1116985075021316136) (lf 5838921753) (lf 5838921753)) (node (lf 14228750536) (lf 13557309514) (lf 14228750536) (lf 14228750536)) (node (lf 16040943819) (lf 135251071254566) (lf 16040943819) (lf 16040943819)) (lf 7600761199080276983824)) (node (node (lf 100617059377319) (lf 8855401025763917086774) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 6124985639985762959368) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826975031351) (lf 1071967769371410506) (lf 69826975031351) (lf 69826975031351)) (lf 7527028270378879615000)) (node (node (lf 7010555477762724118670) (lf 981902374967394390) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 8781397853597086302220) (lf 1761367) (lf 1761367)) (lf 3482023) (lf 8855419023669752184856)))) (node (node (node (node (lf 872488965) (lf 9150341751067296202780) (lf 872488965) (lf 872488965)) (node (lf 11879653521) (lf 1157516372826439688) (lf 11879653521) (lf 11879653521)) (node (lf 8120901705) (lf 945832894541742092) (lf 8120901705) (lf 8120901705)) (lf 3326231)) (node (node (lf 11745239183) (lf 7822230227550390878248) (lf 11745239183) (lf 11745239183)) (node (lf 12685107373) (lf 747687708901818404) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3514795)) (node (node (lf 12483543196) (lf 7896107279136445759534) (lf 12483543196) (lf 12483543196)) (node (lf 57729259986953) (lf 1157560357452955718) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648379043718479918) (lf 137450362978346) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 810727106220032016)) (node (node (lf 101716168319113) (lf 963872583295090746) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 93467615510536) (lf 5436416017) (lf 5436416017)) (lf 68727731871803) (lf 7895990173451506008088))) (node (node (node (lf 40133315338245) (lf 1080949680932519964) (lf 40133315338245) (lf 40133315338245)) (node (lf 9002857885867424645268) (lf 1157515273583230988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853195) (lf 7453250295785603809294) (lf 14832853195) (lf 14832853195)) (lf 3244331)) (node (node (lf 82209907429036952849055752) (lf 7896044225443127574568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325111) (lf 1157533967026012198) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 111061680865316) (lf 1990887) (lf 1990887)) (lf 3424633)) (node (node (lf 6375596047) (lf 9150566940944269787182) (lf 6375596047) (lf 6375596047)) (node (lf 1053962173398221003) (lf 141303216980072) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577896691) (lf 13288407110) (lf 16577896691) (lf 16577896691)) (lf 6346382606463792283672)) (node (node (lf 128655344107691) (lf 9150566955237920948296) (lf 128655344107691) (lf 128655344107691)) (node (lf 12470404365078758055954) (lf 8781596009781667708936) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 14020102025498824769596) (lf 9150404799263056248856))) (node (node (node (lf 900812294652559497) (lf 774706005782396958) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 765700456868823054) (lf 8120639543) (lf 8120639543)) (node (lf 6241820749) (lf 9002956941965119864846) (lf 6241820749) (lf 6241820749)) (lf 3162439)) (node (node (lf 117108525703317) (lf 9150512894450206359592) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548473) (lf 909820594022334506) (lf 1548473) (lf 1548473)) (node (lf 8121032777) (lf 9002956954059747770404) (lf 8121032777) (lf 8121032777)) (lf 3506559)) (node (node (lf 3020234789) (lf 8043681236124437119030) (lf 3020234789) (lf 3020234789)) (node (lf 1810637) (lf 7453115184498247565320) (lf 1810637) (lf 1810637)) (node (lf 139104933028021) (lf 16375513192) (lf 139104933028021) (lf 139104933028021)) (lf 7895918115857467949080)) (node (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 14564368595) (lf 8781316788803793485836) (lf 14564368595) (lf 14564368595)) (lf 3162371) (lf 7896125281440327368728))) (node (node (node (lf 95118293082253) (lf 1116979577463177246) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845873339) (lf 1157515274120101908) (lf 16845873339) (lf 16845873339)) (node (lf 6376087639) (lf 108861583835156) (lf 6376087639) (lf 6376087639)) (lf 3391821)) (node (node (lf 1252047977422454802) (lf 7379535393577343860780) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 1630279) (lf 1319016) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 9002902911963730853926) (lf 15772246187) (lf 15772246187)) (lf 6715326490739862650896)) (node (node (lf 127005875314855) (lf 9150666024534118629430) (lf 127005875314855) (lf 127005875314855)) (node (lf 131406606491851) (lf 7748299118475156291592) (lf 131406606491851) (lf 131406606491851)) (lf 1117028513516142774) (lf 8043537104443686584344)) (node (node (lf 8781505959783715618958) (lf 1135024762298269782) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151175) (lf 7453250294686092181516) (lf 5839151175) (lf 5839151175)) (lf 3211529) (lf 1116976278928293912)))) (node (node (node (node (lf 2483134469) (lf 7600833263271384809500) (lf 2483134469) (lf 2483134469)) (node (lf 11363464596172608667668) (lf 909815644542287880) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16711885015) (lf 9076870017950147264524) (lf 16711885015) (lf 16711885015)) (lf 3391773)) (node (node (lf 113811198713999) (lf 810740300359565352) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058205) (lf 1157536165915082788) (lf 12685058205) (lf 12685058205)) (node (lf 1826977) (lf 747687705076613156) (lf 1826977) (lf 1826977)) (lf 3309935)) (node (node (lf 14631256222) (lf 900815591442022446) (lf 14631256222) (lf 14631256222)) (node (lf 14564270279) (lf 111061479784522) (lf 14564270279) (lf 14564270279)) (node (lf 131407143362735) (lf 8781541985277836836906) (lf 131407143362735) (lf 131407143362735)) (lf 7600959357463881646096)) (node (node (lf 828755251310133384) (lf 9298276008120105762874) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948559) (lf 108860778528776) (lf 16174948559) (lf 16174948559)) (lf 139105067032763) (lf 783709906502271000))) (node (node (node (lf 40134926082057) (lf 6641584558137745408030) (lf 40134926082057) (lf 40134926082057)) (node (lf 7986405415) (lf 891801246301208588) (lf 7986405415) (lf 7986405415)) (node (lf 14967070923) (lf 111060204470286) (lf 14967070923) (lf 14967070923)) (lf 3440941)) (node (node (lf 7674566190327676371080) (lf 7527172394363048755240) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292319) (lf 1157540564095877158) (lf 12819292319) (lf 12819292319)) (node (lf 860197) (lf 134151425392676) (lf 860197) (lf 860197)) (lf 3187075)) (node (node (lf 999903581619609742) (lf 1080959576537169966) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128657491869899) (lf 1157559260625666158) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577880275) (lf 137452242026566) (lf 16577880275) (lf 16577880275)) (lf 7600761203478323494936)) (node (node (lf 24741897609229) (lf 1080973870188331080) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 6051171644292049518604) (lf 120410953392339) (lf 120410953392339)) (lf 69827243729007) (lf 7600896311467144855576))) (node (node (node (lf 2885804043) (lf 8855220868584682405918) (lf 2885804043) (lf 2885804043)) (node (lf 12416639157) (lf 891801246435426318) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 1125977980356329486) (lf 6241755165) (lf 6241755165)) (lf 3293511)) (node (node (lf 116558702772373) (lf 8855401018067335692328) (lf 116558702772373) (lf 116558702772373)) (node (lf 1515697) (lf 141298653528106) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 7305676356389798494246) (lf 66528037642281) (lf 66528037642281)) (lf 6346364587667236257808)) (node (node (lf 11544101029) (lf 918834387998048310) (lf 11544101029) (lf 11544101029)) (node (lf 52232104534087) (lf 9076428662987640897544) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135043461982863540) (lf 135255903092846) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9297870665461944008728)) (node (node (lf 61026049810447) (lf 981897976920883278) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916693) (lf 7453223273088327909388) (lf 14295916693) (lf 14295916693)) (lf 3252619) (lf 8043708241229526974488))) (node (node (node (lf 112160656195725) (lf 6641611585233067819048) (lf 112160656195725) (lf 112160656195725)) (node (lf 1548349) (lf 10805739540) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 130851816718356) (lf 8523604047) (lf 8523604047)) (lf 3195219)) (node (node (lf 3825410069) (lf 7600977387255553949740) (lf 3825410069) (lf 3825410069)) (node (lf 179226167328839) (lf 17248977012) (lf 179226167328839) (lf 179226167328839)) (node (lf 16174915757) (lf 9002956955159259398182) (lf 16174915757) (lf 16174915757)) (lf 7895918111459421437968)) (node (node (lf 15503581351) (lf 1135007170112225334) (lf 15503581351) (lf 15503581351)) (node (lf 131405532684431) (lf 6272631650169745866760) (lf 131405532684431) (lf 131405532684431)) (lf 1112522164304265398) (lf 6420241640352802766872)) (node (node (lf 3288702993) (lf 1117012562812010586) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 111060070252556) (lf 122609976631495) (lf 122609976631495)) (lf 3211535) (lf 6420178592157042720796)))) (node (node (node (node (lf 1630345) (lf 7896026204447548293148) (lf 1630345) (lf 1630345)) (node (lf 101716973625493) (lf 88519813693448) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 8781316789903305113614) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 927837191354318991) (lf 7896026211044618059816) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091037) (lf 1157555957124677668) (lf 16980091037) (lf 16980091037)) (node (lf 1810593) (lf 93469494558756) (lf 1810593) (lf 1810593)) (lf 3457393)) (node (node (lf 10478164998020239958036) (lf 8855364992568851546158) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663051) (lf 1157559258209747018) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 909820590197129258) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 7896134284241535614992)) (node (node (lf 32438747504683) (lf 9150512912042392404040) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432081) (lf 130851011411976) (lf 14027432081) (lf 14027432081)) (lf 1135045110511911098) (lf 7896017195049270280216))) (node (node (node (lf 11342585993) (lf 7600815249972386922526) (lf 11342585993) (lf 11342585993)) (node (lf 1107989974287311014) (lf 1157540562351046668) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119123) (lf 134149948997646) (lf 16846119123) (lf 16846119123)) (lf 3424565)) (node (node (lf 172051) (lf 8043681228427855724584) (lf 172051) (lf 172051)) (node (lf 499745) (lf 1157555957258895398) (lf 499745) (lf 499745)) (node (lf 16040911015) (lf 891802893152731172) (lf 16040911015) (lf 16040911015)) (lf 3391869)) (node (node (lf 270361) (lf 819754096684089396) (lf 270361) (lf 270361)) (node (lf 14027432139) (lf 1157562559563251828) (lf 14027432139) (lf 14027432139)) (node (lf 8389599349) (lf 134153975529546) (lf 8389599349) (lf 8389599349)) (lf 6420178589958019465240)) (node (node (lf 103915460059301) (lf 927853681880711244) (lf 103915460059301) (lf 103915460059301)) (node (lf 119861130461395) (lf 639588119879991308) (lf 119861130461395) (lf 119861130461395)) (lf 2105473) (lf 7822320290746845429784))) (node (node (node (lf 15944059559941) (lf 9150404802561591132190) (lf 15944059559941) (lf 15944059559941)) (node (lf 12416622761) (lf 945844441963970574) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 9076536755975767752724) (lf 16980353243) (lf 16980353243)) (lf 3424585)) (node (node (lf 2080579603) (lf 981877086199955496) (lf 2080579603) (lf 2080579603)) (node (lf 2105521) (lf 1157560355573907498) (lf 2105521) (lf 2105521)) (node (lf 2056427) (lf 115459861659686) (lf 2056427) (lf 2056427)) (lf 7895891089861657165840)) (node (node (lf 30239724216359) (lf 927841587252805686) (lf 30239724216359) (lf 30239724216359)) (node (lf 61029271330887) (lf 7453124191697502322696) (lf 61029271330887) (lf 61029271330887)) (node (lf 2023543) (lf 137455463252086) (lf 2023543) (lf 2023543)) (lf 6641584554839210524696)) (node (node (lf 131403384971431) (lf 1117005965742243918) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482325) (lf 6272640659568023879692) (lf 16443482325) (lf 16443482325)) (lf 3326211) (lf 7896161310237346398232))) (node (node (node (lf 25840603766799) (lf 7895990182247599030312) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 945844442366623764) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 9076689878363098628116) (lf 14967070927) (lf 14967070927)) (lf 3342675)) (node (node (lf 972865490711117960) (lf 7822239238048180518958) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 127008023060679) (lf 909835987185123398) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957100478636) (lf 1125991174495862822) (lf 131957100478636) (lf 131957100478636)) (lf 7600833256674315042832)) (node (node (lf 22542605918217) (lf 9150485882748046737466) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 8781388844198808289288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 113643749955257345633878072) (lf 7895981166252251250712)) (node (node (lf 7583703057) (lf 88520082333708) (lf 7583703057) (lf 7583703057)) (node (lf 999917878962176198) (lf 134149814779916) (lf 999917878962176198) (lf 999917878962176198)) (lf 3440913) (lf 711654511487467548))))) (node (node (node (node (node (lf 155653) (lf 7379454319987958022172) (lf 155653) (lf 155653)) (node (lf 11879686313) (lf 725160912994074632) (lf 11879686313) (lf 11879686313)) (node (lf 8120901719) (lf 8781541968785162420236) (lf 8120901719) (lf 8120901719)) (lf 3211543)) (node (node (lf 9961593105863934074890) (lf 6715425583125804515368) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107757) (lf 1157559254585868308) (lf 8389107757) (lf 8389107757)) (node (lf 1056861) (lf 1107966880113295380) (lf 1056861) (lf 1056861)) (lf 3375457)) (node (node (lf 14698143901) (lf 7600896323561772761134) (lf 14698143901) (lf 14698143901)) (node (lf 15503843527) (lf 1071965573770756166) (lf 15503843527) (lf 15503843527)) (node (lf 69826572574767) (lf 130853293113386) (lf 69826572574767) (lf 69826572574767)) (lf 7600842263873569800208)) (node (node (lf 101716168335525) (lf 927843786276061242) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448841) (lf 747672311913824264) (lf 5436448841) (lf 5436448841)) (lf 2056315) (lf 7527055291976643887128))) (node (node (node (lf 1122313) (lf 7600977378459460927516) (lf 1122313) (lf 1122313)) (node (lf 846777897163456660) (lf 666609719321985036) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 67626072694859) (lf 9002758783581515202574) (lf 67626072694859) (lf 67626072694859)) (lf 3309863)) (node (node (lf 44531361882121) (lf 7379535391378320605224) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309023) (lf 11141390374) (lf 4228309023) (lf 4228309023)) (node (lf 1712289) (lf 9002776810074652622884) (lf 1712289) (lf 1712289)) (lf 3309943)) (node (node (lf 8117414157133615890572) (lf 9150548926545760272430) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416455883) (lf 1157555960211685458) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 1125993373519118378) (lf 16175194321) (lf 16175194321)) (lf 1134986279391297552)) (node (node (lf 129205167055019) (lf 9298122893429356281928) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 909801898499457032) (lf 1728595) (lf 1728595)) (lf 68727329235005) (lf 7822239225953552613400))) (node (node (node (lf 110511187435657) (lf 756691607272882206) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 1157560353560641548) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 909805197034340366) (lf 6241869901) (lf 6241869901)) (lf 3440961)) (node (node (lf 46731190542357) (lf 7822347321140702724136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564849) (lf 17248370730) (lf 1564849) (lf 1564849)) (node (lf 8121098345) (lf 8781559996377811468324) (lf 8121098345) (lf 8121098345)) (lf 3359103)) (node (node (lf 1319057) (lf 1080962875072053300) (lf 1319057) (lf 1319057)) (node (lf 13758980237) (lf 6124949611188743929864) (lf 13758980237) (lf 13758980237)) (node (lf 136905641320629) (lf 134154512400466) (lf 136905641320629) (lf 136905641320629)) (lf 7526983234382605828120)) (node (node (lf 12684992677) (lf 8043744299713359953998) (lf 12684992677) (lf 12684992677)) (node (lf 64327135158293) (lf 7453151215494289850380) (lf 64327135158293) (lf 64327135158293)) (lf 2105597) (lf 9298059816646293913624))) (node (node (node (lf 42333143932933) (lf 7896134291938117009438) (lf 42333143932933) (lf 42333143932933)) (node (lf 16711622809) (lf 1157560353694859278) (lf 16711622809) (lf 16711622809)) (node (lf 14832738461) (lf 93468420816916) (lf 14832738461) (lf 14832738461)) (lf 3293515)) (node (node (lf 3691241491) (lf 1134999473530830888) (lf 3691241491) (lf 3691241491)) (node (lf 1671368) (lf 17248632906) (lf 1671368) (lf 1671368)) (node (lf 16040943787) (lf 137450094542886) (lf 16040943787) (lf 16040943787)) (lf 7895909104260166680592)) (node (node (lf 11745435815) (lf 9150548930943806783542) (lf 11745435815) (lf 11745435815)) (node (lf 122609439695047) (lf 6272559592575707807752) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537855774774) (lf 1098989367538286666) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7600815246673852039192)) (node (node (lf 8781505959783715651750) (lf 9150666042126304673878) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401683) (lf 9002758782482003574796) (lf 5973401683) (lf 5973401683)) (lf 3514795) (lf 9150566928849641881624)))) (node (node (node (node (lf 1409359877) (lf 9297915703657241051164) (lf 1409359877) (lf 1409359877)) (node (lf 16174686377) (lf 765700456466169864) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 9002956940865608237068) (lf 8120901657) (lf 8120901657)) (lf 3408153)) (node (node (lf 13892722831) (lf 7896017203845363302440) (lf 13892722831) (lf 13892722831)) (node (lf 12685107357) (lf 11007172644) (lf 12685107357) (lf 12685107357)) (node (lf 1827033) (lf 7305658340891777351716) (lf 1827033) (lf 1827033)) (lf 3211631)) (node (node (lf 14631026844) (lf 8855337970971087274030) (lf 14631026844) (lf 14631026844)) (node (lf 12101532535098593321030) (lf 1157562556476244038) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1648386740299874350) (lf 7453376411968333201450) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7896026197850478526480)) (node (node (lf 6789194545579406164104) (lf 8855419042361449857082) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965201) (lf 7305676339897124077576) (lf 7583965201) (lf 7583965201)) (lf 69827243499579) (lf 8043564126041450856472))) (node (node (node (lf 40133852209157) (lf 1116978477951549468) (lf 40133852209157) (lf 40133852209157)) (node (lf 1499191) (lf 747686058225090572) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 7748398200965493506062) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 79724190736521) (lf 8043618178033072422952) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325103) (lf 909818394999078950) (lf 12819325103) (lf 12819325103)) (node (lf 1990891) (lf 115459727441956) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 10551960982613844549646) (lf 981880384734838830) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 119860593524939) (lf 141303619682408) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846332147) (lf 130855172161606) (lf 16846332147) (lf 16846332147)) (lf 6420169582758764707864)) (node (node (lf 128655344124075) (lf 9298140907827865796680) (lf 128655344124075) (lf 128655344124075)) (node (lf 1522263958689046546) (lf 9002956938666584981512) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16980599029) (lf 9297978751853001097240))) (node (node (node (lf 1006739467) (lf 7379481342685233922078) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 1157518572252381198) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 1071934784022577166) (lf 8389369941) (lf 8389369941)) (lf 3211591)) (node (node (lf 117110136316053) (lf 927833890671411240) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548465) (lf 1157536166317735978) (lf 1548465) (lf 1548465)) (node (lf 8121032745) (lf 9224317882944665042980) (lf 8121032745) (lf 8121032745)) (lf 5756068777307456864272)) (node (node (lf 2751766533) (lf 8855337975369133785142) (lf 2751766533) (lf 2751766533)) (node (lf 1679501) (lf 7748263089678137262088) (lf 1679501) (lf 1679501)) (node (lf 136905641074869) (lf 16509747304) (lf 136905641074869) (lf 136905641074869)) (lf 8043492068447412797464)) (node (node (lf 25841409253391) (lf 963883578411368526) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804051) (lf 9076464693983683182604) (lf 14832804051) (lf 14832804051)) (lf 3195139) (lf 918817895323631640))) (node (node (node (lf 112711552868493) (lf 1134993975972691998) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845889723) (lf 747686058761961492) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 111060607123476) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 1252047979033067538) (lf 7822320301741961707564) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 1468220762757857351) (lf 2105448) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980467885) (lf 9076689888258703278118) (lf 16980467885) (lf 16980467885)) (lf 7379409277394614468624)) (node (node (lf 15503532199) (lf 9298239977124063477814) (lf 15503532199) (lf 15503532199)) (node (lf 122609439694991) (lf 666607518621007880) (lf 122609439694991) (lf 122609439694991)) (lf 1117028513516011702) (lf 9150341748868272947224)) (node (node (lf 8781505959233624260750) (lf 9298239996915272777818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667603) (lf 765688909446594572) (lf 7986667603) (lf 7986667603)) (lf 3326217) (lf 1134990677437808664)))) (node (node (node (node (lf 2483200005) (lf 7379481341585722294300) (lf 2483200005) (lf 2483200005)) (node (lf 11363716799950966136852) (lf 1157536164036034568) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384921) (lf 6051198666989325418510) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 11745353871) (lf 7379517376979811090472) (lf 11745353871) (lf 11745353871)) (node (lf 16980091061) (lf 1157540563961659428) (lf 16980091061) (lf 16980091061)) (node (lf 1810649) (lf 8781397866791225835556) (lf 1810649) (lf 1810649)) (lf 3342703)) (node (node (lf 1286173) (lf 7600977388355065577518) (lf 1286173) (lf 1286173)) (node (lf 13490512009) (lf 141300801011786) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796814) (lf 9002902914162754109482) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 7600977371862391160848)) (node (node (lf 828759099802173576) (lf 1116994970625966138) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448465) (lf 111059801817096) (lf 14027448465) (lf 14027448465)) (lf 138005018534075) (lf 6715425574329711493144))) (node (node (node (lf 9740205152083120300036) (lf 6715371534432717832222) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 135802102669479) (lf 909815644810723340) (lf 135802102669479) (lf 135802102669479)) (node (lf 16846151899) (lf 115458251046926) (lf 16846151899) (lf 16846151899)) (lf 3457325)) (node (node (lf 7674638256168252850316) (lf 7600959370658021179432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819226783) (lf 91270270484518) (lf 12819226783) (lf 12819226783)) (node (lf 958501) (lf 135250937036836) (lf 958501) (lf 958501)) (lf 3219847)) (node (node (lf 1318945) (lf 9298276001523035996206) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 1157560360137310318) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 115462277578826) (lf 16846315731) (lf 16846315731)) (lf 7895909108658213191704)) (node (node (lf 90671650296583557193433100) (lf 9298276015816687157320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 133605092925651) (lf 6272532573176966791180) (lf 133605092925651) (lf 133605092925651)) (lf 115457138711704186634616894) (lf 7896044216647034552344))) (node (node (node (lf 5033287691) (lf 783713205037154334) (lf 5033287691) (lf 5033287691)) (node (lf 12416639145) (lf 1157533965415399438) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 9224443971639603740686) (lf 8389369885) (lf 8389369885)) (lf 3342663)) (node (node (lf 116560313385109) (lf 9150548923247225389096) (lf 116560313385109) (lf 116560313385109)) (node (lf 1515681) (lf 1071950180607967274) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 7453250308979743342630) (lf 62129453998121) (lf 62129453998121)) (lf 6420151563962208682000)) (node (node (lf 12080971941) (lf 7896134305132256542774) (lf 12080971941) (lf 12080971941)) (node (lf 61028197556295) (lf 5460875831733246869512) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027414004367540) (lf 137454926381166) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 711652312464211992)) (node (node (lf 61026049777679) (lf 9150666037728258162766) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319253) (lf 8781388846397831544844) (lf 134704470319253) (lf 134704470319253)) (lf 3260675) (lf 9150512885654113337368))) (node (node (node (lf 112161729937549) (lf 6715398561528040243240) (lf 112161729937549) (lf 112161729937549)) (node (lf 4094124085) (lf 891801246838079508) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 134150351650836) (lf 6375989279) (lf 6375989279)) (lf 3227987)) (node (node (lf 5972893717) (lf 1080958477025542188) (lf 5972893717) (lf 5972893717)) (node (lf 118211393167559) (lf 16510099574) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980222125) (lf 9076743931454231822374) (lf 16980222125) (lf 16980222125)) (lf 711647914417700880)) (node (node (lf 1035927981531660455) (lf 7822320309438543102010) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125297862) (lf 90169080578056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528440393833) (lf 7379472332187444281368)) (node (node (lf 7583703085) (lf 1117024657439916144) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068499) (lf 115458116829196) (lf 135804653068499) (lf 135804653068499)) (lf 3244303) (lf 7526983236581629083676)))) (node (node (node (node (lf 1368207) (lf 819740902544556060) (lf 1368207) (lf 1368207)) (node (lf 134702591025317) (lf 141296371826696) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 90169483231246) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 1187857) (lf 8043600163634562908200) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1098968479837356068) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 7305676355290286866468) (lf 1777873) (lf 1777873)) (lf 3482023)) (node (node (lf 10478164998020239958028) (lf 9150512897748741242926) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486237360290627659) (lf 1107996569813041226) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1076488969238724782) (lf 945849387216158762) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9298086833846011674640)) (node (node (lf 1342097980676988938) (lf 927851482857455688) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 16174948553) (lf 134149546344456) (lf 16174948553) (lf 16174948553)) (lf 9298289549712696230074) (lf 6863008534118911098904))) (node (node (node (lf 13490069641) (lf 7822176178857304195102) (lf 13490069641) (lf 13490069641)) (node (lf 135252682408119) (lf 88520082128908) (lf 135252682408119) (lf 135252682408119)) (node (lf 16846119115) (lf 135249460641806) (lf 16846119115) (lf 16846119115)) (lf 3359035)) (node (node (lf 5570207763) (lf 9150485872852442087464) (lf 5570207763) (lf 5570207763)) (node (lf 466993) (lf 1157559255793827878) (lf 466993) (lf 466993)) (node (lf 16577781959) (lf 8781541981979301953572) (lf 16577781959) (lf 16577781959)) (lf 3416479)) (node (node (lf 270353) (lf 7822320306140008218676) (lf 270353) (lf 270353)) (node (lf 14832738507) (lf 1157562559697469558) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 135253487173706) (lf 68727597867093) (lf 68727597867093)) (lf 6641539518842936737816)) (node (node (lf 95119232770189) (lf 954875279644983372) (lf 95119232770189) (lf 95119232770189)) (node (lf 133055269994707) (lf 6051198665889813790732) (lf 133055269994707) (lf 133055269994707)) (lf 1056895) (lf 7896107267041817853976))) (node (node (node (lf 42332338626565) (lf 819742002056183838) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416622745) (lf 141296774479886) (lf 12416622745) (lf 12416622745)) (node (lf 14832853149) (lf 9224110708565712601108) (lf 14832853149) (lf 14832853149)) (lf 3457353)) (node (node (lf 5838675987) (lf 9150666016837537234984) (lf 5838675987) (lf 5838675987)) (node (lf 2105505) (lf 1157562554597195818) (lf 2105505) (lf 2105505)) (node (lf 1925323) (lf 11140923430) (lf 1925323) (lf 1925323)) (lf 8043465042451602014224)) (node (node (lf 161631296618535) (lf 8855392018564662329398) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028197523471) (lf 639585920856735752) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511255) (lf 909835983359918150) (lf 69827109511255) (lf 69827109511255)) (lf 6715371531134182948888)) (node (node (lf 131403384971407) (lf 1135020364251758670) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832803989) (lf 91268860657676) (lf 14832803989) (lf 14832803989)) (lf 3350935) (lf 8043744270026546003992))) (node (node (node (lf 43432789811215) (lf 8043564134837543878696) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 88520618999828) (lf 4094074925) (lf 4094074925)) (node (lf 14967070879) (lf 7748542319452104507412) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 972878685320454292) (lf 7896026214343152943150) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14430052551) (lf 1157536168196784198) (lf 14430052551) (lf 14430052551)) (node (lf 138554170245292) (lf 108863060230186) (lf 138554170245292) (lf 138554170245292)) (lf 7895981161854204739600)) (node (node (lf 57727112241189) (lf 9298059835337991585850) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 9076536749378697986056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775554777) (lf 6641611576436974796824)) (node (node (lf 11879702701) (lf 17247830049) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621101266) (lf 135249326424076) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457297) (lf 6346436651858344083484))))) (node (node (node (node (node (lf 155659) (lf 7600815248872875294748) (lf 155659) (lf 155659)) (node (lf 11879686289) (lf 738678858701897736) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 9076689873965052117004) (lf 8120901717) (lf 8120901717)) (lf 3227927)) (node (node (lf 9961593105864873598986) (lf 7379508369780556333096) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107741) (lf 1107974028952256532) (lf 8389107741) (lf 8389107741)) (node (lf 729169) (lf 1125981278891212820) (lf 729169) (lf 729169)) (lf 3408225)) (node (node (lf 14698373277) (lf 7600959373956556062766) (lf 14698373277) (lf 14698373277)) (node (lf 1035945575865450695) (lf 1157555959406379078) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129856700463) (lf 134151828045866) (lf 62129856700463) (lf 62129856700463)) (lf 7895990169053459496976)) (node (node (lf 92919941079177) (lf 8043744288718243676218) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965261) (lf 8781397851398063046664) (lf 7583965261) (lf 7583965261)) (lf 69827377979483) (lf 7600842268271616311320))) (node (node (node (lf 13745036271621) (lf 918820094346887196) (lf 13745036271621) (lf 13745036271621)) (node (lf 1098981675520925860) (lf 1157506477490077708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12765696389844770185298) (lf 93468018163726) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326247)) (node (node (lf 82209907429036952849072140) (lf 7600896320263237877800) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341879) (lf 17248337958) (lf 8523341879) (lf 8523341879)) (node (lf 9445732885817342951584) (lf 9224137738959569895460) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375481)) (node (node (lf 1302559) (lf 963865986225324078) (lf 1302559) (lf 1302559)) (node (lf 129207314784459) (lf 1157560358258262098) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194289) (lf 111063962566726) (lf 16175194289) (lf 16175194289)) (lf 5829873772398985314328)) (node (node (lf 102266259734699) (lf 963880279876485192) (lf 102266259734699) (lf 102266259734699)) (node (lf 50033618231379) (lf 9002920909869565952008) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658288700) (lf 7896026202248525037592))) (node (node (node (lf 110512261177481) (lf 7527046288075924013086) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 747686058359308302) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 9076707889463073259534) (lf 8389369947) (lf 8389369947)) (lf 3473729)) (node (node (lf 83418980840614172431630340) (lf 7896134297435675148328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564833) (lf 891806195512819754) (lf 1564833) (lf 1564833)) (node (lf 7584161865) (lf 9224281854147646013476) (lf 7584161865) (lf 7584161865)) (lf 3383707)) (node (node (lf 1351717) (lf 7822320307239519846454) (lf 1351717) (lf 1351717)) (node (lf 1712333) (lf 6272523563778688778248) (lf 1712333) (lf 1712333)) (node (lf 134706483601589) (lf 135254024044626) (lf 134706483601589) (lf 134706483601589)) (lf 7600770210677578252312)) (node (node (lf 11611185293) (lf 8855401038958056620110) (lf 11611185293) (lf 11611185293)) (node (lf 12544200349672429731860) (lf 7748299120674179547148) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105593) (lf 900803496814116888))) (node (node (node (lf 42334217805837) (lf 8043744273325080887326) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 1157562552718147598) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 7305676346494193844244) (lf 16980353181) (lf 16980353181)) (lf 3342667)) (node (node (lf 5838921759) (lf 783720901618548780) (lf 5838921759) (lf 5838921759)) (node (lf 1736904) (lf 14094180434) (lf 1736904) (lf 1736904)) (node (lf 16846250187) (lf 7748524314949199642662) (lf 16846250187) (lf 16846250187)) (lf 6346391609265000529936)) (node (node (lf 127005338443943) (lf 963870384271835190) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 81372987424776) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775538391) (lf 1099009158747635816) (lf 136905775538391) (lf 136905775538391)) (lf 7822176175558769311768)) (node (node (lf 8781442908838841073806) (lf 1080981566769725526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6376054867) (lf 93467883945996) (lf 6376054867) (lf 6376054867)) (lf 3383707) (lf 981868290106933272)))) (node (node (node (node (lf 2483101701) (lf 756690507761254428) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 10805641224) (lf 16174686353) (lf 16174686353)) (node (lf 14564384981) (lf 9076743917160580661260) (lf 14564384981) (lf 14564384981)) (lf 3490073)) (node (node (lf 96217938927759) (lf 8043591156435308150824) (lf 96217938927759) (lf 96217938927759)) (node (lf 16980091067) (lf 17248321572) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 7453232293481722200100) (lf 1827025) (lf 1827025)) (lf 3244399)) (node (node (lf 119859250970780) (lf 9150485876150976970798) (lf 119859250970780) (lf 119859250970780)) (node (lf 12101532535098593320968) (lf 945866983227408458) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507192058031) (lf 7748524317148222898218) (lf 132507192058031) (lf 132507192058031)) (lf 9150404794865009737744)) (node (node (lf 828759099802173604) (lf 9150566947541339553850) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027448525) (lf 7453250292487068925960) (lf 14027448525) (lf 14027448525)) (lf 1702428837122097210) (lf 9150368770466037219352))) (node (node (node (lf 22541666230281) (lf 6346436652957855711262) (lf 22541666230281) (lf 22541666230281)) (node (lf 7986421815) (lf 765700456734605324) (lf 7986421815) (lf 7986421815)) (node (lf 14967070931) (lf 9076563774274997141518) (lf 14967070931) (lf 14967070931)) (lf 3326251)) (node (node (lf 114908697059469) (lf 9297996775047603634216) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325087) (lf 1157536166049300518) (lf 12819325087) (lf 12819325087)) (node (lf 16242262246) (lf 11006705700) (lf 16242262246) (lf 16242262246)) (lf 3473785)) (node (node (lf 14966579343) (lf 9150666020136072118318) (lf 14966579343) (lf 14966579343)) (node (lf 128656686547147) (lf 141303753916520) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443662547) (lf 134153707094086) (lf 16443662547) (lf 16443662547)) (lf 7379400274593406222360)) (node (node (lf 1417261) (lf 981894678385999944) (lf 1417261) (lf 1417261)) (node (lf 1522266157712302098) (lf 9076870015751124008968) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 16980599005) (lf 819738703521300504))) (node (node (node (lf 2885787659) (lf 7600842271570151194654) (lf 2885787659) (lf 2885787659)) (node (lf 8120639529) (lf 10805690382) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 1098956382189453326) (lf 6241820701) (lf 6241820701)) (lf 3227975)) (node (node (lf 117110136348821) (lf 7896161319033439420456) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548449) (lf 945849391041364010) (lf 1548449) (lf 1548449)) (node (lf 7047028777) (lf 1125990074984235044) (lf 7047028777) (lf 7047028777)) (lf 5829855753602429288464)) (node (node (lf 3020201989) (lf 9150485880549023481910) (lf 3020201989) (lf 3020201989)) (node (lf 1695823) (lf 630578721601978376) (lf 1695823) (lf 1695823)) (node (lf 139104664330421) (lf 16778215528) (lf 139104664330421) (lf 139104664330421)) (lf 8855148807692109463576)) (node (node (lf 61026049810471) (lf 8855419053356566134862) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 6125057699778824273932) (lf 121510330785941) (lf 121510330785941)) (lf 3219847) (lf 7822347312344609701912))) (node (node (node (lf 112711552966797) (lf 7379472340983537303592) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845856939) (lf 765700457271476244) (lf 16845856939) (lf 16845856939)) (node (lf 8523604059) (lf 115458653700116) (lf 8523604059) (lf 8523604059)) (lf 3490125)) (node (node (lf 1252047979033116690) (lf 7896107278036934131756) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 179225630408775) (lf 15973228654) (lf 179225630408775) (lf 179225630408775)) (node (lf 15772262573) (lf 909818391173873702) (lf 15772262573) (lf 15772262573)) (lf 7526983229984559317008)) (node (node (lf 12282355879) (lf 1080963974583681078) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717199) (lf 8781316786604770230280) (lf 131405532717199) (lf 131405532717199)) (lf 9150697582724241866934) (lf 9297915701458217795608)) (node (node (lf 3288719377) (lf 1080983765792981082) (lf 3288719377) (lf 3288719377)) (node (lf 7986733143) (lf 9076563773175485513740) (lf 7986733143) (lf 7986733143)) (lf 3178765) (lf 6198817663272125448220)))) (node (node (node (node (lf 1171593) (lf 7600842270470639566876) (lf 1171593) (lf 1171593)) (node (lf 11363716799950764670996) (lf 945844441561317384) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564368585) (lf 81373390077966) (lf 14564368585) (lf 14564368585)) (lf 3473693)) (node (node (lf 13892837519) (lf 7600878305864728363048) (lf 13892837519) (lf 13892837519)) (node (lf 12684992669) (lf 90170758856740) (lf 12684992669) (lf 12684992669)) (node (lf 1810641) (lf 9002758795676143108132) (lf 1810641) (lf 1810641)) (lf 3408241)) (node (node (lf 10478020867438799912972) (lf 918829989951537198) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027399305) (lf 1071967772794011722) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796782) (lf 9076689890457726533674) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 7896125277042280857616)) (node (node (lf 828759099802157192) (lf 918844283602698312) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027432137) (lf 115457848393736) (lf 14027432137) (lf 14027432137)) (lf 1135045111048913114) (lf 7379508360984463310872))) (node (node (node (lf 9740205152083657170948) (lf 6862945487022662680606) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 135802505322663) (lf 1157536164304470028) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003407855819) (lf 9530310670) (lf 138003407855819) (lf 138003407855819)) (lf 3506477)) (node (node (lf 7674638256168252850312) (lf 7822320299542938452008) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 860289795624386718) (lf 141298385092646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577847527) (lf 137449960325156) (lf 16577847527) (lf 16577847527)) (lf 3244411)) (node (node (lf 270367) (lf 1116988373556199470) (lf 270367) (lf 270367)) (node (lf 1495245659191222284) (lf 1157562559160598638) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1126035163149394130) (lf 13556842570) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 6198817661073102192664)) (node (node (lf 11068316686594672459788) (lf 1117002667207360584) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 133605361361107) (lf 78074720927756) (lf 133605361361107) (lf 133605361361107)) (lf 115457138711704186097745982) (lf 7527172385566955733016))) (node (node (node (lf 5033517067) (lf 7600878300367170224158) (lf 5033517067) (lf 5033517067)) (node (lf 12416639129) (lf 909815644944941070) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 90169885884436) (lf 14832853205) (lf 14832853205)) (lf 3375433)) (node (node (lf 116560313417877) (lf 8855419032465845207080) (lf 116560313417877) (lf 116560313417877)) (node (lf 2105529) (lf 1157555957527330858) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 108862791794726) (lf 66527500509225) (lf 66527500509225)) (lf 7526956208386795044880)) (node (node (lf 12081004709) (lf 8855364996966898057270) (lf 12081004709) (lf 12081004709)) (node (lf 43435743043599) (lf 6051171642093026263048) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513849524) (lf 135256305746036) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 6346436649659320827928)) (node (node (lf 131403519221927) (lf 9298239990318203011150) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449557) (lf 9076536751577721241612) (lf 16443449557) (lf 16443449557)) (lf 3293443) (lf 9298086838244058185752))) (node (node (node (lf 112161730035853) (lf 7379481348182792060968) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124077) (lf 909815645347594260) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 135249863294996) (lf 8523603999) (lf 8523603999)) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 810743598894448686) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 127007486189767) (lf 17248993398) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554573144268) (lf 1098969576328986662) (lf 138554573144268) (lf 138554573144268)) (lf 756683910691487760)) (node (node (lf 1384489) (lf 7896107285733515526202) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 7453223270889304653832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955258445950812216) (lf 7527046284777389129752)) (node (node (lf 3288670225) (lf 1135039055949430896) (lf 3288670225) (lf 3288670225)) (node (lf 135804116164807) (lf 9396092940) (lf 135804116164807) (lf 135804116164807)) (lf 3293455) (lf 7600770212876601507868)))) (node (node (node (node (lf 1630351) (lf 7379535384781250838556) (lf 1630351) (lf 1630351)) (node (lf 103915996881045) (lf 1157559253780561928) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564270233) (lf 7453223274187839537166) (lf 14564270233) (lf 14564270233)) (lf 3211559)) (node (node (lf 9346855575561) (lf 8855256902879259574312) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 1157559255659610148) (lf 4228341815) (lf 4228341815)) (node (lf 2105561) (lf 7453250307880231714852) (lf 2105561) (lf 2105561)) (lf 3506545)) (node (node (lf 85837127663781805736230924) (lf 9298086850338686091310) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486230763086635018) (lf 1157560357721391178) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1974385) (lf 9002956957358282653738) (lf 1974385) (lf 1974385)) (lf 927820696531877904)) (node (node (lf 1342104577746755594) (lf 9150539933640156676168) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027399313) (lf 135249057988616) (lf 14027399313) (lf 14027399313)) (lf 1130536563082215610) (lf 7379517368183718068248))) (node (node (node (lf 11342651529) (lf 7895963155152276619294) (lf 11342651529) (lf 11342651529)) (node (lf 135252279746726) (lf 1071945231396356108) (lf 135252279746726) (lf 135252279746726)) (node (lf 9224371956933029675210) (lf 137448483930126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935)) (node (node (lf 679955) (lf 9298059825442386935848) (lf 679955) (lf 679955)) (node (lf 96718788214909369626001440) (lf 1157560355305472038) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 9002902910864219226148) (lf 16577781927) (lf 16577781927)) (lf 3441021)) (node (node (lf 1319071) (lf 7896107282434980642868) (lf 1319071) (lf 1319071)) (node (lf 1679563) (lf 5239505895649074839560) (lf 1679563) (lf 1679563)) (node (lf 68727597867061) (lf 137452510462026) (lf 68727597867061) (lf 68727597867061)) (lf 6715326495137909162008)) (node (node (lf 11611234469) (lf 1080976069211586636) (lf 11611234469) (lf 11611234469)) (node (lf 133055538430163) (lf 6124985642184786214924) (lf 133055538430163) (lf 133055538430163)) (lf 1056893) (lf 8043681219631762702360))) (node (node (node (lf 24740957921293) (lf 7600959365160463040542) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 1071945231530573838) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 6272640663966070390804) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 3691241497) (lf 1080956278002286632) (lf 3691241497) (lf 3691241497)) (node (lf 9445588753034933305504) (lf 13288874054) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925291) (lf 130853024677926) (lf 1925291) (lf 1925291)) (lf 5829873768000938803216)) (node (node (lf 161631833489447) (lf 954863185017077814) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912858300615) (lf 8781289765007005958152) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827109511223) (lf 1071965570348154950) (lf 69827109511223) (lf 69827109511223)) (lf 6862945483724127797272)) (node (node (lf 131404458746023) (lf 1080980467258097748) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443416725) (lf 7453232280287582666764) (lf 16443416725) (lf 16443416725)) (lf 3416479) (lf 9150548914451132366872))) (node (node (node (lf 43433863553039) (lf 8855220874082240544808) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094074909) (lf 1071945231933227028) (lf 4094074909) (lf 4094074909)) (node (lf 14967038159) (lf 909808495569223700) (lf 14967038159) (lf 14967038159)) (lf 3424597)) (node (node (lf 972878685320454280) (lf 9150404811357684154414) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 15503794375) (lf 945864784204152902) (lf 15503794375) (lf 15503794375)) (node (lf 138554572898476) (lf 111062083518506) (lf 138554572898476) (lf 138554572898476)) (lf 774698309201002512)) (node (node (lf 57727112241161) (lf 900822188511789114) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 9224110701968642834440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153058410315284696) (lf 6715398552731947221016)) (node (node (lf 11879702697) (lf 725156514947497992) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101254) (lf 137448349712396) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3490065) (lf 6420223628153316507676))))) (node (node (node (node (node (lf 141838208024580) (lf 7895963154052764991516) (lf 141838208024580) (lf 141838208024580)) (node (lf 16174686381) (lf 747686057956655112) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 7748542315054057996300) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 10671497359) (lf 7600869298665473605672) (lf 10671497359) (lf 10671497359)) (node (lf 12685107381) (lf 1157560354097512468) (lf 12685107381) (lf 12685107381)) (node (lf 106390194915959185433296928) (lf 6272640672762163413028) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473761)) (node (node (lf 14698373279) (lf 7822320302841473335342) (lf 14698373279) (lf 14698373279)) (node (lf 1646665) (lf 1157559257941311558) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 135251339690026) (lf 69826438094895) (lf 69826438094895)) (lf 8855220860888101011472)) (node (node (lf 97318121808009) (lf 9298122885732774887482) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965257) (lf 9002758780282980319240) (lf 7583965257) (lf 7583965257)) (lf 69827377979451) (lf 7822203197156533583896))) (node (node (node (lf 22541129293829) (lf 963856090620674076) (lf 22541129293829) (lf 22541129293829)) (node (lf 1098981675520925844) (lf 738678858970333196) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510733439179) (lf 7305676343195658960910) (lf 121510733439179) (lf 121510733439179)) (lf 3195179)) (node (node (lf 82209907429036952849072136) (lf 7822257249148155150376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341855) (lf 891803996489564198) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 108862657576996) (lf 1925351) (lf 1925351)) (lf 3408249)) (node (node (lf 4228112399) (lf 8855419035764380090414) (lf 4228112399) (lf 4228112399)) (node (lf 129207314800843) (lf 1157562557281550418) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731607728) (lf 115462009143366) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 6198808653873847435288)) (node (node (lf 128654538801323) (lf 8855419050058031251528) (lf 128654538801323) (lf 128654538801323)) (node (lf 1522266157846528083) (lf 945830695518486536) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14020102025499227422780) (lf 8043600154838469885976))) (node (node (node (lf 110512261243017) (lf 7600833264370896437278) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655833) (lf 1157516373229092878) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 945833994053369870) (lf 6241869853) (lf 6241869853)) (lf 3506497)) (node (node (lf 99516339658901) (lf 8855364989270316662824) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105535) (lf 1157533967294447658) (lf 2105535) (lf 2105535)) (node (lf 7584161833) (lf 945846088681275428) (lf 7584161833) (lf 7584161833)) (lf 3473791)) (node (node (lf 24741763391493) (lf 7896107283534492270646) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027432077) (lf 76974940848136) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028053) (lf 15972810856) (lf 139104933028053) (lf 139104933028053)) (lf 7822131139562495524888)) (node (node (lf 6936768500368374268044) (lf 9150548944137946316878) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262711230484) (lf 666609717644263436) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2105585) (lf 7600977376260437671960))) (node (node (node (lf 81000834017446539126980612) (lf 1080950780444147742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414197357364871227) (lf 738678859507204116) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1826911) (lf 9076563777573532024852) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 1252030385236410386) (lf 819749698637578284) (lf 1252030385236410386) (lf 1252030385236410386)) (node (lf 1736908) (lf 17248698450) (lf 1736908) (lf 1736908)) (node (lf 16846250155) (lf 891803992664358950) (lf 16846250155) (lf 16846250155)) (lf 6420178585559972954128)) (node (node (lf 12282306727) (lf 8855419040162426601526) (lf 12282306727) (lf 12282306727)) (node (lf 113813078204559) (lf 7453151213295266594824) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117028513516142806) (lf 1126034055449444456) (lf 1117028513516142806) (lf 1117028513516142806)) (lf 7895963151853741735960)) (node (node (lf 8781505959783715651726) (lf 1117010363788755030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426781003847) (lf 7305676342096147333132) (lf 65426781003847) (lf 65426781003847)) (lf 3178761) (lf 1080947481909264408)))) (node (node (node (node (lf 1409392645) (lf 7379472334386467536924) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 17248092168) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1098955282677825548) (lf 14564384969) (lf 14564384969)) (lf 3375389)) (node (node (lf 113810124972175) (lf 9150395800859894513704) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058221) (lf 1157533966891794468) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 7748380198661611896868) (lf 2105567) (lf 2105567)) (lf 3285391)) (node (node (lf 14631256220) (lf 9298059828740921819182) (lf 14631256220) (lf 14631256220)) (node (lf 14027399367) (lf 1157540566511796298) (lf 14027399367) (lf 14027399367)) (node (lf 132507191861423) (lf 891806191687614506) (lf 132507191861423) (lf 132507191861423)) (lf 819734305474789392)) (node (node (lf 792726454291169416) (lf 9298239979323086733370) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448521) (lf 9224137723566407106568) (lf 14027448521) (lf 14027448521)) (lf 139105067229403) (lf 9297942723055982067736))) (node (node (node (lf 40133852274697) (lf 6420223629252828135454) (lf 40133852274697) (lf 40133852274697)) (node (lf 7986470967) (lf 10805673996) (lf 7986470967) (lf 7986470967)) (node (lf 138003676356811) (lf 108861181181966) (lf 138003676356811) (lf 138003676356811)) (lf 3391789)) (node (node (lf 6493974569610265067656) (lf 837761898123837480) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819292335) (lf 945847192018108454) (lf 12819292335) (lf 12819292335)) (node (lf 958569) (lf 130852890460196) (lf 958569) (lf 958569)) (lf 3506553)) (node (node (lf 14966841503) (lf 9298239972726016966702) (lf 14966841503) (lf 14966841503)) (node (lf 128657491853515) (lf 141304022384744) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846348531) (lf 135253218738246) (lf 16846348531) (lf 16846348531)) (lf 7526974227183351070744)) (node (node (lf 33538124898341) (lf 9298239987019668127816) (lf 33538124898341) (lf 33538124898341)) (node (lf 1522266157846519826) (lf 5460875833932270125068) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9445872513900345000124) (lf 7379535382582227583000))) (node (node (node (lf 5033271307) (lf 7895990176750040891422) (lf 5033271307) (lf 5033271307)) (node (lf 8120639513) (lf 17248141326) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 1107963581578412046) (lf 8389369933) (lf 8389369933)) (lf 3260743)) (node (node (lf 98966516727957) (lf 8043744278822639026216) (lf 98966516727957) (lf 98966516727957)) (node (lf 2105533) (lf 1157540564364312618) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 93469628776486) (lf 66528037642313) (lf 66528037642313)) (lf 6198790635077291409424)) (node (node (lf 99517413531813) (lf 900819989488533558) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535523139655) (lf 8781280757807751200776) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863572) (lf 134156391448686) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 9150296712871999160344)) (node (node (lf 34637770743823) (lf 9298140911126400680014) (lf 34637770743823) (lf 34637770743823)) (node (lf 16443416787) (lf 90169349013516) (lf 16443416787) (lf 16443416787)) (lf 3227907) (lf 7896134288639582126104))) (node (node (node (lf 94568470151309) (lf 7600833269868454576168) (lf 94568470151309) (lf 94568470151309)) (node (lf 1126004373065261226) (lf 1157518572655034388) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6376087583) (lf 9932963860) (lf 6376087583) (lf 6376087583)) (lf 3162451)) (node (node (lf 1677893641) (lf 9150485875051465343020) (lf 1677893641) (lf 1677893641)) (node (lf 179226167279687) (lf 17248927854) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980517069) (lf 945847188192903206) (lf 16980517069) (lf 16980517069)) (lf 7600770206279531741200)) (node (node (lf 127005875364007) (lf 1116992771602710582) (lf 127005875364007) (lf 127005875364007)) (node (lf 131406606491847) (lf 9076464691784659927048) (lf 131406606491847) (lf 131406606491847)) (lf 1117028512710705334) (lf 756688308737998872)) (node (node (lf 7583703087) (lf 9298276025712291807322) (lf 7583703087) (lf 7583703087)) (node (lf 7986667591) (lf 108861046964236) (lf 7986667591) (lf 7986667591)) (lf 3244301) (lf 6346391615862070296604)))) (node (node (node (node (lf 1368201) (lf 7379517370382741323804) (lf 1368201) (lf 1368201)) (node (lf 93091568025198314593222676) (lf 1157540562082611208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 666610817155891214) (lf 16711885013) (lf 16711885013)) (lf 3490077)) (node (node (lf 13892968591) (lf 7822239234749645635624) (lf 13892968591) (lf 13892968591)) (node (lf 16980091053) (lf 141298250874916) (lf 16980091053) (lf 16980091053)) (node (lf 2105565) (lf 9224119724561060380708) (lf 2105565) (lf 2105565)) (lf 3441009)) (node (node (lf 10478164982626875768844) (lf 7896134300734210031662) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 972891882211819656) (lf 1157555959674814538) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1080995317913600174) (lf 9224263843047671382058) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 918813497277120528)) (node (node (lf 1400875) (lf 8855365006862502707272) (lf 1400875) (lf 1400875)) (node (lf 16174948557) (lf 9127657480) (lf 16174948557) (lf 16174948557)) (lf 1135045111048913082) (lf 7600869289869380583448))) (node (node (node (lf 10268844169) (lf 7379454321087469649950) (lf 10268844169) (lf 10268844169)) (node (lf 104465954168998) (lf 945844441829752844) (lf 104465954168998) (lf 104465954168998)) (node (lf 14698569931) (lf 130851414065166) (lf 14698569931) (lf 14698569931)) (lf 3391797)) (node (node (lf 7674638256168252833928) (lf 7896107275837910876200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 499769) (lf 1071947981584711718) (lf 499769) (lf 499769)) (node (lf 16040911047) (lf 7453376408669798318116) (lf 16040911047) (lf 16040911047)) (lf 3375485)) (node (node (lf 270365) (lf 1135002772065714222) (lf 270365) (lf 270365)) (node (lf 14027432139) (lf 1157560360539963508) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 130855440597066) (lf 2007157) (lf 2007157)) (lf 6346391613663047041048)) (node (node (lf 11879686315) (lf 1135017065716875336) (lf 11879686315) (lf 11879686315)) (node (lf 1089990970954121427) (lf 7453124193896525578252) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 115457138711701987074490430) (lf 7600959361861928157208))) (node (node (node (lf 1155085) (lf 7896026205547059920926) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 1157536164438687758) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 8781388850795878055956) (lf 14832853197) (lf 14832853197)) (lf 3408201)) (node (node (lf 954862087519273109) (lf 9298140890235679752232) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450145) (lf 1157559256062263338) (lf 1450145) (lf 1450145)) (node (lf 1958123) (lf 111061815083046) (lf 1958123) (lf 1958123)) (lf 7600743184681767469072)) (node (node (lf 1368103) (lf 9150512902146787754038) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 78074452492296) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982617780) (lf 137455329034356) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 6420223625954293252120)) (node (node (lf 96218744414351) (lf 1080977168723214414) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564368533) (lf 9224110704167666089996) (lf 14564368533) (lf 14564368533)) (lf 3318163) (lf 927825094578389016))) (node (node (node (lf 1171471) (lf 7600842277067709333544) (lf 1171471) (lf 1171471)) (node (lf 4094124061) (lf 1157536164841340948) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 137448886583316) (lf 14967070935) (lf 14967070935)) (lf 3293523)) (node (node (lf 828750302635262088) (lf 7600878309163263246382) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13893181639) (lf 17249026170) (lf 13893181639) (lf 13893181639)) (node (lf 138554573144236) (lf 1107976775717945382) (lf 138554573144236) (lf 138554573144236)) (lf 6420241635954756255760)) (node (node (lf 31338833174565) (lf 8043681238323460374586) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781587041621250719886) (lf 738665112659066888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 113643749955258445145505848) (lf 7600833261072361553944)) (node (node (lf 7583703081) (lf 1135043453995942008) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061571270) (lf 130851279847436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408145) (lf 7895918118056491204636)))) (node (node (node (node (lf 1630375) (lf 9150485866255372320796) (lf 1630375) (lf 1630375)) (node (lf 134702859460773) (lf 725157614727577612) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711884953) (lf 91268994875406) (lf 16711884953) (lf 16711884953)) (lf 3227943)) (node (node (lf 26939175854089) (lf 9150404808059149271080) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341883) (lf 765703206922960934) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 7748398213060121411620) (lf 1777825) (lf 1777825)) (lf 3252619)) (node (node (lf 10537312397) (lf 927837189206294574) (lf 10537312397) (lf 10537312397)) (node (lf 1486237360156401674) (lf 1157562556744679498) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 111225898279995991730552880) (lf 1098971775352242218) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 1080943083862753296)) (node (node (lf 1342104577880973322) (lf 8043744296414825070664) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16174948497) (lf 137448081276936) (lf 16174948497) (lf 16174948497)) (lf 2072701) (lf 7527091320773662916632))) (node (node (node (lf 13490135177) (lf 8043537107742221467678) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974287311014) (lf 1157555955514064908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810525) (lf 891790798524825614) (lf 1810525) (lf 1810525)) (lf 3375425)) (node (node (lf 1220629) (lf 900812292907139112) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1157562554328760358) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 9224263839749136498724) (lf 15503777959) (lf 15503777959)) (lf 3473789)) (node (node (lf 1319069) (lf 8043681235024925491252) (lf 1319069) (lf 1319069)) (node (lf 13758980237) (lf 5460866824533992112136) (lf 13758980237) (lf 13758980237)) (node (lf 66528305913909) (lf 14093713490) (lf 66528305913909) (lf 66528305913909)) (lf 6862900447727854010392)) (node (node (lf 11611234445) (lf 1117004866230616140) (lf 11611234445) (lf 11611234445)) (node (lf 133055538446547) (lf 6272559594774731063308) (lf 133055538446547) (lf 133055538446547)) (lf 1056889) (lf 8855337958876459368472))) (node (node (node (lf 42333143965709) (lf 7600977379558972555294) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 1157555955648282638) (lf 12416524441) (lf 12416524441)) (node (lf 16980353237) (lf 91269397528596) (lf 16980353237) (lf 16980353237)) (lf 3244363)) (node (node (lf 5838725145) (lf 9298275998224501112872) (lf 5838725145) (lf 5838725145)) (node (lf 14295867593) (lf 17248600134) (lf 14295867593) (lf 14295867593)) (node (lf 16846282987) (lf 134151559610406) (lf 16846282987) (lf 16846282987)) (lf 6420169578360718196752)) (node (node (lf 161631833538599) (lf 8043744286519220420662) (lf 161631833538599) (lf 161631833538599)) (node (lf 131405666967755) (lf 6051198663690790535176) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440148023) (lf 945866979402203210) (lf 66528440148023) (lf 66528440148023)) (lf 7379454317788934766616)) (node (node (lf 131403384938639) (lf 9298140915524447191126) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 747674510937079820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3449251) (lf 963853891597418520))) (node (node (node (lf 43433863667727) (lf 9150368779262130241576) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 1157555956050935828) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 9002920916466635718676) (lf 14967038111) (lf 14967038111)) (lf 3359067)) (node (node (lf 7969822190145161560200) (lf 9297978763947629002798) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127008023109831) (lf 1157540566243360838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 115460130095146) (lf 1957999) (lf 1957999)) (lf 7379481334988652527632)) (node (node (lf 57727112224777) (lf 8043708259921224646714) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465225) (lf 6272640657369000624136) (lf 5436465225) (lf 5436465225)) (lf 1153058410315055288) (lf 6862972505321892069400)) (node (node (lf 11879702673) (lf 1157502079175065608) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 7453376395475658784780) (lf 1777753) (lf 1777753)) (lf 3178773) (lf 6641584557038233780252))))))
set_option maxRecDepth 524288 in
private def p23580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff43ac87270ed61da43b3827d101120362dd85bf0fd1202622381150806203a3fec00d0012002c04d846900ee04f4098848f0ffa11ec087428d80ee04f4098847f08f6123c2448467027620243ac87270ede1da43b3827d022a16ec223860f0c22205c2f285dd0eca19fc34283e3084a160c2c585850eba1db4146880b8a8e16ba404c077027a04c423d848f01361ff408748078b761ffa400c161046d1ffe3ce8795053a1eba3fec13d0ff6080c14482dc8ff701bc7134469827a00a4013809f014204ec03b800b00120034011846904860b0416482d105aa096c12f825504c604c423384890916123423d847f090203e43fe87fb020203243ff8801053a226c44c8817112d200645488ab102e229a3ffc88d1112205c44547fb804e1ff4014809f0276002c004810f0ff62214401827d104204523fec5bb0b7e23823fdc027013e028409d80770016002400680230ffa1fec4108115101a201c3ff88011012100c152822f0a7a392c29b880b09fe16bc13681e69043002c00686110c2617742ef86410c720af41088891054a220a3fdc8210ffe09ec3fd81a11c720782410c27d111a223c44584470806207e08b880f890e184435d86848ffb04ec40787fd103b09f408a86130bbe18e410847fd900a01f43fe480f90e201f44434469827a03dc6f983ff0916106420e841f082604c414d82ad05620acc4078103018e207440f84690b7616fc4da446990421104234893d1c62251a410c93f1c62252240fc99d127625142df8e30903b25e42df897312ea25dc40bc44108d1203e14d880f114622ec449880304ee16fc12488139c1e0452407c0d505860a6c4748813102e208440f881d0b7609240ca814f101e09d40cc82bd0366190435d862e91d30b0c47481150c22184c30a85dd0bbe1784342867d0c6606540a788eb089a0f140da88ed11de16fc1f148eb91d625cc4838199036523a615f82b704ee0a044b9897512f223a42268e2f029e14dc112446988d2398a734c2df00e50a7614e8e309cb70b441608077082a399c72d87389ccf06840b181e0845f16fc10b86370bba190435382bd045e15d2732c163032518d631a87429cc710041d28487078a398634286bb0cf5397e155873f05360abc39e87531cbb16ec7184e5b80fa1d1472cc38f1caf0bdc18b4635889218d272ac48b06e9394e17b80208c63170c2e287510e9e112c141853b080a0f1c0da867d0d5618c2728ca291c9f01b41734e4d852a05540ca466d889e18d60da83350c6a1a243364e4b848a158415e8de31c9318fc723c6c50d85180e35986029c8b09fc1258e338a7a38ca721c78100fa1eda720c55d0ac21f72718c273048a0af471882109c7f1e4403e87d69c7b1df403e87a09c77064c71cc01f062d38de3bd807d0f2d38d6395807d0e6138ce10b82bd1c6318dc35d86409c5f16fc1e3867b0bba1a14353848707da15d2716c4d909f538ae30a85e10c6606d2714c4d909f1389e0678155177528a6101828f029e28a451382dc9c4b080c147814f038d386e13e8e1a9c4705046f9849d05b938860a781949c3f14bc2564e1d829e0a3c1124e1b853a120e24182109c3312fc2564e17851e080c16e4e15828203da709c4d9095938463d8807d0efd20d641a825f0e7d383e30b82bd0bc6191a706c4b903ba146a705c76d1bea22f2704c13d02821cd2703cac315820b72702ca9f15420b72701c2191c03060c0a94dff819e29bc06a4dfd909637d439c4dfb86660c7a537c4191be529b65368a6f05b937e60008d87863a361c0ce4df7897205ca6fac141083a03f26f9c14101f937c60008085063a17c62f886b30cb937be25e84bb004136b66d6861c9bdb197c3394deb9b5e0eba6f4c4b7095937861428de09bcf138c2e64de58d3e17ca1f2c4e906610f8e1f283e3090d173625a84ac8b6f192c2e6865d063911c62dd84710b6d378e2dd85b69bc316f422982bd023a190435d86108c8b0af434c869b0c89377e1e883bc8d6b19cc34f86b49bbb06ec0374ddb9b0e36326eccd910c4d375e1108154890718dc31c85dd0bbe190430982bd090604726eac6210c0f1a3c30349d58b8e170c4ed850313a9374e0e681d31495374625082db05b201ac0594d9b8a62366a6ddcdbb05d9194634086509b9f0c846e6cd87033d372e18b82e49b6300540c9462d8b8e17146d845db8bb618b26e4c62b0baf001c2eac5d70ba9371e6be82ec9b8b176c3124dc38c4a0bc46e0c5db0ca536fe35985f09b7b056c6ddc6510d02188a6dcc30705c536de32585cd0cba0c824b4c5c70b8a134c26a89689b6b0ebc6d9cdaf05e136c626984d513c536be3258dad8d6619c232fc69f0cbd36862e385c31b4136ae19f82e69b4b171c2e18da48bff1ac42ff49558a0e140c4aa4da9898625b233bc6810ced369e34786749b4b06f427b4da3839a066a6d0c33d09e9367e0e9815e9b3b2ccc1a98b089b37171416a82c7046e15a22f6c6b10bd9366618f8d97800e197c6cac69f0b9d364e01d80b49b2335b40ad4d8f8ac224d26c6c055063d362e2af89d89b1336141904d878c56361634086629b070d4c6c0c3211aff0bc46becd770cb935ee2e283f50acd24ae2e38927125614041904d798c56067a6bbc6b30c9535d634f86289ae70fe42b34d7182be35be3138d6d8d6618726b5c35305e135a62e381d90a29) (ReplayFast.packedGroup 6 0x1d76392873d0e7e0bf439d46a58406002c0068289038a085231fc4790c7d0a7e191829e8c7f18fc14f4667866606b4005800d04ca0a2410a8ddd14da37e433382dd067e29da333c33f14e90a6e03e807b1bf904561248199004a027c00580090046045414d82ab02110a6e16382c500ee042c14d8429871e0bdc23c8375085218fe454841509490a6e14d85bb1c7d04561248199004a002c004800d00460454307c1fd1cc9120e22a845705cd0456067809b021604243fd8289040604545128a2105b908565348a6705b9045603b809b00e20454108c39505ee11e41918374822b04ec71a8e3704fa045430985df0c72084410a824b0a6e23ac2e2841b0b0111b615582af100d0b863a280790f090a6e14d813b1c6a38dc170827d022a106c30888eb0bba092c32082bc88d30aac157893d100d119e0c981dd06f10f8e07287a085c30b1c161829b027638d471b827d022a18442ee8641057a09141258e3d11d615fc11a8192845b07f414081150c1e184430a85e50bba178436186410c6606cc0cb81e103ce058427f879d0f8a16ec6f1822d05790a7e1c788e90949099e39e80790ef909260118df3083a106417241a5834a01f403d884a834b217403c8904833300a40128027013e028409d8077001600240068023027a11a40cc8243058204c4233847b08fe12040d2810104921d7c3b787690ece1d742dd829f0b16099c12b82510ed61d642ad8273051b16cc13bce490579099e3b785bb0ece205c3b2858b053e1d6c2b0829d0b661d64361825d0bca1dac341840305be121c221876084930b44160807704b2094c130880d0492058c0f481e109c606a40de818e849304ec71b8e3d053a38420d2c077027a0b04098847f08f6122423382d5059204ec0d287270ede1da43b385bb088e205c08b87650c1e18442f285dd0cfe1a1424383e3080610943b585830b0a202c3b641a580ee04f41608131090211ec121809b04b2094c0d2825905a20b040878e670ff5069609d8e3f1c6a38dc71e827d054a120a0ccc46900520094013807700460a3415882b303321d7c3ab807d0ec612041c782f706f637dc010419984ce0a3415982b1055a0b1c14d8469027a00a4012809f014204ec03b800b001200340cc8481020606943e287af0f021e7440387bd0b76162c236827705c212941ff86670f82157412485b30d86179431f86a5057a15d413a85371c3a1dca333c41708221ee440b87ba85c311b42dd8391071a1efc3da8503088616d436185e50cce0cd213bc46108c60b820d2c38f05ee23ba0ccc28d025e0094234828d05660034005813b013e0ab470882b11c7a38fc2dd829d1c6e00a472180230586099c1638125013600240818277081e106c20a8e410ad618ec1998891023e01b440481a5062236ac6338c79190206641aa8df0912310542078e1117aa0c440a783b9180a20240d28c0d17da0fa40cc878884ef38fc71e809b00ee09dc71d88eb0ffa0e542ae863a8ffb15ac6f785690a620bec1fc463b8c7631645e5814f00e518ee06682e684ef16040c9857f0a96150c25e857105f60ef41fc4267851a0acc15882ad058e0a6c234813d00520094013809f0276002c00487fd0ebe1c9c3b7875d0eb61d5c2dd827700fa04543b1860f0c2212041c785e50bba18ec32082bd04921dac133841b0b16161c252876908b21db23fec28d05620ab416382c3057e0a6c2348029004a027c09d80770016002401187fd127a224415982b1055a0b1c161829b120d24f639687c50f5e1e742dd8277022a183c30885e50bba18ec32082bd04921f0413385830b16161c3de87c30a9211642d7493b8a5215a2483c13b013638f47218e3f1c2238d42dd8277022a18442ee8641057a09244758195029e01bc20d858104422f02475c7d300fa1e323fec28d05660ac415682c308d200a4012809f027601dc0058009001a1ff4403889189022242403c8070f892246475889091df0dd41bd84e111db0cf419748eb882a0e3c08788a911d30c441ba48a986460b9a448c0231121229e1ba837b09c21452448c38f1c751ff609d8e3d1c2238d471b82fd848a386a146c469027a00a40128027013e028409d809b00ee002c004800d004604c4244848b091a123c23d847f09020a3408087fd05220b7417e875f0ede1da43b387630b76205c03e87650eae03340fd88899cd2048a17ec29105ba07f4721888905f921c61a5807285fb07f471f8e3d10e2390417e811f17f615ae2b584a90add0bf618b82fd0ade31d23fec13b0ffa1d643b787630eba16ec03e829d0eae1d6c0b682368ffb22442dd880d0ffa1f12448c13b1122390c40087fe912304ec71d81fd1c6e384414e8e3d1113059c11b47fd8b020c5c2bf85290ff90a3603b813d026211fc23d848f0912119c2348025004e028409d800b00120a3444487270ede1da43b385bb088e205c08b87650c1e18442f285dd0cfe1a1424383e3080610943b585830b1616142a5875d0eda0a1c2d74889801a0024005809f004a11a4146809b00ee04f4098848f1c2e01bc240813b111207f471a8809050238ac08a488980460b74444888f801622360048bc0911308740ca48718b020c5c2bf8543104312ec2b848098ee201f43bb47fd897615c400f8236851b01dc09e813108fe11ec2338469004a009c050813b00160024006828d101a)) (q (ReplayFast.packedGroup 6 0x112424386850bba19a419a4445852204fc0fe82dd05560abc0b2880d07c60e3c13b85a5056a1e943ee87df0f661f643ed84051c8209d215ac0e50f46205c3d341658b02152c0b2857f0a6e152423885590faa1f5c3d887cd0b7a0ad2200c12900f204ec04d829b08e21e242d28787080211142dc85c30b8a1e3c3c685438a76112c226c4871cc20f1a222c38f04ee1e2c40b85bd0b7e1e3c3c685490b010846307821084eb16ec220858b090e09d42d942b584f2161c225844c84eb391c341416583fa16042a1857f032605942b842118276026c03b829b088a1274207841b082a1d243a787470b7e205c3a5821102ce0ad2108c747027e385c39b81050e7e084413a8634856b041415a4445871e11c43a484450e9e16fc2d28747102e1d2c13b82c70c62394439b45a5852204fc23080cd0b4a048a0b3c2f702ce00822d2c223029e39a2222c38f0b8a16042a582770a921d1c3a587510b7a205a17ec2151cd109de09f863e84930b9c23184a4848b008c00680090016028404f80250052066406781b9027601dc13b8127025201ec17e844507fe1274207841b082a16941f182a503fa04fc30287a50fba1f6412285bf0a7e0a7411787b304e20922302c1fd027e03943d487a30b7e092c31b853f102e0b7471787a70892119c3cf43e38f9e0a941f1444583fa199c302838f088a11c4152813f0c821e943ee85bf053a1ecc14582ab05ba15ac3ef855d0cd5190607287a90c6e19043d6856b0d4b156c335ca87023e290a320c13f05ba0aac3d6879b0ab60a343d3863f88b61f1231bc24b0b7e09c414c82bd0f56190429e85dd0c6e085a302c1fd027e0a943d082450cd618fc3e985bf053a1ec414582dd0b8618143ea466b85561f5c72e87b08ccf1e5c23885a58f3203941528792888b0e3c0fe85c50b0218fc13e857f062e14a4157882085fb01e409f813b00ee0a6c3bd82fd07fe122c249849d081e106c20a87890f1a1e1c2df824b0a7e205c717878b08920a7c3c142fd871e01e40948127027611143c685bf049611c43c480e504ce169417e85c30f1e181613f8e3285fb04fc17e84a48b4b116c230878b102e1e1a17ec24b0b7e11e43c587910ab60a343bf82fd04061dc413d8547857a19042ee862f03690a3612585bf051911c61c782f3062d111603c8129024e04fc09d80770b8a160413e857f0a6e1e242ac84290f161e442dd88170f0e151c222878e84ef008c006800b0142027c01280290332033c0dc813b0e7616940e481fd1cbe0a9439e82770c7e1d3a13bc0cf027e0664012809f0276002c0068003000216fc125829d04ee1cfc042828b0be60b742e885c30c0a1d44074827f0a7a100c11742a583fa05840c94277849616fc09f829d0e7e0a2c16e85c30b8e1d4c3a8874d054a157413f850104ee11c231fc13f0b8a393416e45a58e7604ec03b829b1cb20ffc207841b082a1d243a787470b7e092c29f88171c5e1d2c22482110e85111613f84450b0a11362d985a50d861b1435b428d84e6162c14642fd827e0a2c15482dc84fb0e3c09f847d094a118423182e681a70f7406941b9827e03dc6fa80c905c904561578800819f06640148025004e027c09d800b0012045412180cf04fa1d7c41b880304b6098c0938885037222ea13ec24304b2097c13087950e821cb417e87c0819f04541218199004a009c04f813b00ee002c004800d0046033c22687350e4e049c03d876308a2204c13e875904a209743ad80e50ece103c23e82f30ffa0ff2228c5bb0edd113616a82d3048604ec03b825b04c61134093807b08a210a40854451910e23240dc8804889b1fb440e8830819f045416a82d305a20b041218199004a027c09d807700160024006825904a6097c13080cf089a18fc5dd818302aa11440f0463f813611a61a5807088a3068431f444d8276099c226807905421c9439d81b90e9d113639c872b0ef61e3417ec127037309f42df8812822f01f403d8738819f045412f8259019d04560cc8029004a009c050813b001600240118115022e1d7c41b88031be604a41ff8419083e22d445d844d0b7e207a08bc1150332009401380a10276026c03b800b001200340118df50e6a01e403d87570ec6045c0dc8a25177628840a9815108520a3c0fd810d04930aac16e41b9804637d439a8763071e01c40dc82c5058e0aac157810d0eb611e422b80e5094a103c3b3422d8a5612b20dcc06f03f601c43338108822f37d439380d105be1d8422881170c2a17843358334822b06640148025013e04ec04d8077001600240068249022a1d043968079024e04a43c087b505fa28945118bbb144206e415f8468837307f4116880905ba1dcc0dc828903c205843ff42fd8016003403782fd0ff611b217ec72d0016002400682150d4a20043ca87af05fa1e723dac72d019e1ed440482bf058e0aac157893c901308b451487728f6b07f403781090ebb0aac7334115822a1d7404d87b50ff6223a403c64b05dd1fee15f806f029e088a3e2c47909491ed608a800d0eba0024005809b042a1ed23dfc41507bd0a6e14d82e0842b080c10a47b580de2f023bec41505cd08560a7828f04291d76124819900520094011875d0046183a3aec29b05c20344398c38f082a395a233c479071e0c8c233463f821a1d74241807b0e620e3c31f47318e621e5c3d882fd0f41) (q (ReplayFast.packedGroup 6 0x125c16d812310362a0c16a82550f5a0304113893884ab127416d82d501f5090e56b8a4105b20b3c1218a9c84a7046430b85e30d8216a2122c0b70e1e00b40ca88a08487071c0d888e6845f14cc0b3421580a60c7207cc0f90423171c2e184d709e907561d781b9800e19d434785d2833300cc30d818b8d62179a0b3c5c3087216520b2c6251b820bba08ac2d9058e007c00e81e081f3033c58b80f9022a02e453f411585ce0f4405e8b2281f3171c2e184f509b22cd42558ad500aa13f40d6819b0c52174433980f90b9e045417383c107a203dc59141159662170c2e384fd14fe12cc54c81c5147e003c00340f98b8a170c2a783c107ba0f3c53f8b23017603de21183ac819f171c2e184dd09e90286101814f0315027e24788a6804300a40128027013e028409d80770016002400680230332033c09f80f704860b5407c80210e6a1d7c03c807b0eae1d8c22881150eca07541ff848b0926103c20d87670ed6039440b875b0ed209443ac853f1c5e112414f8760822b0e3c16a813f08c21054252847d0489008607c813b013601dc129811502ce049c094807b00421e7410a87b680430984129825905aa090c01081b90422059419a87a50f321f74202853f045e09ec3bc825504e606843d9425585a20b2416081e10306393c0e3421184c2094c12c82d104861e5c3d087d30f9a16fc202853f053a08bc3d8827b0eba1dda0dcc13f07c2039419a87a10f261ea4202853f1c5e16fc21f8449056a1e7c23c829e80430984129825905a20b2420a81b9042211c43d287990fba16fc2b587df053a157401087b2842308443e741b9882a0984129825905aa0b4416483e101ca1e843c987a9071e09dc3d3856b0f5a156c146879b004306e408f8bd505ee060c010416780ee0984129825905a2090c09d87410e761cf43a785bf053a20d40b38747080a14fc117827b0eba1cda0b3c2610e9e01dc0b384030e92084617d82108373118409f81230eba39a20b3c46104c21d3c129873d04b21cec03b82d505a20b2416082430276396c0b1873703c209ec136822f0a6e14f42d78750822b094c07c811704ce0b8408a807901ca1e043c48165881e11c208ac0f9022e0b84129826704c2096416a813b0e821cec3a785bf053a20d408a874702ca103c3a48817020a1d2a0b2c38f04fa09dc3a488170e95045608b873105c103e616a82d10592090c09f813b04b6097c12a8263022a059c094807b0372221444988bb01ca16fc45b829d0826228c07c80c9116a101429f822f04f6059443641b984c6095412f825b05aa090c09f841d01f20324138838f04ee09d40dc888b11a6233446785bf080a14fc220844c84eb039444d8883112e227c22084050a7e38ba138c2d10592090c4648887112a230c2df84050a7e0a7411788a504f60594437416784c6095412f825b05a20b24121813f106e20c44198841083a16fc07c829d019220d441d84050a7e08bc13d882d02cb068408f8153038d045608a883700f221d208ac115027e04ec20e80f90192059403c887301ca06e443c4165871e09dc420883b107e06e42df88171079045608a807900f621da08ac82f00fa20e207bc0cf033200a40128027013e028409d809b00ee002c004800d0046045407b87350ebe01e4093812900f61d5c3b1816502ce16e42e185c51c161dac13884450ec909c60668a2514d209260e2815082cf11440b381d5081e09163b380e50eb605b4729416785220e3c09f8461082a0334252812308fa1d9c072875b055e0b740fd8e6882cb1d640b285b90b8617147058e450ed505963ac875f071e04fc22881670eca07541ff848b081e106c3b3876b01ca205c125853f0eb61da471782af089611243b681650ec107563b2838f04ee06e43b488170ecd059e3af841502cd06e61c7813f08fa09220b3c7590ebe0e3c09f8461094a11f43b787670b7603943ad82af02ce0b740fd875504f606e43b5824b0a8d06e6230813f11120f742c041678ebe09c414a82990eaa382c33682df0ec103de09f813b00ee03dc6f98df5018e03241ff848b0936127420f8413106e221445a88bb116e01e403d853f0b7e092c072881710ea22cc71788931172112c22482af117a22c40b2c29906460b741bc81d5046d0456067813f033200a4012809f014204ec04d8077001600240068023037205943a08079024e04a403d87810f6e07f408a829102ce0b74157879d042b03943dd83010423058c01041678b72170c2e287c30f82059c06684450f71059e1638a25042a21c208ac1fd027e1e54236811505ba16e42e185c50f8639143e0411585160a643e185bd022a1ffa0b2c023001a002400580a1013e00940148199019e06e409f813b013601dc12282910422049c094807b02ca0ffc24e840f083610540b381fd07c60b7415582af0ad60cd414d87a50fbe1ecc72082750fb6119c31d429b855e15ac40681fd01ca0ad43d687a908ce156c31d416780f201dc14d878901ca059c133416580f604a4093813b013610040b285b90b86171417e82a508e21f4c3ea87cd088b10142a142a5854a17142b584450f4a1f7c720866a888b171407287ad0d4a1ea219ac7a301ca1f6217ec2c7019a0bf4512416583fa0a4409f82dd05560abc0b2880d088a11c43eb87b10f421f4c2ae85a50f9a101413a87d108b611dc25283950f8e) (ReplayFast.packedGroup 6 0x1a4011811d0b8a0b5416781ef09ea12ac2a781f3104a033411141ef8b86171c27e81c505aa0b3c112411d8b8a26fc2e189c105aa0b3c29b853d0a7625044dd8229017e033406588250f9604dc2298285023a102c12780f50143184435d860a80d317144df85c31382171c4de80690a7a250405081ef09a22302034c5c30b8e13f40e285c5137e26f416c82d5032a23042688b2b09ea12ac034855083e7170c4e085b9026e114c14285a90d82178c30b811a80d3170c2e384fd0b8a26fc4e089bd0b7209340fb84d103e601a44128453050a09dc2d484850d7e1484123c5e10d3107ce2e289bf0b8e26f426881f7049a16e424e82db05aa1c5c038838b0a421a5c2ef86a90af2101420589bb0f96033407f41ef8b86171c27e81c500ae17144df89c1137a16e425082db05b20b5416785370a7608a44dd80bf019a032c41287cb026e114c142811d0816093c30885dd0c161a5407a80a1118207dc01685210e2e0e0405a808b137102862e189c10b8a26fc29d89bb05aa171c27e81c5059e14dc11480cd09420b6c16c80a100e2006c05a408f85b20b3c06781c6811b01b406e808f017e091c2e385c50b8616e424b82db059e023429b81ef10d6219c43484cf04ee15e43fc86a90246177c34b852103e607e442480690de507be24782db058e04c400a8a0e836b0c34356869b0cb5023603680bf01ba0384047808d060e0b92047c5c7091e0b6c163838707120dfc433871f13ae023c098408d893a125c1ef82470b8e128424782db05b20b1c0da808d0262219c0fb81f910861bcc01c80b4811b171c046886703de07e442980890de502362e385c504e60c3432d85e10d5a09d44f981ef03f224d4046872084eb127424785c70b7215e42bb855904ea279400e83fc84eb170c0f781f303ee07e413a853d0e46023449b427585aa0b3c13a808d0e121bf404386f484eb0b5416788f511ca021c44041b5891e0b6c1638275036a04c213ac5c70b8a16e44338869099e0c3429086590d561a5a0dac0770746091c09c85c70b8a170c2dc8273061a195432c865b0bca177c2f0867f0bf21a5c35680a70a421c7c4fa89f313ca06d40478579076216842d189d713da11ac21242738b8e09cc26784d504aa2372139c5c70b8a27cc26988e104ab006c125c2d905aa36c20dac077048e04e42e385b90bf2190c05382bd0e3e0a840468930810f053c114406d810e17144b785c70b8613d413a82550b8e170c04384f5036a17144b7897100da02fc125853b0a7a257449c80cb019a0b7c3d6881b129e04e4229828504e61774308811884e7171c4b683870b8a25bc12785b9093a123c32b86a7061615dc1f7855907f62592125c06d017e06d42e2896f0b8e25b42e189710b72128416d82d90496206c09b8453050a09dc2d482bb049a093c35c86c111421eb42ee85e30d2a185c290811d070e0e2c02b894f0e1e011c05b424b80da02fc2e385c3010e13d427b81b50b8a25bc4b685b9049615e435386a90d5e17742ef85e30d721a5c306827b0f5a04e407a802304e61c3c0fc838b0a4109ee2e189710b720324063895d1272112c13f85a88497093c12587ad018e24e2036c2550b8e170c04384f509ee125c16d82cf04f609f440d806d024509f60da85c512de171c4b685c312e216e424e82db05aa114c14285a904ee1ae415d824d049e177445087ad0d2a03fc2908047070e253a13dc5c512de170c4b8849d092e14dc29d83df12b909de14284530af216a435386bb0d7109d6202840912ba0b7c4a7427389420b6c16c806b016d09562e185c504aa099e29683cf0a9d09562e2896f0b8606d44b882458a722caa10bc5c50b860b6416a84ad0aa212fc0a7818c836b17144b785c71b51021e2e285c305aa0b3c2558087036a099c1118550836b17144b785c312e214e40da85c70b8609ca0dac1b5010e12ac2e2896f0b8e25b42e189710b72125c16d82cf0246206c22982850b521ae42ee86950426153c12282df09fa25440a78385114207dc268852084270b3c16a8226836b021c25585c512de170c4b889390aa214f40da8254810f17144b785c312e216e405f8087028a084c49c81550a7a09fc12584ed042e254431c844f0bbe1af42d44213810e084c2e2896f0b8e25b42e1897115e214ec4ae824505be13f40a788a104e3134457542458b8a25bc2e3896d129e090e2678aea842712ac2e285c304421542043c0bf0b8a25bc2e189710b72090c04389390a7a09fc125824509da254422785a90d7a177c31c8212848b170c12185c704e1090e25585c50b86090c1ee854e848713741228242810f12ac2e285c305aa0b3c043854f0449021e06580cd010e1eb2122c0bf0b8a25bc2e1897109420b6c16c82d50a7614f44ae8939019603343d6881b0272093c2058453050a046430885dd0c1603d40118245010f17144b7840b049e02fc09c85c312e2206c2298285023218442ee860b01ea008c34285c712da16e425082db05b209d4276895100e20e1405a84870116021c4ac847310b509d62e385c304e106d613a80bf00ae17144b785c712da170c4b88145038a239c0aa81f3050606d431985e10c2a2bc429d895d019603343d6881b0272114c08e42758b8e170c1338273838a09c61a584fc84cf17144b785c312e20b541678229127214f457842638a32129c28b4255859e)))) (q (q (ReplayFast.packedGroup 6 0x1a44148123019a128424e8dca811b171c25082d905b6015c05b871f010e287404e8a610542127416a8df2810f0b3c02b849705b6171c03488290246170c4fa85c513e614ec29e82a480d3015c2e185c713ea17144f984a105b60b6416a82cf058e023405b8e230e3e1f9c043806900be27fc077802d144a23741398a410a7a250c27e80cf1c49021e2e285c713e60b6416382cf05aa023471187e7049e102c25082db00ae02dc38f85c313ea0a1422980a3018214ec29e89dd12860b7c4d88031005e27fc050805d017e021c47940c18146128402b85c705b20b1c16782d5011a388c3f382db016e1c7c0898a1d148203bc017802d00ba2a0c4d888dd11e60b7c11480d68147128402b85c50b8e27cc16c82c7059e0b540468e230fce093c20582db016e1c7c2e189f5050a114c09b85b9093a123c29b80950b521ae42ee86850d4e15d42ac83fb13ca0fac1f68a39142e028c243408d8b86171c4fa828508a617144f985b905aa0b1c01180c313ba03d43f3840b049e0284060853701f601a416f89b1011a16a435c85dd0d4e15d42ac8017047d03ee25082d905b6015c2e381370b8627d4229828501f6046c02f871f002a02ca060c5c30b8e27d42298285004603d43f385c513e6102c12780a10182250c05f821281f7171c01180f50fce170c4fa8453050a17144f9840b049e02840608943017e0b5416780fb0a6e089a07dc6170bc61b042e385c313ea114c14285b90b51028609b80a081eb170c2e389f5050a114c09b85b9093a0b6c16a80fb052202fc12940c38b8a171c4f984050b8627d429d828508a604dc24e82db05aa030c3f380fb017e04e2061c405026e093c06180a181ea028408c41398232184c2ef867d078d02a616a82c7046e12f411d40a587ba155a04fc5c5127502562e285c304cd015e2e38057012a1f9c15085c70942123c16d82d905aa0b1c15780b480af171c38f82b5014a01044d88389091e005416382db0262219c00b8019004602543f382d905aa063402b81e1126201e404f8a471ba60a7c25a8a5e813f171c052801705b20b1c00a871f00460ad402089b107120b540c6805703c20064250809e80af05142e380950fce04e402b85c313ea065c0dd88f3050607c40d980a90c5e1aec2fb40a5856a171c38f84a105b20b5408e81ed13620e2412a819302c605ac04fc09f014907b60f782b4814b0ad42e3871f0b8a27cc04a87e7081604e402b85c313ea16e44eb82b91262098c03e81ed14be294c052835906a617ec52b85e1067e1a1c034844f090d0ae62e382d9058e058c0f081e909c6144a08ec2d905aa047215ac5c70e3e02543f388dd056a00c401684a1093a0c5c15bc5c7091e0b6c16382f7003a275c500813100f6219a15ac5c7012a1f9c24782db05aa0b1c00a82af802e04c443380dd046e01b2150c01d002a006c15042a593ba03344a142a18942127416c82d503260c5c018429f8b8e127424782d5058e0ff411f89e501c201b214dc11f01a10a462e185c713ea17144f9853b0a7a2774065894283eb074455c409585b20b5416782c71c46015c2e385c313ea17144f9849d05b60b5407d80bf007a00fc04a8037002a237406488670e3e09344fd8a5b03ea049c6f0811f105109f609b846f101e046a0efc5c70972077c28a42798b8e17142e1854f095613da064c5c70192133c13e40c98b8e03244d8422985b20b5471041038b8e170c27b4095893a123c16d82d5058e37cc00a813080870a341e085c509420b6c16c834b05ca08a404a813902761fa43908043016d02562e2822907820b9424e82d5012a101c14d87e882030d4c4ec409584520a3419e844b017e16e40808279012a0a442434095851a0cf411483c105ca1714250849d091e02544f8810310d211cc4ec8375053b005418b4103893a0b5408180d1053700fc6f940958b8a1284247846b08de2764434809506e909e622580bf0b8a16e424e8497091e1a142ee867b0d720f142d383a30b0610f44f883a507f2279a080c5c5089616e424e848f050a09e44158993020a04044f8886908de0a4424388170d0a279c2ee867b078a0e8c1fc42918b8a171c4f984a1091e0e041c589d90e42022c1ba422987820b94183828d06960cf4199844b017e17142e185b90942127424782d5058e14ec20283c70cf619f42ee85df0c161a1435386bd0b520adc15c82850aea156418b802301ea0a442a7852d07ee0a6c2af82288537209c06387de852316e45838b191482013c14882959b8e0c72148c34f06a2121a146c3c105cd09fe16a82c7046d09f626a88dc8193134445f40c78b8a170c06480c70aad09ee0178a1a84ef0b6416a82cf058e005c71140318b8e17144f987e711ba26c426a8031143509d6137810884e70f74173427185aa0b1c11d4229847601b20fbc4e31ad107be250849d05b20b540208e3a823b007c0c9408f84da165a034c5c5137e171c4de85c309fa01a404780cf1c4a09c4460408f80d2170c2e384fd0b8a26fc4e084a105b60b644a081f30a7a290404781bd0422054c08e8185016e287438b809d0036298208ecb3115ae0b6416381e31576073448a408f8b86171c04784fc80d3170c2e384fd0b8a26fc4de8057038a01a4011811d03de07cc59584cf09a2265402088c083e7171c2e285c30aa212ac27a41ef80ae170c2e384fd038a) (q (ReplayFast.packedGroup 6 0x129c6d284b11519100632685b10d3e1a3428542b5856a102c58442b587de101a152c5c7056a245a060c2a5097612a425385c3018216542e2849d091e10e4054c0a9080110764a9855d138d104e2e385c513c615744b0440b87d62bfa185c5c706150a96152801b149d0a960608a4f003a0a92204c4af15750a9625384a90b8616541528aef05b20b1c0f185c70942123c16a823908760dcc1c3806d12aa09ec47b8d9d16390a9625b824b85aa0b1c11c82a504962bac1c08387870e2a92203c3e916490c2e468862d134103262e2803101920c2c26989b487db171c2e283ec880b1344269890c880724b443e84d5121510061fc856a87ff12a421b83be81830e9406042bb886e0aea1f6c92310f2134449043e387de0f1a1d2c33d07490f1e17883c5800e192c35985ca874b129c2e385c309e90e2635988068703171c2e2838112d2252c268894c870f08c457a4385898a22ea1c0c5c70b8a227444f84cf11250306060835086ff258444c84d112c50d4616c82c705aa0b3c70340c181822b8a157cb1d15f6127424783fd07de249213dc49d091e0b5416383fd04ab08fc07e40c184f6128424780c1097a12ec1b98255055e0d421acc0550b86247c48e85870b0a373a1a8c2d9058e09ec25e81e30942123c25d8373054a2bbc575830d069f0d4c56f4335918e232426788b28617171406488e0855f12f415742a1839a2a9212ac2d9058e078c2e18a6514be291c5298dd306a6247c48e85870541030613d80c1097e095457a849d091e0ff457b8aef0b622b7c1a9830a81fb171407e430d8b8e171448d8919099e241215ac9cb0a062712060c27b056a030207ec0fd061a15742ad88fa861b171407e806d0abe2492185c3ef13950ad657b82b515d62bd416c82c704f6078c2e28aef0b6200c449a84d104962202180c6b30d150bf61a68320856b09ec157caa5039a2bba10bcdc302bd030625484a70b8e17142e182d9058e29941298a5f14c6079c2d88031042e084c4ec8a5b0182133c2a7899b05be13d210bc0310952129c2e385c50b8624d448f835314a6296c06084d11102085c27b427b95c609ec0e484b7096a015457b82b5055e067c31586810cc6129c2e385c309ea0ccc6c6842315ce0aee254849d091e0ff41df42b9966e025459242af8b8612742478037055e2b7c57a8ae707ee0f9c15bc9df0b0e278215ac497091e0abc21e40f99b1a0ccc07c42af95d60a7e257809515e109ee57185c704c60d3425b8195096a015413d829f05410a96250849d05390a8625385c70b8613d427b8333035a09da14fc055006e0c8432e86b30c960a7a01bc58b0b1200da14fc4b9049612dc25385c70b8613d427b8333035a09dc57582910b0e0a7c1768ade853f17142e184c9099a237a148c5c50062131c26188e084f7129c2e385c304f60c7419984f484f71974359864b04f50a1614189d10b0e273a141c5c312fe260c2c2898084f72cbc59d8b0b095e0bc459c83e7012a2c9a13bc0551b0d099e280870700f6214212ac4a1091e12e425f837284a71284247819506f1093e2578b18849b376c0ce42138a0e1414018420d8e021c4c03f86ec832b129c250848f032a12dc1ba41ed920a266c2818996836b069438841b3810a001c6ca85f2832b171c16c82c704c6144c25c81e082db142418e8d850d2103f647e8d8f124500f601e80fc82cb0e7c10680b482730e5422b84a48247170428f411d8a9a117c2d74119827e048a089c40f08fa0e3c25240fb89e60b9a07ac52f0b2d035e59481cd156901060b2815c806f2bac01b85c30b8a27dc01884a1093a133c26889b711c6010418b4037803a00da052c4bb0149031e18981948183298452d857314c502fe26e8da4814f13a46d040a58a6235ea051c33f00e100fe16d848f058e04c201bc5c30b8a27dc01885b905b6128424e848f058e00fc4db8387099e10240518023003204c44358a5b1602029c3f58037007a1c8c47181f900f609344ed837b09fe147c34c869b0d5a02942bb40a78b8617144fb84090062133c1c385b9093a123c12780df13d20ff42ac81b50aed02962ac83ef0149028e01885c30b8a27dc01f89b7099e0b6c250849d05b20b5405a872301fa09ec3f5403f8942127405182f7062e028c06084ff05ee00c42e180c30e460e2c0fc85c513ee16e416d849d091e0b1c020803f0262238c3f5886b09a20934205851f0d321a6c35685770ab202fa051c5c313b6028c061872305b6127424782d5058e03f409887eb10d601ec500802d03de238a051c0a300620e042e180c30e4607e409d85c513ee16e416d848f058e008c020813111c621ac268807b0a3e029c34e86890bf9030e16d84a105b2364a051c5c30062171424e848f05b20b1c27f8505126e07a413b816d002e007c3f589710ffa028a060c4a1091e0bdc1bd40bf81be02961fe89e881470ff42e180e113d102863448616810f14a425640698b86023202bc6450a41010e01885c5132613444574031806200641678057092e0b6c2e380691052048c04385c313ea0f7402189dc810f021c578408d89b21662018c08700ae00c40468a408063015c2e3806910520b3c24b82db0246170c2e280a50b8e01a441482cf00ae125c16d8123018e02842e387e709420b6416d8057016e1c7c08e88dd006200b415b40a18b8e0b3c02b849705b6) (ReplayFast.packedGroup 6 0xadc0b7419585b20b1c05480c100ee078416a85590472065425b81f508060be407e41958ab202a4060807700fa127424784c106060652054c0a915d50c2e2e7800685770cfc19640a9815212fc250849d074a030403b84a700fa02a425f848f094212e41bd82b702d1030e25f84a1093a0e92054c0a9156a0c2c03e40a9818201dc16382d9015207a425b84b50a22072403e84a701862cb4584833500fa129c58480c1060e0e1c15d844a86ff0d5458e433582d20aee1aa82ba81872bac0608077058e0b6405481e900fa129c25b8511018605a456f835504f62b8a061c0c100ee0b1c16c80a903d212d416a8239096e14442e282db093a123c1fe83870262030c1bf806d0ab6255c17ac85900f61c320b4c5c7066a05a426a84d1132d05a62e385c513a6134c4cc40a980fa030425380a902d212dc25d8abd165a2ccc0e9840305ea05bc1ab82bb84f62c720b4c0a9018201dc250848f057605a455e84b506f611bc0b78ab482d30aec253807d018201dc2e184a1091e05a41bd827b080a247c0b7891d0182101403e84a7045e17142608b0116522cbc589858500a60c8432e86b30c9618741788d9f07c208ac2b542bb80fa0aec55a830b812a102215dc3ed02d3030403b85c70942127424784b504c60c2c1ba40c982fa0572054c07d094e02a40648169045e0aea0b4c55902d10aee25b80fd05f2100c594846d165d0ade202827b886e0cc2064c0a90ab209ea054c559094e06ac06082bb096e0ffc55c80a904da0ada054c2f5019202a21ffc4b707db03040e98aee8577156406080770b8e128424784c104c60aec1ba430b87fa0c2a1c0c4350b290c2e1ff807c8577156415d807c86070ff41ff42558d1e1a820b4c2d5058e08fa03ec07d097605a457a416f8b8e171443b891b09a224620b4c0c100fa12fc25b816f03ea05a41f08077058e0b640f484bb05aa09520b7c07d097e0b6416a816f04a700640c9416f894e030403b807d097e0b1c16c84b703d206ac136807d09760b1c25f82d5047205bc12980c100ee0b6425b81e902d20f8428582b78b8a084c0e98ab5157a2afc2d8803113b213444654253860601f2064c2d5058e2ad455e80c90ac208e41c04169818201dc03e84bb093a123c0b4803f07f6030425f84b703ea01dc16382d903d20fb40608077097e0b1c16c84b703d207d449285c51246171c49084bb0952129c2e1825305ea24242678b29165a16c428c8b2e82d301f425d849d091e0fec0b480c100ee01f425f82c705b212dc0f485c702de084c4908501124905be03e84b715dd05a6253807d097e0b6416a843f018201dc03e84bf058e0b6425b81e90976127424780a907f6171c2e288c5138a271c15284d1165102a60608077097e0b1c16c84b703d212ec16a82f505fe0c2c55a8b29165a074c12a407d815212f415a82d9015212e416380c100ee01f40f3849d091e12f41fb84a106f60adc0b7816915de084c1ad80fd161105be24784a1018201dc05484b906f6127425e83f705b20b1c03e81e7056e05bc18583a5802e0c5a15bc4bd0972171c2e289c51396271c1528b3316521574268895302d2231203ec4a9094e170c047807c82df2c041ad8b2880fb02a425e82b50152129c03e81ab02de127424784bd07ee12e424b82b7074a10f215bc48f0942030403b837b0b8a0f9415b84051676107620e89ca80fb02a425e82b5094e171c2e18425093a123c05484bd07ee1284060807709720dec25381a70166101419683311ba2041c1f6807d00fe1bc2059c2a515dd02a605480b28807171420143358b8e171419a40b389820b1c16a8239093a123c1fb80c100ee0b6405981e108a211cc24281cb0a1703f457a44858a2e2b62228c0b3018201dc16c82c703c20b5411c849d091e0fdc228850b0a3e064c16382d5047201dc2e385c505b6123c1c3813112c2258c24284cf008a251a28fc2c705aa08e41c3837f8b8e17141bf451988761652238cb0b08e22cea239c519157911462e380fd04c62c2455e8b2d069a147a059c473058e0b5411c849d091e0fdc060807705b60e1c09882b5018201dc25382db09420b6447d88570a22254c03d870b01661144243c1bf0351114622888fa88e70ad40608077091e0b6c1638131070e129c0e481a705aa08e424e83f70b8e171425082d9090a25844b180b3037606342398aea88df2aa41ad8ab887db01dc2e385c505b6128416c891712422494491884f0a0201ec594870507da133c05a804512111016243846f1609100e201840510fe133c43a451f8b8e1714490892305e213446de41f583ea072c0e98ad483eb07d4550451995520f9c5584517959e0f9c563450b95a2072c55a45059aee189a243c35706b62bea242c70b00f2215a239c4d1113111c61f38b2688df0d5458b446d8b6201b40648231156911ae2e2803113e2134446c44678b8e170c01889eb0b0e262a229c33305c5114625383858b8e170c212430b8b8a0e1418541ed8b8e07b2227c5c31392272c2c289c2889b170c4d2899f0b0a268a225cdbb02bd0ade2e182b7006e26242c289868803100417844498d3e1a32222cd970641101e036850112c10e1626184c707090ade2e182b71309030620380c088830b5421fcda5031902a62e2849d091e02a2201c5c70b8a100a203c40715d510960d084f68817001c2ea8622880f))) (q (ReplayFast.packedGroup 6 0x1882076c0bd07d608c4076455d87ce0bba227c0bb089d156e12c81928a9b0fac11884508a93142c332445181721142209c35508250ede19982e684830edc1f082e5060e0bba11ec241058208f2209c41305d9151e21083331b19150e22f859a8a7f0f3c173453d8a660efa29bc00b02d5149e1a985b71ad514861908ded0759147e1e183aa8a3301f4315451783720eaa288c23102bd142e2ed819a8a0f07440cd42eb86a60baa26ac34d0a35134e0e5815e897f35c40cd448781762f02242c2e505c6103422e84a488e30c1c1e082e488df108418f446d8396066a1d3c2e707820e9a232c17502a1114e1aa8d7f06391146077800b01d6181c0b5444f80160dda225c4b9088f137c116443f84d210fa220c21b1c0110fe13582dc843b08740aa429988ca0a6408c4067813a019a1bfc09d00120c2c1bf8066883b137c25b822c88270c74204c30708a50e261c48302880f047c08742fd8a36108417e42f586aa0bc2133c50704cd09f6223827c85c313fc17a4117822e0b82202c0a7090904de2098030823704dc08d44038b7616d21ffc6890c310dde31e837687db18f430443a58c7a17aa1c0c68f0c010dfe34f85ee86fb1acc2f442bd8c8e0af2003c5c9000d0dde2ec80068607172c00341358b8e00f4289412b826a04aa08ec5c302390ade10989d4816f050c05b40b1828602c2057c143015d02d60a180b4826304f409842b58b8e149a07fc14101fd0abe26d8da0851b17142c042858b8a15fa141c5c50af909c62e185ae82cb050c0b2409f807a027a0fbc4b903ed092e0558072845f0eb4199828c83d70c840f2cded075d04061f38423020200146da410187ce108c6c040cf86fa12341bb40c383ca0b0c0f540b386a60402054cb1d07ce2c3a053c4dd014e2c0425882b6814f137401e80a7015214c425640a9814e00f42e2849d091e02a42558d728153029c01e85c5093a123c1fc85670a52085c57540a78b86030c27480a9014e14cc1c040a78152030c05380b3055e2afa054c0c309d2029c054822f0662092c138843b019e2cd2138c0a7016609c455f424b814e02cc125801b04e3030c27480b3007a2ad4256852b0811092e00d8abe845f123c05484a106f6006c0598aa4819f29941ad82848187029c05980a9007a12842478373049608bc061801b05ea09c45978b1f019e2992138c4e703ad030e11780b3014e092c25080a9091e0dcc2e1849d07ee006c17a828509ce09b42cc842104e2030c5968b1d14c6014c1418320850b127424783f70b8e171459d8b2f08e2030c4e382a5138a13440b088c484971284054848f06e600f424e82d5058e2ae455e8aad157e0d4c273823901860fdc0ebc5330959030e06185c50839029e053848f093a0ff405482850166075c250848f06e60ad400d82f504960b54163823b15d60c0c06180cf1639092e4e585b1163a298c029824a866b1374243430387de298a17ac40506a6295a15ac5c5156a2af455685b106a627642b9809515750a160eb80b301522ae45948285055f13a405484a1091e09ec00d837a850b02a458b84a1091e0dcc00d8a5f080a033e14182150666033a141c5c70b8a1974359864b05da132426289d28497113c17884211b6d075e2c180b30152128424e8497091e0fdc117824b09d2075a125cda1045e127424783f70b0602cc05484a1092e075e1b9843d04960ad425080a9091e0dcc227840504260d4c52b8b1d03ae16c4157424b892e123c2c1843d093a0fdc2398aad06a6113a117c0a915dd05ae2e980068167055c059803d1b3605aa07ac26d0b8603d2080c283006e04020b3c4dd095904062e1828481671374059815701521284247810104f6092c1bd4101816608bc57b84a10152123c1b980b3007a12b456f852d02ce040410b8b2c820317142d88aeb15e22b8c2b9810082cf02a42968217165102ce24e848f07ee055c05485c705aa0b1c11c8adf15de02cc0e48387056a101c0b340b382ae02a424e848f07ee2bbc16382d5047202cc109850a81672b7c24e848f07ee2bbc17a82b501650bd60ab82c705aa08e424e848f07ee171c1a68387056a059c036850312c10b6e04e8082856f36945474217895e12c46d28a9c82d700f42e2849d091e0b54163823707f215ba0b4c4af15e102a601e85c709c614540ed84a10a26123c054837482cf0e1c15a8216818300f425640a989c6368203ec6810be900fe1f782f0807b0b6416a80a9007a12fc129403d815205ac03e80c100ee129c250848f05b20b3c163803f03c2059c137803d06f607d415b85c31206247c48e858715ed00fe25382d9088202a201ec0a900fa030425385c5093a123c16c82d5058e12d40c9823902d200fc01e827b070e0ff401c806d05ea06542ad837f1611065642b807b0e1500fe0608077007d00f605482d5058e08e416d849d091e0e1c1fe803d10aa1e8406f895282d312d403e80c100ee128424e848f06060dd2061c5c50186362c03640c38ab615844ab40a9818201dc16c82c70152065425c81e702d2030c2018aea82d3065425c80a901820cd40ca84bf091e1284060807709720dec03e84a704f6030c2028168866b2b440e88b28832b0654575416780fa12a42538166832b065419a84bb15e90cd616c82c70152030403b81e1032a0e940fa807d094e1284247837b06690e9625a8af4866b) (q (ReplayFast.packedGroup 6 0x13dc27a81ad0666066c3158d851b1a10842ca852b15e1025602a8094806300c457b40d7807a171c2d040a984da0cd2021c031055e2c7c26c80d7049d00c616782c70b0602a4021819704de00c2059c4d7095900c62578030812b152418e4031855e065c03681c9007a171c2e184b1012a2c6459b8055006216c459884d70a2608441a68333063a13dc33281ad0a1500c601884c3026902562c182af0942125c247809503ea10f401b81f3029e38941148a9106960c4c1088373151e02cc54c41f38b8a170c0f982df0aad07d62e385c309fa0b7c13c41358b060abc24b848f03ea0a7c21e4037842600da021c0a900da0d4405384dd05ee04d40f64037808600dc235423989ba0e1403642138b8e17142e18213006e16144c7899109a222b2109c5c308ce084c26888d70b0e22aa109c5c50b8627bc2c3898c83eb17144f88037132507be16c82c703ce045600d81e281f301b42e385c309ba03e427b81a1022903e62c182af00da00f42e385c3092e123c26e84ad09ee068407c843d076a0b9208ac0370b8607ba07cc5c312ee26b42c389aa815302a425784b1022a0e8c15c80f9012a2a7405f8ad681f312bc258821303ea01b40e480551b9a03e208ac4af0962084c0fa8583055e125c247843d0472108c08a42398b8e17144d484c3134d04560368a93017e04520fac583055e170c24b848f059e0b1c58c8a91012a02fc21e826f12ee07be4be858512f502a62c182af093a125c24784af0152084c15784af03ea01b40e48055033e18ac6c280f903de0ae42118320842717142e18213098626cc2c389b48427171c2e180310b0e26ba07cc2af00da07242e385c30426130c01880f9135d084e157806d039217142e189b3136a03e62c285b101f102a658c8095087a0fdc22680a915f507d60538583093a125c2478ad7012a10f41fb8405089907be1578b1d007a171c1a685a11b3907b616c82c7003a007c0f440d7807a08b2034c06d0b8e170c212806880db035c26d806d0181059e0e9815a81af01b401e816701ad056626e81bf034d04de6c4862a81af035c2d1801f15de04dc0ac8aeb01ae16c41a882a103d90566036803d095a136457b413780da00f425684d915ee2bd406b806d007a12b426c8497091e0b6416a82cf058e029421e8e0715c601b406b803d0b8a159c1f080a50b462b9c02a842315de02f41d786730cbe0c84109892a80db01b42578aea81fb015418e406d8472090c13f85290a5a14ac07e81f50b8e170c25584f709ea0cf409b838700d904de24b848f087a171c2e1849d0a0609140ac896b12ce16141fd8b3b07d604da0acc5030b8e0b6416a8af70b622af458e81cd02b2108c0f788d5037a0632121c01f01ad08e60fa80fd0956035c5958239003e2aea11cc1cd042f085c56b40fd81ae007c07e41ed8b8a24d401882d905aa07b207ec5c501fa24d401880d705b20b5457581ed89a2133c440856f122103f60f6852f0a6614ac57882d5058e08e424e848f04860fec07e42a584da06aa121c4af165907b616a82c7046e07d42e185c7095613d406b85c5092e123c0f680a50a5215ac5788af7048624bc2c28927067a10f2121caf70b8a170c28082a5126624741798243121d0a9628085c5092e123c2c285391252246c191843c83db171c2e285c3093a123c1c388fd11fe2bd42d880fd07f60ecc04a81ed12b6140c47c40678096019a148c04b06fd091659285b1164d07be56d85b115b107b629d8b3882df0e9432940d7855e12842d1848f06e6029c2e385c50b86035c5898acb162e07bc51a804d02de13dc0d681ed002e2ab40e6819b0c4e35b40ad84cb098e24b20f6cafb1626128424e8a13062e0c240f6416f855e035c2d18b1716261284247837302de16bc0f6416f855e035c0b784ed16260b7c13c824e82df0abc05380d709562b2c0f78a35009a168c58b8b1315f612842478373007a171c2e285c3093a13f40d682e3060e0c5c1228017155a07340b7819b0b66189c6bb8d6d05de057c1f0855f0ace2c72122c5c70b8613f471281f3049d07be2d182af014e035c58b8acb15f62c4c250848f06e612741a582e3062e005452b82e103a207bc0b740d781ae07d62d18aee81af0d3c250849d0b46123c1578373061a07b418b803d048a035c26c84ad0a6614bc1fb82a5080a073400b847281af0914250849d0b46123c1578373061a07b418b80a701ae005c0fa80151495035e25085a3091e0abc1b98245093a0c340f6831703de073415b85c7092e123c00b80d7157e12bc1488abb0a06161404a843d1399091625085a3091e0abc1b985c70b8a246448d84c30b8a12842d1848f055e0dcc48d85c3123a029c01e8244861b0abc25085a3091e0dcc053803d0b8a170c18385b906a616d4186891d123609165688359165e136411682448b6b168c05385b515a2035c0e8801b14b516e658085b58942168c24782af06e616ba2d9c2130b8e17144968501126916be2e385c5098a1324496821313a516a626d82ba83db171c0f682131216140448845a7809a066a2d2c5a5143605ec50445a582f205fc55a45a3807a171c26b85148b43135c289459989b60cb22c5c31105c916062998439077915fe1e282ec8afb0d4c18e4579887214f2232c1ad08c915de51c8a3705b915d626f81dd0a2915ce6e4819a8adf0c4c0c9456184aa) (ReplayFast.packedGroup 6 0x81620b820483ef106c0fb41ab89d206aa2c6c42107c20efa2c3c38f05c516161f782ee88b3116413841fb83f607822bbcc3f18960d4c621438b894e0cdc17181f9871e0cb202bc1f90716015a2b7c5290a91157e6ba80fe8aaf04f409f810c8a9712d40434549896a02ca29dc53107ea0efa265c36d099514e616b82c503c212e40f344758b62158a236c4db06860cba0f2c1e5063d10d61ab81d10129053e23a814e88330cfc15d832f086a063417142eb86a60b941738307066616dc17540ff80a211b2065c25b0196106407f453783a21422290c4e90659081612e854b051902de10280b68a330f541ec8184856f138c0ed81aa833f0d5c0e982b68087010c0cf450b865e0e34198450389b214ac2d5859a84730714235834b09f208e427d450186ae1112273c27b086e12ac1df44d1867e0caa044c1bf02b20d2c0448072835313740d444cb89c20cc2247c0bb08460c9e1d686b50b19069e0fa8479065d029e24c8491034e0e8c053843d064a123c13c80f8864b04fc0a18468864736e417640a7864e069c2108325069a132c1e08323000a0b8c18382ed014e193a265c8a9064913260a1813f00e228c2193cadd064a0c8c193843509420a9a192c325067a0cb2192c143027e13a419284e1022a01c42644115828604f416b82c5022a0262264c4c9145a014450f44c9809a012c52442a7945e012c52641a7854e069c24f849105a604f425182d70282132402584cb003a006c2688193062e14042738437155e285459083f902fa22dc3af80df106d139e21b84e68a0310dc57e44e7942a0c2459044d1834e0a9c264804b002a132e21b8a58854f0a9c0d344c985a60b3416b82c5086e15da252c143027e01ba0d3c1a7094a130e261805500a62922261cac900a22952252c1a70286130c52a804b094a28ca261c1a7009e014c50f8143094b0d2c16744a1828604fc0384497820609d2247c497091d069e09e813f0212069c24e8103161a0154566449d859a0b1413741a7827e04f4084801d0922050c2518ae1009e127404c837309c609e40d3449d828604fc0d0806f145d125e02a804d1465123e516804f15910a9e0a1813f014504ae23a82a7025512160be8a9488fb050c0a08175005a01244fe447380f2287a235c1c502a9116e084845b0231119e37880dd0db1118e1188aaa889b0d541e3412383f20e2c091443f867e0b8a149c1c3038205a208ec293023910d61b3832c81f703ec2ab4429897a387a212c4e106da0cb2202c3e90755100e0578181040a05421f6c39d01690f361c983b388f20dea1d2c343038a01ca1c2c385070f0e1c1ab835b1a490e1e69b83551a550e1661b8c2f06a630c21bfc1bd09f10dc620d841705c90d66173832f05c6105423c8455071e061209cc477027107f62118520835306a40d3815102aa096414381fc86a3138c0d341fd855607f40b4434f88c6046212cc15504b205420c4c18902a50c761cd82b4861b0a4c114428f82a20a3c0a942e188460eba16ec0ef006907ae21181ea851306ac14481a685b3138c25c851a8273103c09c42d586ae0c82152c4e703b20a92167c1bf00e50b1e19d831103090ae623f8130856f0c842f88084855f138c0ec84b9055e0adc156c2ad02610ade27181d903550abe240851a854313a40d4429f87360c5a13fc05106ed09e613c8a4d009606fc5174279800a050c09e813f04f20264122801d069a377456e8a2f009e2b840858421086e093c5724279827a04fc0d08108849f0fa46da4245951612c4574419582861c6409e86f1048603740ca82d3058a08ea121c143027a05043e786d900f61d2211cc29309de04741734229894e13ec27b8217872e0ad2109c3ed0ca5084623e8184840310d419741f784c20a320fac33d0b3107ce29785cc83df0d2c17141ed834e0aac0d440d5879a0354068825b1be500c6018848483bf00c421f4139806204e2089c031022506360188428830b00c4252416980620b720b0c2b5040206dc0d3414f854e100a073c5370c0e039a09ac7f701ba1cca081c439021503e6273826d035103d6176840901f901061f782310081035e419889901be1d6a063c3d105cd030627382a4817f047c03a40a79b4e0eb2052c051010501b608f80d480d310dc19740438a32021201ec307006f0d546e3821480630abc571803100d20d42018c037014a00c42e385c505b20b5405f81f7031a133426484c511b500de01e8043014a0dc452d806915a207dc55a80bf152e014c1a6806d0392084419980370cba35b40ad80190b4901a605284d7007a010c1a6806d0392171c2e1821100d213da052c03d03da01b204fc17b02b5010e03680d703d900f6021803c812f06140a8404380da029c02180d703dd01a60d683330129010e15784a1091e0dcc1ba84d703bd00f6053806d05b20b1c0f181e1012e035a01bc2af063a2c4a018caeb095e010c05284dd055e00c404f8069014e02fc01e82d905aa12b42948b3901f2031c01b40a58472010a04fc0a7014a125c24780f50879010e0188169055e01b401e85c50b860b6416782c70a52027c2b3854f0182135c26c81e302c209bc0218497091e0ec421e40c18a520302021c03715ed00c603685c3008600c426c8135029e14ac081859703422b0a0a7c043006204d426c84af042d04d602a84d900da07242e385c3095e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec3f8820d063e0ccc02f84c8841b10840e3c13d027e042a08ac1ad027a04fc0e3811503c6050409e8117035a0ccc250805f145628c407f81cb0c4e35dc6b6847c83c704f409f881500f21fd20e3c1ad028604f409f81410e061bbc36b86e103962a9c0f183330942071c51541e3827a04fc08ac27704ca0422017c23f0922128c1ba82c503f6130c04a82d3028604f409f82cd05ae05045648e05158a29241aa802f0dde1b5c0f18ac506aa04fc0a186e102821b5c09e86ef145a045410681c780c60b8c183803781b215fa017c1c706aa04f409f8141022e01e43fa802f145a017c08a885e805f0d540a1813f028201c4199803708a60854183802f0cba282c6b6804902ea03840ae41c786aa050c09e813f02821e1442681c703c701c419980df08a5071e0a18703027e2054516805f122604562788262812b08fc0e381ad09220b4c0a1813f059a128c16b82c506e6078c08a81c5012a2b245698e05149228b433b81d3102a1c0c02f8666812b071c0e28491094608fc1b9811509860b5c16281e3035a050c09f84bf012a118c5818ab714ba28f41aa81cb0d01118e04a82d7058a078c0a1813f0cee118c5228a1f039a1a0640a805f0e05118e16b82c503c6050c09f814108c6066c40a87850e06189c02f8d771ada28ac518847d82b611f418382ec897f12442518373027a050457c8aab162a29541ad81d30f0a213406c84be812b025452884351605199e16b82c503c6124425183730cce2b2225fc13d02822be45558a5506b6074c2e68785109a037425f467d84ca093211fc23f15da0b1433e807703f60b3425b868109ae12b4299826f0a2a155c27883b505cd1a0625b86688cff12441668499058a09bc21e8556847f08fc33ec01d149919ee0be8b108cd3124409e813f0932042c21e86691c25125e09e813f059a0b1424b423f84ce08fc13ac4bb0a5e384a11fc4a309fe0b5c15a823e84cf04f409f82cd058a09d211fc2c5092213fc23184a300ee0de416b81e305a604f40a0823f04ce1e1442680dd11ed118e16982cd05ae0b1433d426785a60b1411f8143027a0d5c1338b1b08c6240233dc1d103a6381233bc35306ae294209bc1370335071e33b82d7059a12840e3467785ae0b341a581c68ceb124409e813f0932042c084826d087918de29786368ce705fc0be8a888cdb289c2588a3a834b050c09e81a48cd7072c0ad41b5893a155a0d2c1a5036a1bfc03f86ea836b050c09e81b48cd3124409e813f093210f42c981088ccf199c5818a51086a2b12333c2d3027a0b3416b82c5028202545698e0514920d5c0e984530f0a037c42640958cce297452281cd06a60252333c355086a02540e58ab6897f000425f43db87ae0f6c0c2466384c2196e10181928b730dc40fb85b902a5196624a83168427084c1774657881a117c0c24655894e13d2325c119069e11841734187830e0542323c34505c519160be83090081190e0e6815a8c83082c0a842118b4a0842114c229095918fe29683bc8a2714ac2aa854f08360974142436f896e0dbc28940c581de002c062463d89f213d431dc29708be09c231cc52d079e0eea254c4a9094e0cbc1de83bf08ba084620682108c6f137c2ca433188aa103423b8184827318dc172411382720cec08983308c6f0b9c09c83bc8c6b072c0e98d0285b7379416d463389020dea318c22102a517761b385ce806b002c01a45c180a6177202bc5c100ad067e029819e85bb002c16e45af89c616ba0d3c4db034d18be15981e88c5b047c084462984b60892312c52b09b23862310c5ab0b2918762d58e2c8c3712cc682421b8b5613da0c4c21b031118661d58daf05dd178629585e08bd313942f445cf89ca173a30bc23109a518560278be6849f108c1a9824e8c2713842a546118a52379a307c62302cd18362d584f488eb0fac23a455180a6012c5f84209841202d223ac23108e9105e2a88189082d102e2058d9e8c1735b46cf45e18b56155220bc417050911d621184750bc20eba304c0ef01d5181626e80868c0306f40a845fd809a2eda2fdc04500e517e602a83208a03108c02985008bef137c0eb45cd80a217322ccc4210b31095612a84748be707342eb86230c5617ca2fac1cd0be7066c232815a8be308c40ae45eb82f617aa2ccc3330b3117be14382268bd7102c0b3409f8396027a2f4c43b065d179e0268bf08b9b175c2e64279945e09e425245e586ae05b22f1c1d10ae5178633b86a2806b0c24077817d0069177e0be815a851b0f0c1d6425784ae0a322eec3551b010f161e285bc8bb319942be44058b7a36bc20245d5878610122e9c04b0bad17460e4815a8b9f10ec19845cd8c5603fa2e5c3e70b9103b66ea80ec8b9336cc1d545c787d237ac2de45c5995a05f464445c3839a15ca2dfc3e91b6610122dec3e905dd0bc61f382f08b77122424983f88b73097414645b7817a093a108c3310a1608422dac2b3026116ce0ff80b48b5f07641444405817a10122d2c45508ba0cba209c3f5077504ee029841280af04ec02b444d80a61132021c0510085100e00b8402858f0c3c163435986b20cb2229c05308a5161e1c68586834f0cf40d3424d80aa0932033c00900cd07ce26f81f28b47136c476419187ba0b920c7c19105a2063a0d4c1bd03510806272820085b3076416c4575897215d22ccc4e9065d) (ReplayFast.packedGroup 6 0x50c0a0867f0d16016401285d70c46006c0d280dd02be1a0c54f4049804201640a18141005619fc3458025005201640244061827e19ec0eb806100be204202ec13d027e04242f4849c80b304f409f80a7021500b619e82e6805300a40168adc805700946cb802a805b017400f80e101be00641f082d3028604f416b82c5032608dc3748059005a283202ec01d01d2049c00f802105ae0b140f0814102860064169813f05ae064c037815101ae1c9c36787550eae382402e8472824f099c074c01907c20b4c16b82c5003e08dc0c980590c02035a015c321146500a6014825315ba00ac051c025026a2b92015c01d027e050c05182a6805300a41228adc805300ac014868f14e2130c09f814101a20f041928ae4805300a456e80e91499048e1fa857881d32b0400c84c3004203a413284a5024503a601280b90606180c50680ef01d22b841bb8665064201fc3394123804a130c05c83770cca19e401082d7058a155c21c8115161a048c51b411595c20e9c6c6402980562b74014849714e22b8424b81c7014e039432f8019014e0c841a68a0d014e03bc228801f149a2a8c12183f50229048e0f1801f03c10396012830b00b702e4538402b803a2b72014c49f092203941fc801d0052124424f80e507f2126421e805b005629540f384c3009e09e2015c14302821b6c09e874b0ab212442518129024e01ec03c87d10f160bcc1bc87bd09fe143c3f087e51bc61b1c1238123099e1f8c2b2802a864b009405e81b90751079e0128a59026b02f40ea40298922127c07283f90032126421e8557059a0b14137802914e203bc50640e58922126421e855705a604f416682c502821f6c43280dd12be09bc11b802914e203bc202405b893e1244169813d058a05041fd87db10ca037411d895e80b3016402d40d7890a2864502817b140d016e09e814101ad016602c80e501c2382202cc13d02821d9c06e883c80830cf426d84f4804b0c940124029892e19d2012ca2f001e00a4012805b0d2100a60208a2f00520162020ca2f001e079c0008497026a29ec00c8017095e134c5358a81079e14fc1728333067a0c1c2868a7502ea0a540208353150a15bc53e41e78cda04fc0a0800f0022299c54a84af15360f74068413583ce118a02cc00f0012280c00b801914e6127c24882d3058a29e41fc83e9026a08dc02c4029801200a416982c5046e101600b8a0c8053125c004849f0922283400c83f9026a00a402cc143027e206402c870a826b050c09e813f0282039409a805908cd018e1e08404805712d46f384ad09c207ea012c025145e28343478019093e12441fc868d0053006434b4025827a0504015802500521d0202dc00f0012016c16f80630d1e1a5e56e869587d22b92031c13f028200640688a0280b7050c09e813f00c61b7402d87f280c7050c09e806300b21bb2348c68d001e0bec24f849107f21a3e24b8a708d1b050c09e813f0de201643fb468b8d121a1c02f806580ca1b42343c143027e0504344872900c21b2a33fc6870cfd1a2609f81410e5e050c0a0877500ba1b52343c143027a04fc34387f300ba1bb2343c143027a04fc03280610db91a161f481d48d07050c09e83770ce619940e48321069a0262340c3eb03a919fe0a1813d027e21143f7805f0dc919ee0a1813f0e2623c402e88228cef138419645b7884216da339c5d71af119a626b8de885b70b6c1854667802607522c8c4db09f514e60ec83508a1b0544300802084cf04f409f8267021513b609e813f0211094e21b81c6848b007c122402b828604f40a086eb00561b32122c2450c020b4c16b825284030cf4100423f89761812019c23f006506660cc815c89a728c40078a7289930d341764485890a19cc559448582f2121225fc42103a9128637186fb00ca1c520f1c0a708423634190834d03c50e9e19983a684cf10ec133446388c6280a24bc13f02820f44068447d867a0b8a231c009144109de1a9829483cf002c00789fc83c7050c09e81e303ce09dc03286e500fe1bda13bc143027a04fc36f807f0db9079e09e813f00c201ec02f87ee83c7075c02f81e283af050c09f86f900ca1b82017c5310165008625181d7005e008425e8017093e0c5c13b85310a5e19fa0ebc01f005d0086017801b0041069650880ef14e9065625c80b2804300bc00f82c504ce127c24884a305ae0dd41fe81a503ce14e426f81d715ba130c017801715c228345268af315ca0d541f780bd032a00841e341a5805e005c56e8a4d141a0694574427785c613b425641a5893e124425182e906120dd418b81a484c7002c11fc37d060507ee0f9867f033714c42a4411584622bca04ac09515f219dc581409586aa0d6c58a404981be0f1a017c02f15c2012404a81c7158204f409f810904ca10840d68143049a0674199862b1b0a0c8426b834d0132045427a850d092e19a208ac2cd058a1644137404980aa2b02017c11514aa00bc55581cb098606b40cd811514aa00bc55581cb047e2be416281fb0c4e35dc6b684d302b605d4024867b142101260a1813d0282012418382ef01c2039439c4115847e130c16281fb0922128c1ba802f149a06b40a1813d027e050408a8355154e03fc0e5862b1b0a098c37386df0da609dc6c68421021509de0d68333094228c403180d90b99098e07f862b1b0a072c1aa813d027e)) (q (ReplayFast.packedGroup 6 0x137c1b742af80360aba0d0c1ef06960714124846b034238a408e4045873a0114104411d82a20b9c171811d09fa13ec26b81a086770cec171438d8642035a1c1c5710ad216ec190847f082201aa0ffc30703dd07b61ce80b0829f030c0ff81ed03d104ae095814e85030e7c140413780aa04da0f2c1b103c904e609c8d2e862b0c5467583e919e50c561f583ef19c90a1e18a8646822f10846c140d18bc20344143852b0b56153c12e811685570aac2cb42878b560a1c28982e486ff2ed400d8bda850f14ac2d5854f0af6136427a8349068a04140354223840e0ad208bc4d90b5614ac10380790b2d01fe08b86d70d9a01fc36940d189b216ac29585970a5616ac2a784d909ee18741cb80d1083e0dfc16b40d18446034416b42238c3a178429585ab0a9e136427b828704ba088c1c1852500f10e0e1cb864105690dfe22b8379886601aa082c43305ad034608280d0860b12ec1fa8304846b10b40354233846a08cc0324363867a1df423e434f867a07d40d3834e86bb02f434043598a620efa1a7c2e705c60e3c0724039849200e41d2433b89ba18040d0837e8663072c6ec80fe864b10c426841f7886e01a419584ab06c60d741de83bf03c61034230806a83cb190c6b781f6810b0d8c1ae80e503ca0214173405b8b560b8c30e805b09e90c8e1f38db4857300342eb409384da0304088809305670acc15c4321891a126c1fc430d86660c8a17dc00f16890bce19b806a846f139415d843f1b560e3c11b42d78a561364310424f817a093a16ac3cf0c7d0b4e0d380a706c207d2166c2211bae18c43318552858f0efc1de83f1079601aa162c4370b450af62168184855b0c1c21f409187260242153c3e707550a4e21085c0850b12f40c1823302e50a061cc84f882cb135c2d48343038a0e941b6816509f108ee11d82bf044d09f624d8e5484f319446c2813a84cf02e41f1425380a60b52123c06501420c340aa4245817a0c0a121c30905b908de27280a705be10bc197420f817205540a8820f02ea031423882dc816f0f446ef84ab065e02dc172422588fe120427342118222042c145834e816f0b7c1de83b9095602da06cc43701b2084416f82fb0771084619b833b05ca0f2403583f106c60c12106c50706b614141764091812216ca0fdc46d0b5211e41a1847d0b0e0b9c20a848300d507de0e685a683e3097c0c941e7867a10920f2c2e305ca0e3407241e382160ab408741e185960b4411241df84da0ada056c0ad00e1075e1e88412839f0f442c041c787a61602033c5ed00cd06d60ff83ec816b0e7401d80b4835311e41bc41a587960b9a0d1c0fd00aa365a0d0c20b063900de1cc8036831b07dc14285290aa9061629883f3077d05a60fa85a300de11f20a1c43b04da0232075c23107de03aa095c6c907fe04aa0a0c5c502f205fc66d413f89622e5a09ec4330b3504e61f48d44826b0d2c173413387e201aa094c1b1002237242d3412785960b44113411b84b6385208ac3d10041044e02a804d17b9040e29784df0b3903ce29683cf004103c620683f6804300841dd403d85ce0b94199803c81d3370c0ad4021804204e2072c02107b50386010865681bb008410840d9804212a206bc021066102de0108112814f008428c40a380421062050c0210525025601081a8810b0084163407b80420d62018c021006101e601081de80df00840c6406b80420612032c02102d10186187833705c5017e19e81f505ee0b8a02ec4fb00b7081c18e405986ce07d2024c42303c900de03580b680530704320402580a60d542bf4021827e050c234802100b6125c037402180420ccc014802500b20ddc3328ae1038e108402c831e805713642144029867a008601080a70052071c210805915ca0fa4051402980b200941298497038e108402d837700561994526802900b22b841aa83208057094c5708059038e108424b80e50cbe04f409f810309320b3429f8271064204f409f810902860d3404c81a3034213ea010c049149a035c024802500be28c4010802b146e02f41f4805d089a28ca015ca31145a27e402c80250922050c09e813f09460504129849706ea28cc5108355017200ac2eb8377084218ac332810d01fa0994339819d00f21b5c370803701e60a041c1827c8043035c02f8a31145a27e40248059004a12440a1813d026604fc251814100c2094c24b802106ea28cc51083550172217c423802b0dde1fd418581f10502110c6f2811b010a1d1405081cf01e20af2030c0d700be28c4024849f092204f42518a3707f20fa402e837514660d54431405d81ae28c41f480bd00b2009425f805c80bf035c024849f0922050c09e813f00c2094c02e83f9084200a40fa834d00ca1a5443087f700be1bc2032c2e3060e050c0a080370d2a1b6409f81410e66017c3e4403780b2009401b4061893e1244251802106ea19fc030809500f601940fd83fc80cb19fc03280df028604fc25040d785d2029e106802880cb050c0a0868900ca1a1a02ec5e90369012609e813f0216017402c8025084200a42768265009201bc1bb86790cca029c1f481151581029e02c8025161a1a0c566406f817a2b92024c05d0042050c0a08497009202e4510867f01b21a2a024c05d084213b424b801504ca01640128143027a01241a68099039201bc5198683145901be27682650042) (q (ReplayFast.packedGroup 6 0xec28740ed87d6104409580ec820706fc125405780aa013c5f5403b80760044094403b8076040c00a80bd00ae04a625885550076040c151812917ea05e400e8d2907d205b4311815b039205620b6c6511ad6077c6a3405785ea013c2eb84b10c46015c5cb41038076040c00684b1025300545cb410388d612c405e855500760a8c02a830b0cbe09146bb85d70c56188c00e8d2907d20e9c6b583071a8e040c0f78bf48207015405e803b036204a40ce81c904ca040c00a816d0b0d05be2548302829306b41328148827f0d4c186857c826f02f41f4849c81d310cc096810a817f02ec63540a982de16f204fc01100262f02049c0930af1015e0bc85d10181010e22d8110807715842aa8057001a004c00880a9013e00ec0748043017e006409f4043823e072c1aa81370842010c20340bf9a5205ec19881ad069602fa074c0110a2d00ee5f88b93023e07bc1a5803b00e1027e0cb8c6b16ca00646348279013d02a60068013002202a417e85030a8e05ec155811f1712006467d8355039e146467f8d0707d2106429780e908e6108431a822b021612d41c1454785563402281c011078a2f94060801903922fbc1aa8bf502f603a41f083e90af22fca17eccfd17e20aae13680c1080e0aac31640a998c602a45e040438216099402142ab886616d2081c4df096a0bf4081421b817631ba0b6c179172d015e02b856081f3136430e821b066614740b6405780ae12c407c41498a06151c30e40f99a7e10e416b83f880af12c40a4852f05ea055c02b8d010a9203e40db80c103d20aac1fc40578a5e15246a3835700ae02ec63782d507f1052617a84b1029112ae2578d04829312ac6a581490abd086610c851082930524694841d07f112ae2588d470956157e680808f07f112ae02984aa85eb1554151414983960d5417a83e70c9a03a40a4855e8b4f02ec222408f8b5614ac26c808e88df147429b42ab89b214ac2d582aa84830ccc237824081db03b42f8421586ae08522d2cc350b3712bc61c45878be2352a2bdc4b70bed15de2598d628acf340430b8d4a813f318c04f8c6e8acb06fc1a581ef007601ca2b1cdad0be109e613c8622826f0d540e58136829b05340a5833087ef0fdc69c440b896231f20a3c64d1aea0e4a09bc1370bf2051c32e8d6d0cd50fe62598d4886270c4c0f742a3896234d20d9c4af17e906be25983f882ef0f9c30c4057839a01442e681b304fe0fb418185eb081606bc151869302ee36fc29b8057014915862588c34828717a407c84f30285155e2588d0e8aab0cf42f441b380a2072c0d945538a3e32e22a7c3bb1682002c5dd452580122f5228fc4af1979146611883ef08e50c8e1a684210645145e2588bf488e312cc68f42a788e20a9a22bc17908ad144e0d88da287f312c4626438b869e0fe21b5c5cd02920fb219fc36b00dd0aee2588d2880df10fc19f82bb00de0cba1b5c43f1b560aec1c5836a8a1f12c469f450d8966350a15cc1790572183a283c3cb06bd0b561ee80d0822f18e408b82d48a0b35b432144fd8176199a125c34b049513b61ee819105ce0c1c1998294822f0f8408b44e786a617241e082ea89c30124204839e89a70fac17044d186a6099a267c4230889130e05e8500897f0f841acc42106b105be0b782dc895702f412284a98b8635b40a48642837301540dc80f6894b0ddc2ec44a386a60402250c27f0ca508e60d084d7047103ee1108dd707ba03ea062c66f0bfe031212ac2550c9d011e1108191008e034a238c4710ab9127e05d83eb046218246ea85f0893b145c2388388893303bc075449781721822248c0bb0a3d0a3605d828c89130d342db427785ca0ccc1838276884f109c5ef44858aee12146b083551ab912161ad83571ab5120660183ef182111ce6e1815c88d712c468044698962353206ec531077a03741ac4467861236ec2ef4429897210a222bc1b10661095e2b382570ae10da625d85310acd017602e865486bf1384194835f06d10ee61cd847c852f136c02085a3052e13e2195c4db0c790a5e14b845883ef10dc0fb832a85bf122424583de846b0b9422b839505be0c4411a83b888bb2e8c0778c7c88af115c22e83b888c70f441dc445182aa09642f74043824a010a1b3c33f016e08420fbc36703ed110e5d280ef18fd10be24a849b07be10ae18782e4885314b40594427895e2f8a212c3cf01a106961a481a4883f14c408a441987d21702209c31303210eee007801100122d7a1b2c42b07750d0619e836485e70d04179436586ca19da208c2310be215842b1440d97122d5c0e58b80880b34045c485df199d0ffe0e585de87f706040c1806487f30cf41b185a305ce120c16983de87ef12bc69a42f587ce0bd21f9c0510bad0e6602985d686db02f40f5435186aa0402149c3d1007902c631c82d507c20a4a04cc399016100de265842506da0adc0ed810706a200dc04c43ed80a2072c6c8830286d7169420a836b00d50f8e0058b7887b70cfc212436986d201aa1e9c05500a230c21e2c00d00222d1a10ccd6d0489046e065811b043237d417243bf82fa059a1ddc42700d50eae02981d30bc90ea626b806b068a148c27a4129809a04a2128c0510bc5024e21c80928477094411d43a7817a0f121cfc0bd0b8d047608e8154841b014410640c58172031205bc437016d0e4e028850686df) (ReplayFast.packedGroup 6 0x50c2688225022e040c298800104ee0734143802107960f2415e806a8207000413b800d18aa003c0818bce822f000413b8117196a32cc006801707de10020e6c1b50399045e0008277002a02240e6403f89a2050c0498225007e050c268827b04aa001408b42558a6209542b281b484f7050c20f849309a2050c044835304f60d9e0278bce84f70f1c25f8444807f08940a1803f04f6001413b849284f709ec09f4117822e067a13dc0531835095612a8353063210c42c6844484ab014c1b4403f86a6006c6448cb5007e32ca06ec43701b9089665484d102861374238406989d210dc13d80690a160dec1128366829f13a40df834302b2053c1674143995e32ac2688255028632a42338c1b0acf014c122446789a209540a18ca906a600545b980c1003607246448467195909562b38caa807f0fbc1188255007d159e2448cb5049e32a2200cc890802306a144c00917a106d61a581ef037e05640da807283d313a415f82cb03d20a2216dc04b05b510c62b3843106d230722b3c35b078e0d4c60e41fd83fa157e1e0803c886311340258bd087cb0d4c26742f38a420f9421882f286b70d6c1e3408789b6021a2adc5e9087608422a7c0bd1955146665580bb18a913861f480bd08461382268ccaf1932140c654851909a2005460d85478162067a0fbc1f707fa11fc08544d1858a146402a8277001a31541a984d1196614c405c84450b1a0f1a268c05504ee134462a4519858a1464655453d8ca6199409d453b999212bc66345258a4a2dea273c3e709cd04fe1bb86530cca04fa13bc3d104ee0b9a16dc00905b514de1f484e68a5f074404e8083081337946df864d0cba04ea0d1c055034610242bf451d809a2f4228cc055048b0d4c1f482448a2f002c62d451180120fc2284c3e70939140e18c82c489ef14b408a448983ea12242d1440186b6074c20042f186b60bc2255c35b0a6d11ce21f8dab08b30c1c03142078b460a5c18e8207059611641c64471867a14fc14b83b902c10c8e05d85a3064607d2224c00f0ba50b1665482c502d20e8c1c542c599520b146554411867a14fa1fcc1f506c6396423e43f5871605a21f8c3090711026e04d8072877b03dc21183c11bf60b9a1ddc3dd02690e86027805516890e0e029804f17690d6669f84b119550cee67684b119190c3e02a804f17b1044e0898cd2860b1064644412188220482017c01d005d0bfe2558d0081b30d641c1402f81b203cc01783f685f312c42bb42c7817231aa105c20b0016003c5a7427984f2002c0078b4684f322345b2400d84f22d940068c5484f3004c13c402f805e14cc2c0843907920b1c11ec30f0c8d082e5e4800916d9075e5de800916c107362a783bb001a004c59f41c799be12bc66d41bb83762d540098b52837700340058c12805f0064017413387ea3532017c3f9047200bc0cc8133168e003c5b281150a5a11ca099c009001604cc5e04199972e00245fa415f970200245ed415d82ba2d440078b6e82bb00240058bca81c7109c0048b87095e2e0a059cbd700122df2017c0b3005e0fe4238815701c6013c02a8bb5184a06ec00c841f01e605440aa81270ab5048e311862b0be9038e1fc802f0166038c05c81d71829038e0798304816711c401783f9016614cc3348c3b186e048c61a823101c6188c2eb80b9182a071c2cd40e382ba057c0ba81cd01c5048e02a8093184902ce2388157047a00bc1fc80b3187a30ec61b85b1046202540618c25039a2402071c601184902ce25b802f016614b42d2407d895e30d2017c02f024600bc1fc820b00a611c403e81cf1aa20cc41cc86230c5617d40498d0680fb11c4105802f07f2073c26c85331c2608c40cc80b918e214cc029835703a6038c6cf84210c46187c29e83bd0b2a01f46c2844907e20bfc17c80e101060854284809b066614741d041998732188c0cc421782a6196c0aa420b8af600ba064c4dd037a0cec30084f70416085a017c02f08e203241fc80f30a0602e429d842101c6075c638450380a60c12206cd4f095e351a0ccc15d02be05d4300863482fb173423283ec805f12dc01780c981e6032406acd55095e352a064c3f901e611c42548231047200640648623073202e406a84af18e62fe45cd83d1013a05f417283070331035606a8c6e819308c40ab85110ace032420644a9812a0fe2249c0b918a910ae2b08c1a87f303cc0cf4369809e2ec20cfc42b06d20fe2071c253033e1974071860a88eb32cc2588d4a88570da46564235809e014c02a8bb28267006406ac3d1018e03542c5842b026608d2239c4af173511c600f845a87eb12bc6ab4369895e12c46584359895e12c4651430587ea0d641fa8445069a0c142dc836888b7336c25780f319bd10662588cda882312bc2588c9481ab124c06a4407817a11d2195c33d06550a5e19e8296876302f43424337866e0b9a18ec31d08f9075e29881d686cf10dc1b34047808e18c21c6c33d0b2107de1d8838c81b303640fb416580720592130cd390a5234ea0c6c2610319016e26c805a8243048464843a78172318a1c1c471194104862598cf481ab048406a4331817231d2186c0b918ed0bf605c8bc085eb02e462f42ab83e632ca0bbc34b03de0b9c18383c102ed09e60058b72848b0bac0b6c3c10b7d04ae2aa8ca8807712c401d80f307f104a6199867c8077)))) (q (q (ReplayFast.packedGroup 6 0x17343328148800701c4653800308920e340018449004e067c00180b30322104c05e83110186020c66140c3810a0bca041cb7519820efc31183bb03f9009e0cf80030032014c1398333018605040e98357042a0eac32e8dbf1ada020c0b384c7004e2dda0a0cb7900120eec5e940c3846e067a059c003033e0004059844904e6104c05e814101860cf41dd828882830cf464e40c3840e0fb2059c003033e006405980c303c20f8a061c319044502ce18c819f0006006400080c303d6146465a8b730c6a32bc1398191084605041ab8395031e21ec0d488768007067c20e8241045e067c0f5829700320734271854b052e000c00c805304e60ccc1dd80b30a4a0fac024429780a608dc28c8cb505170ddc138c6650cf20ef211bc2730666014c11b422f896e067c223822f04830d04654422f848207ac28c8019001a0d04111c01904460e641bb86230cf219941178423194a2df41ff8ccc845f08bc18f4241833e09040f0c01907760782120c341033e088c1398333046f02f41bb8665063e108c65a41e183c22dca103c14116e501d626e807483db0d04103416182c20a5a038c1eb1956067c0f582c503da01c4029835509da1462038c07119650896007817e83db067c16281ed007e137c2a5819e83db08940f641d980a60762112c56f007d088e0288053193907f65e882890ba501d61a58335037e0b9c03a84fb08c20a2c13841ed996a0d4465941eb844a151c162413188460e7a05ac051026d01be19e82e705c60d8c14f832a808302f4269403388f604c2012c0410772088a000c001004a306c21a80330a8e32a2019c0b50003009460d800119320144655843502d232a41aa8033000601bc0fe8cb480df10d40128c1b02d232a40198003195600fc03882aa806732ac0378cb50a9e00ca0f0c009179d01be01f844b033d00060128cab002e2dcc60d8435007e07840048bcf00de32a4152800080df009400b8b7303c200240378bce83c310d40128cab07d2153c60d81e1089a32a20f0c435004a0fa401f8539035a005c5b98c1b00de2f3c02582910b3207520ecc35503b1045e2918316816b10d4012803f067a06541b182e707960ed41af407186aa02d2000c355007e00041f4836d00e2045a0ecc3e903d502d61f3855f0b9102c614380b5016106c62438bf2821702f41204025802e009205ac363067a0b9c1b2850681630804208833d04460b9c22f827106560b2c18e408f837e13740b084f880cf0ddc33c865308fa136c19e830705ce0f041d6842109920ca2012c025001a019c1e24071823e0abc2d783bb0216119c22a843d08f20b62033c34b03de0eec08f81e1016a01c2012c561086a067c01280b100ce143c2b7844b06aa014c276835500a6023c1aa805306a2108c2d38c74811f356463b83e701760f1a033c0670a1e0d5402984b109da3534211821b0889019e04784b11a8e03e46804025833e009420882a2804b067c01284bd010e0a8a012c435033e07b425c84d7046e05a46998d3b004a02fc0c8827307760c1c19981d917e2157467e81b100ce1922012cd3b07ce009467e805107e234d2012c1b5004a34d211bcb93069e10ea0f6c23705d20d6c0c88273077607b419e8bf117260e1c69b80cf1a7634f404e85b10e390d6e1ad849b1a6634dc69d80bf19fa1284178449b8962126a1adc1b50962126c6998d371a7602fc2a8835a893734fc6a58493864631ba21dcb9517262d941918b9c846f0ba4225849301a20b54015843b1a6634ec1e082370b9511663298679054d0d6e1f3835a88770d342e78386846f02fc11b843b0b9e139422c40bf817e34ca0ecc53903b213c428a449388760b5a238c04b17d105fe181830b1aee197c09d403380a60d542674025861200cc0128bf080670c240bf803288df0fa41f8433f894e0cfa21ac435003e329a233c29b0c5201b221ac01f05750116022807283c30b440f08dfe80df13a403741d180aa17f2019c04b006503e626c835703a2014407c81ad072610d43138333060211bc3064033813a00ca22cc55b0a1618ca224c0c1195d0f8e06083e3086d0a261448b74886f030462b4431896612c46b34401897217da1c6c2d5033d04f626c852b01a216ac09e80a684470e341118040879f0d2c0f7845905cd0ec6026813686f7015427043699a2612bc68740e7817203bc07342db8962321215ec4b118dd09ee2ab8c9a84ef15bc6a14241817231b204dc09b1975084e10984968287125424d83de825701341d840c189fe026a051c0550a39026e01f809b005e028c65c802f084a147a04dc1430135029619e805a8137090460d8b73001a1464051809b0aaa32a41ab80c103920b6c0da8bce8137306c5b98c9903a2014413f8303061619946df8d75072606b40958357042a0b6c052833301362f3a12ac7bf05cd090600e8240814700fc0518225805e329a034c02f00d1028e051814380320902051c00d0482028c28c801d04a9028e12082250a32050c62a8ca916e6306c00f8c8901462f3c22486230282059a051c4e90145089601f8277001a089213bc019194d09566558cb50a02306a112c255044a146464c8b731912015418181410a09095600f8241807e329a112cca9007e329c03081a7005a029c1034143995200fc02c8ca6822f145c5be4103879e090429f403f995e050c2688093007e) (q (ReplayFast.packedGroup 6 0x34d425783770cf203642068d3f0336010c09280e70462352a056c035002209e42eb81230606180c6a78d2d18e602b40778d4301d6066c6aa40d988460a3201ac011006a00bc085803501b206645f281b3009e012c67e85dd184906ce01a80d9033200bc67f801118c6153413a8d068333036401a819900a201540268bb50bba2fc20ccc03501b2107400882790bae048c0cc82751aa1036601a802f0022042c06c4191805e042a06cc03503222f9406c804f009633f402c8c2481b300bc67f801104f20ddc2eb86790cca188c0d9834100b203620d9cd09077a33f20c8c03503220144026801d1769064601a801104f2175c0918191068205f402c8c36832300d4008827902fa06420ccc02f18e215346a04191805e007461e8c33051630c20b3c011021505966178c330a1230ea0adc0550bcd047e5fe8bef17e60dec5f840dd801600245df4035802209e409a80dd0b56109401a8be519f633fc09885091a0e07cc02d80251a060ccc2528cfc806b10940b2803517e6047c5da8051004e019c5f8403581a20f042128011009a0ddc33c815b000e062c01a416581a20f040088bef1a4e31a4026844f0cf2056e1d6842105ad04d600880f302150376008827901ba2f945f7817d176a03cc08fcbf307162fc402a80f50a122fdc2b78bfa81bb03cc0088279023e342467d8cff02621424683856f1a060f9467e84db01b904c6027807b19f9047e0088279009a175c091811f1a8204dc695411f802209e4026800703160ddc33c865309ae152c08f8131054e00d663680351a7d04c60e68d44823f00446938c690a9a34ba03dc4db067a01ea06ec33d08fa0d8c0fc831681a702ec5b240b798c602ec67f408b89b60372042c48b08ee095a020c563008101b603685a901160e92036c1650b520e941e6846c808f034c0f040118022073c008803b008e000c00e804700da004401d82d50aa5011e0238011010a02da023c095023e055c008804700da007407d411f82ae004402380b7003209d4014801907ee0e0c17f80d501d2046c2d28009039608640e8411b973612bc5cb40e983662fe206cc15b184902de0ab8011008e01b407d4085810a173a014c34b038a092412c8e290052064a036c06d071a0042036c0b7002201b404a81570022011c0e880b70716055c008804707ee0bfc05e83e900aa127400a8199095e02b65fc81cd173501b608f80e9015a0054072806c815b0d1c05640c7975612bc5d340c380aa013460340b7802200ec0018095016e004401d800302ae011c2d240b7869e055c008803b0006011c05b8157002200ec001804707ed02de07f82fe808f14ac1ee8047059901b614d811b00d9004600880c307a20b9418380c7072a0ccc20f84f7005e025406c80b7062e103c231842101f604c409a8d8d0cba35dc2c280d4826b2e2468386451a0104c65c98d3b0c8a34d206cc01500220f4427b802f01b203ec1fb803d0b49036605b80108187004427b819e8147013c27040118022025405140758a2a146c1cb837480230d3c00882a301b1004603a80d90186143c139833303220c1c1ee8131082607f4234842302ce02f42588135180200440278d9883fb354c21181fc82970fa4695413184e60ccc0c88307026211a4211814b0962059c694414b817a00742588b97029630d20fec4b1073e35720b3c35305da35f418d41318962351a061c1310185052e02982b8826304c403a80d9096610c40a58167035e00741278d2c82cf12cc2588d648297108c25984b11aca094c3328dc502ce052c26141318a1a036203ac0d900ea0a8a061c2f901b101d606c80c300ea143c0c88307026211a203ac0d90a1a030c05180d9096212cc03a8c0f0022013c09b40c381b20aec0cf80a301b2143c308801d04e60ccc234842307760e0c103831e81470fd406180a3026701c417f40c38186028c03881d08187028c06181fd00e204cc1bd83f68147085423580a2842b0fd4051850f0146085411082a300aa067c139833308d2074c25886650bb6351c2898bf484430eec0cf42158146135c0cf82730a960ccc151846903a6081e3308da7096201046a54203803a0a720fec07101f503d609183530ca2361407a41f18a6e314a0f5cc49095e311a07dcd29095e34b2038c3dd1bae06443188273044203ec27980708187030c19e827303d9030e11c81eb02ae0064061801d05fe074406981fd017a12bc00c8d39173607c45fc41fd81a6006405e8d3503320a2a0f8c009051507ae0ab8019018604ca0f0c23508e230a20e9c4231b1907466a184af1a7d0366001838b1956028c06c818f058a07440c883070262329a0e8c2c500ea154c1b384e081b3000c0518ccb198a02f40c78cbf007e0fa40ed815917ae013c6668511002a2df2051c003071632d406c8191060e063c0518c9b03a2327a051ccab0776028c0c8830703a6108c16241d383a60e7c65b41d389c2329a06cccb5031e14ec06c82c500aa13842a941d1826232720e6c009076106a602380c2806f005401b418f803a000a061cdd70c62030c10181f082b7055c31a840481ff072c29e8dc50bb6056c23280fe831b06541144149805e10ba089c30f02250506201800081a701440e8409b807e026a061c22101a502ce647808380360002038c41b0319000e60d81eb1956000c0008c88804f072c029827f0ce6) (ReplayFast.packedGroup 6 0x440028c55002204c409a840b07ce0044170804f0ce235dc258855d03fe2f1a09ac03b05b504c601d801118ee0044098842318d504c61f38011075e19c46bb8d6d0aba0c1c1718333009231f40bd85f0825712d40518011000a320c2588c5881ab035425b82ba81ab028c00284b7194d019e16a81208097012c03340a38972035409080a301a20f642d583d5020a0ea2051c0d5096e12e4051810399ce12c464540a381a612240698103097204c467c84230256028c5ef413181a6040c06a84b90962325c21180a3179a04ae0f78307073d040e06a84b90675035625c80d500f6335a07fc4af18c103d667384af19d1035625b84b919aa12e407a81cb01a903d60d481c681ab034c25c8c5f02ca2f6a069c4b919b202b600283588157001464d803b1a2d0296028805319a5024619783b30659023e0a2808280e706fc1a581ef011e0e7403940618962339a02cc159068616a4167814f01560242016c06103da069c053802c800f009c02c831301a6009c0088059032202b400380a481a700740134059804e006402c80ad00220294013802f01aa02ec0d880d308ae305206ac059014a004404f836b0ac101660088027005e042c0138059014a004404f815b015a029401d84b11a6a0a2c6a640ad814a009c017850e800f0044056836b0962004401d81af16b6314460b800702ce310a056c005029a06ea052c005031e009a032c0b916c9009e0028065000602b405284b10022009c07980ee815b0194002842a814b05341b5406580ca029415d80ad002a079c2448d41172a05e40f281fb17e502b60028011015a035407a8011021603fc1e7815a81ff00ec1bb816f0cf2354c69b814b05c103d60028011015a34cc6a08055021605ba06ac50f000a004405684b3096213fc008810b01aa01540ad817702690356008810b0076035469a837b0a12356206ac4ff0ab215bc09a84e11aad02b600a800c814b01940cb80051956329c00884d1014a00541ed84cb001a2f3c210812a814b00140328197194e13440088519195632a402a80a503e632cc1f38015001a2dcc1f88cac814b00146548055194e138465a408b867a0b4c173406d80aa04fa032c0f3004d00e60028502805300ec002801103e6026a013c005033d001e6d5843f00c20bdc19280a6800b009c04a80ff00220014631806d01a9001603680d5002201b4085800519f62f946838cff001e04c42844005800a00a430980a5000a0044003810b015a33ec5f28cff001e00e2003c08b000b001c002801118d5001601380050032040a002c095005200440038c69000a06246318bc1009e03d41438c710ade01b4056852b0b56034409e8417043e09ac0324007812a055c0e58006826b34ec13085491a6d001e07f800682070254002402782ae072a003c157039602540038d25005233f45f8815b001e009c05d85090be634ec2b78d36804f03cc6994007812a009c0038cfb074603560148005015a062414380d4800f009c05d80050206003c027800706ee14243298665026a04ec00a8c36826b003c00280290ade341c0be80151875040e0028287005206241d18be5015a035609e80d5030e01e2013c0950052009c0798d26804f0714007802903a604d40278377020600a42128cff004e30ca0e9c0150009040e08180ad19fd040e3328653005214b408141c5805203cc5f9406d81e600a604a8028807304c4033402980520fd4014803901620012014c02900da011612481c5069601140f7402982ae01b40e2824b0051072e12481c500520d2c2fd81ee830b0b44093821680db0bfc1fb806d01ff0064002406d800a03ec07f80150b4900e601c806c81bb03745b1800b05f500d601a818516d101b603683a50492071426d801d039501be1a0806e83970a0410441b9867a0094173863b023906ce2578c4e8333136c256418b84aa0b8a0c2c035001e2d2a0b3c0bb00aa002c227816682cb013c0b240c5878603142ea411f801e047a0b2c00f026d04fe0268bfe810b02140c2412380162d3208fc00b1691019603280a1030d00a60148238815b01ec056811f0022003c6348c7718d60dec63640ad802204fc08580ad02fa0e2c5da40ad802204fc085804d0bae048c0be80ad07160592056c38b09b602b42a585a482cf06e433283c1076e074a09fc15b000a059c0be813f002a059209fc13f02b6059c2eb8123026e350469f84af04ed04fe0b3815b1a62349c692842301f617cc695856f06ba34ba077c21b1a7d03ae632800f17cd035614381c100f204f2002c005002209e406a8011005e2e540698b8902fa00745ab40d5800a2e240088279168e2e441d88b9501e6046a01ac00b00122f12003c04f027d0016002802f0022042c01a82ff002209e40028035003a05f42d24005806a0044002800701aa00d400880b901cf062c63940d5806a0bfc0088279000a00d40ad85d70246039c07d815b01aa004407580ef031712bc63740ef8606180c24c40eb8c8a3522073c1f30819036669285091a75001e100833d06c611f4173865907bd001601a806f006a0bfc0038011058e0044085800501b203d405c8c7103360cc43228c6e81b302e46344007806a0bfc003803500dd02b60be8c36800f056c00880ad095e31bc05684af1a9a004401a82790bae048c003818b0bfe083c0d6862b033a099405684af0386))) (q (ReplayFast.packedGroup 6 0x14cc079802f09b2100400d81a10b2a0a642ce845109e60b8c00b8317091a078a018c0010af20f8421c81cf012a00142aa81cb00a6044c00a82f500660e2418382e3068a084423f8030804b07345f04001800a000401282d5038d009626c802b004a14ac06885ab014e10cc2ca403383ae035408a4025800200940198005012a15540e58113000a337c66b805b02160014043853719b9016e085800519be07cc213831501fe003c1bb867909223362019c00501e900ae24a83450316053402d4025847a0094000800500660174015810880bb136402d82e302520172015c3330056034408280a68057006400081cb000a04d42138259035a00aa019c025003200040e5800509b208b409a8185084e096415a81ad015e13d4199801d183e00ae17a82911701009600c8001083a052409a8259004a0b9c2c5834909e20dbc0354025803200040e5841d003a04d4164864b058219a416f80328003007c0128001002e00ac04483d700fe15d408b82e28057000422580fb0002009400d8555005500ce0f18593006500ae22582df0286035c00b802b09b2018c050804502820dd470680e1019601d41aa811b081203a404e87190dae037c04040759a6602fc13c80d8804b0b9c1a4834505ca000400b80250306060403c8075062e04bc035836f09de023203ac001004a0b9c2aa84d90916162c25c801b02c601d2012c2e7068a0b9425c80170aaa006c00f815109e20c5c13e85a080031554012852b00020fda03fc08904d602a2000c07f00560ba42aa801b019e02540d08047000200942958017023600f429e80c7013204ac53740c780fe006c000802506aa102401e809503421554023852b002e046c066812501020274074409986aa0ccc04c8453018e002404e837701b61b5a066c07f05d2009400b852b09b20b8c20a831702860e6c04484f504d6163c08840c786aa0ba414a845306120fa40a9848081530d1407284330152033404684f302a901fe00f80250a5603ea02bc0550c29009602b826b0262103402b826b0036005c03f80950342136470c80250262049c25780fb007a056408380c682b300f408381539a36054c604412780ae09ac00d801700fe136470c80250262068404a80fb024e302c06381531a39049e26c8e19003600942b3807e820f0d5c0b6407f8aaa015c135813107ed015e709805701120384093824704b201fc057c5ad09e6062a03fc4d91c2601fc02e82e280ff13642ca83450666015c0448e1309b20384093824704b206840ac8265035a096c70c80950aaa10842198107002e0dcc00d8171015e009403f815b088612bc22e415b849a0bfa0acc4d902b213cc2cb415983160b9c22a8542827f12bc6734115801e2d0a029c53301e6337c08a80ff02420114029820119ad014e079813f00a602e41128426825b00bc2c08579025a0f241fe415380aa0d4c297414f81e600bc07d414b895e337a0a2c00719a904f60038c98825f120c1bc412d885a04b408841298b5a062a087c145024104360288109803a307a019c10f00660422069c03f191503266788087895e33ba03ec01f00fa0004617407d80fa052a000c2e900c60094619801700fa30e4000807101a6018c25e808701420114302810b019213840f840d385d2018c0128c3d186e30cc61d84a302d230c2064cbb716b231040e68c288143011405040a9825e0432050c095008d018e2d2806302ea032400f8017085230bc61a8c3316ae02a460a4063827a00040698129049203240318151037a07040508233050a09bc0a9825d00860acc2b5413d851e0002069c129000209240648063097206540a880570c020a3c050864b01a609bc29a8043021e10b42da41298002092406484b9057e07740b982b10552010a044ce03014202240a840c9800201c42d2406380c618942d24063827a009422585a4804b30bc015806303d6000426c80570a5616ac16182d7004a03240c6842100b604c462081291855018e26c800100c606cc61c80570a5616ac16182d7004a03240c6842100b604c46228c2d025306b4094406382b20004031814f1871018e257800107ce01145dc8063060e11f41718c430666013c293406380020f9c031804505ce0cf42578bb91886013c17541599896166c000814f80ae09ac098414d8072111a0a5c0f3187102a618480a8827f308c2578c20827b10942d240f1800a00ec00140e182a605540e183fa815702ac66840d781ae03c40708636826b085c0c2822703260a3a098c05b068a04f2095c25b04be054a06ac0230016075a069c18308820a1470181730476054a058c0c11925028e058838a81130fec050821c80af1104050815102aa087c1fd404b8106321a01cc0a3096e012c01c8041800a009e0138c988073015c051800500960b14001803901aa034c25a82b7196601041368cb480830f9c05d82e10ce235dc2ae84cd0081015e0518005195a012e06980390176028c06a84b7096a00ec02584b10112009c68c8d211a460f9c21184fd02ee015a044c4b10096028c01d80d30072035425a8d351a9a352c211835107ce30d427e804f01122fd2025c4b1067e2fd406984b50146035401c80bb0026001c0958d21006e012c627412b81a603541918039814604ac01c8011057904ae0518011025604c4077c4b101dd04c60028c548257034c06a812b0146) (q (ReplayFast.packedGroup 6 0x1440098279026d004e010800d00a200b40858017006206b401b8035002609fc0e486530cca05cc09d817507f200a2021c021007212f45d640298042357c63d8029174100b60168041802e0034010801f004e020c02280e9023607340e8403b801a0bb418382e3066603f469a8309172500de00d801f002e00ec115803700fa0034010802700a204dc0e84037801a00840138083005a00440218051006e05fc0b583030c560e04303837d008e2e546368d33041e125c0d683ef02720e4c0204047816a0032021c021001a30cc5ab8c15026e0fa40e683d304260ab45da40418c26350201dc0830076011408d800901d100ee041802d008a09e201bc3f3001900b6038808280270034028857280230084085400f801a051c178400d801e01fc002819f006e003c258800d00fe004429480430026011c05d8611005a0104013803b1a9a34d46a38073009e2fd2023c0211a7d0106007807f000a067c007823f001900de006800f00fe001400180410042003c03f80050006004400a803f09c607cc2a58cab001e01fc0028037008e32d201bc00f00fe001400180371951011e007807f000a000c01f82b704ca31545b98cb1078603142a0848e801b003c03f8011001a003c03f800508e900360068021001e02b403f400d808e003c03f8005001a015c2b2809e808f015c025800f008e009c25884928097012c02b800f00fe00ec2588d4d0546101c6a3404b80ae012c00c801d00ba0a8c007807f007612c46a6828b036a0e0a02ec02101dd012e007807f00ae00ec013804b0546017405d8c1506a231da02ec3e7001e01fc01d844d187a108c0ea81770705012e013800f00fe138c27f805700ee076c035817900ba012c24f8c6a80bb003c076807e8097008401c804a80af0084007807f000a000c0608037195e32a401c84e303be00740ed8cb5004e012e26a8100808f0d040164041803a009a007c02119fe00846808057004e0104002804b008e307c03d8cd7014a12bc1aa8cdf09da317405b81cb02fe003c5ec404780ba010402b8027002e011406e81370912011a02ec1330081012e680804b00360104002805c80973404025801b0082001400a8b7e80973404020800500ae009c025800b003601ec03c81cb0225012e002801b18b9010602b846b0082012a02bc46b031e015c00f80050211015e00f80bd000a006402f8cd7014a12bc66f81cb000206a46718033051501062358040809f013c1f24027811a009c0418102804f009c5f7800519aa005c02b406588460d7202bcb91004201ec6928d270012015c013806d0002006c6988c2f00ca09fc1384027808a00140134057800a021466880450042024c042807b1a1634340028cd100ae01c4075801b184e000468b842309860d74688856f1a29024e04283688123006c0b4408f84fe307a046c007010a001413d4085857601fc0028ca680df0084064406b804201ac00a8b9480d701ac0378015172501be035806f010a02340478015000a2dcc01d8b9e811f008408084a3069a00545cc803909c6076c28d408d802a2e42042c007010a00545c580bd02ed02160038005010a00ec00a8b70810b001c002801517162dc45c78b8d00220f9c21183a109fa2d8a037c015173901ae035801b063201bc25882c480df028c0028b8080d7028c5cb4037806e00b2034c3db17b5019601080bd1a4d018e0f98ce2805f001c66e4021805e12a40798021011a043a017c08f0043024400d8091029e020c049806f0a6200841e583c901e612f4042806b068a0b8c183841f0336000408e81c3038208cc03183e105de19346ba84ad09d606b41c7839d047209e403484a9005e028403e838507120c3403283a705fa0b1c0ce809d0b82162438d4093802e0242037c00101e602440a78083047201bc1fb809304f2006c050807d06aa05fc198826701cd024e149808880df01bc0dc409188b612a40178040811b001c30d408b8116048c5e3408b801e00245b54089803601f2031c0630ad9011600d804480d314c425e819880b3001c64440439bce0222016c07f000a1554021802d0135010e02184e90aaa07d41b0808b02c1010e2aa802d00fe055c0f4805900d20a8402181aa80d313a42aa808904ca02342858339084214841c884f50b3e01a419b83c10a1e02ec1938468811b13a419e8090808706dc3178042811331bc03f8005096210da040c03509ce057203fc095010602541824029861200a203cc0bd08dd00a605c802880cf001466b406384ae0a0a030c015183d01760d4814a80b7000467140538396057a018c0830057000411c402984c60b72013c1cb020500060138001010600a420c40278052009c00080830006007464540298002004401d80c1195e00ec078800103be04f2013c00105d200a400880f10076026c0ef82e9004d00a601580290002020c26c82e902420534260822c805709d4000808303e600ac018809b00760182018c02b04ea00040418011020500ae000808303e600fc01d8067006203441ea8029005604bc16b40318002020c0f9803f00760482014c001010600bc079803100a6016c0cd8029021e00fa029c0f100a5016e0e78581079206942bc802f025a0ff40fb8269091a046410181ee806300bc0498583028a02aa000c005000200bc079805b19be00c409f405b800216041e48439039e) (ReplayFast.packedGroup 5 0x5c00784190002006c001400180260004001800f000a052c00680130016000c00c84bb0022001c007807b00ce015400281a90a5200cc1458e1319c50006006800300320044003800f00f6019c02a800517062f7c00480010516338a009c00d000e000c007807b00ce01540138245004e00740098014803b000c0078005001615bc0e34015801a00440038003000a003c0128b848027001c001800f00f6019c002802d0006003c0028060802300ac00140078042008c001c00d000e003c090800f000602c42b7800a8007003c0018011003a034a008c003003a009c010800d001e0d3c66b80b300160dec031400b8022009c0c7807b001a00440138019000a003c033810d002606a40148ce11702317c005801500ca338a00ac00d000a003c20e802f01f20422009c00f0022001466f8013003e000400a401f804200140078086802b0034007800519c60b9c1e08027021a019c00c81cb017a03dc33c8377001e038a009c00d000a003c66f8011004e04340338333095e01bc67b80bd00020fac0248ce28023003c0098005003600440148015183e007c00d8005001e00b60ec805a80530084011c00f000a336200fc07b00cd006e002800f05ea02f4002800f035201ba009c0210a9e004a00bc0070019004e0018015002300440098021001a003c003805919b23384284845900aa0134047806900cd004e006800f00260162008c03f0022004e002800f00a50046010800d000a003c66c8ce10a120154026806708e62f6a007c091001a020c020801f004e003c0aa80450026005c02a801b00fa004401e85450329005e010801f004e00b4041800f012e05440ba8045017e008c1f4801b0142005a009c041097a14a40094023801a00840618028802f04dc08f808b16ce14445e140118042007c041800f012e00b40088027002e02041054017801a007c041800f012e00b4008802702a205d418181a306fa0d4c242835516ba090c60c40138042007c041800f02aa00dc04b85710ad20c841b882051b95003e007801f004d003e0168011002e00340108089006a01340078013007200c40d6802d0046010c5d4820b0a1100d60078031006a005c00d8b3c806b00840188013001e00e40d6802d0046005c5a74023801a09441c9820d0c4e0c0425584c5002e022a007c021001a004c25e8039006200b40ab8023001e004401a804d00a20dfa01ac02105d200b418583770cbe194c048807500760d4c6a085091aa1003e0108023002612f401c8031035a00b401a80090016082c0ae800f00362eba009c01b00fa003401680170062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23580 : (runProg 6 (evenMask 217) (s23580,get4 s23580 0) p23580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h11 h25 h50 h66 h67 h69 h75 h77 h89 h98 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u13 := (R u77 Z618 77)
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
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s23580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5076,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1236 96),Z5960,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R Z7003 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3417⟩,⟨⟨(R Z322 u3 3),(R Z5339 u127 127),(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1533 32),Z6222,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),Z7270,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩,⟨⟨(R u77 Z647 77),(R Z5531 u127 127),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u67 Z1809 67),(R Z6580 u116 116),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2795,(R (R (R Z7637 u25 25) u89 89) u116 116),Z2795,Z2795⟩,Z4817⟩,⟨⟨Z1016,Z5730,Z1016,Z1016⟩,⟨(R u48 Z2038 48),(R (R Z6807 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3104 u116 116),Z4969⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u75 75),(R Z5156 u127 127),(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨Z2295,(R Z7101 u116 116),Z2295,Z2295⟩,Z3503⟩,⟨⟨Z360,(R Z5362 u127 127),Z360,Z360⟩,⟨(R u32 Z1577 32),Z6404,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2484 112),(R Z7506 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3855⟩,⟨⟨(R u77 Z704 77),Z5573,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6630 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2866 u54 54),(R Z7676 u116 116),(R Z2866 u54 54),(R Z2866 u54 54)⟩,(R Z4902 u127 127)⟩,⟨⟨Z1070,Z5775,Z1070,Z1070⟩,⟨Z2079,Z6856,Z2079,Z2079⟩,Z3165,Z4994⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5205,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R Z1412 u75 75) u89 89),Z6092,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2349 48),Z7145,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3615⟩,⟨⟨Z471,(R Z5389 u127 127),Z471,Z471⟩,⟨(R u96 Z1644 96),(R (R Z6450 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2626 u116 116),(R Z7540 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5624 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 Z1958 118),Z6717,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u50 Z2964 50),(R (R Z7714 u25 25) u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4927⟩,⟨⟨(R u118 Z1134 118),(R Z5816 u127 127),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2136,(R (R Z6906 u25 25) u89 89),Z2136,Z2136⟩,(R u48 (R u32 Z3284 32) 48),Z5018⟩⟩,⟨⟨⟨Z263,Z5279,Z263,Z263⟩,⟨(R u96 Z1457 96),Z6160,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2387 112),(R Z7221 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3666⟩,⟨⟨(R u11 Z522 11),(R Z5416 u127 127),(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6502 u25 25) u89 89),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2719 113),(R (R Z7586 u25 25) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4760⟩,⟨⟨Z967,Z5694,Z967,Z967⟩,⟨Z2007,Z6751,Z2007,Z2007⟩,⟨Z3018,(R Z7804 u116 116),Z3018,Z3018⟩,Z4943⟩,⟨⟨Z1195,(R Z5856 u127 127),Z1195,Z1195⟩,⟨Z2189,Z6967,Z2189,Z2189⟩,Z3335,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5085,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1244 96),Z5980,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2259 48),(R Z7016 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3430⟩,⟨⟨(R u67 Z332 67),Z5345,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1547 96),Z6350,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2472 112),(R (R Z7490 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3763⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5545,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1828,Z6596,Z1828,Z1828⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7642 u25 25) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,(R Z4837 u127 127)⟩,⟨⟨Z1029,(R Z5742 u127 127),Z1029,Z1029⟩,⟨(R u48 Z2048 48),(R (R Z6818 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3115,Z4973⟩⟩,⟨⟨⟨Z154,(R Z5189 u127 127),Z154,Z154⟩,⟨Z1359,Z6048,Z1359,Z1359⟩,⟨(R u77 Z2330 77),Z7110,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3521⟩,⟨⟨Z379,Z5367,Z379,Z379⟩,⟨(R u96 Z1599 96),Z6416,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),(R (R Z7514 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3860⟩,⟨⟨(R u11 Z742 11),Z5578,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R Z1918 u97 97),(R Z6660 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2921 113),(R (R (R Z7699 u25 25) u89 89) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4906⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5780,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z2105 u33 33),Z6865,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R Z3184 u54 54),Z4999⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5221 u127 127),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1420 32),Z6122,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2359 48),Z7155,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3642⟩,⟨⟨Z498,Z5394,Z498,Z498⟩,⟨(R u96 Z1648 96),Z6462,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 Z2642 50),Z7549,(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3885⟩,⟨⟨(R u50 Z896 50),Z5667,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6723,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2985,(R (R (R Z7720 u25 25) u89 89) u116 116),Z2985,Z2985⟩,Z4931⟩,⟨⟨Z1148,Z5826,Z1148,Z1148⟩,⟨(R u98 Z2164 98),Z6913,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3317,Z5023⟩⟩,⟨⟨⟨Z287,(R Z5311 u127 127),Z287,Z287⟩,⟨(R u77 Z1502 77),Z6180,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2402 48),(R (R Z7239 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3672⟩,⟨⟨(R u11 (R Z534 u3 3) 11),Z5454,(R u11 (R Z534 u3 3) 11),(R u11 (R Z534 u3 3) 11)⟩,⟨Z1765,(R (R (R Z6510 u25 25) u89 89) u116 116),Z1765,Z1765⟩,⟨(R u113 Z2726 113),Z7602,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4772⟩,⟨⟨Z971,Z5702,Z971,Z971⟩,⟨Z2017,Z6757,Z2017,Z2017⟩,(R Z3047 u127 127),Z4947⟩,⟨⟨Z1199,(R Z5862 u127 127),Z1199,Z1199⟩,⟨(R u11 Z2204 11),Z6974,(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3352,(R Z5055 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1328 u25 25),Z5998,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2274 112),Z7032,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3452⟩,⟨⟨Z336,(R Z5351 u127 127),Z336,Z336⟩,⟨(R u96 Z1557 96),Z6372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2476 112),(R Z7495 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3824⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z5550 u127 127),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u98 Z1846 98),(R Z6606 u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2832,Z7656,Z2832,Z2832⟩,Z4860⟩,⟨⟨(R Z1039 u116 116),Z5750,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u112 Z2064 112),(R (R Z6830 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3141,(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z161,Z5195,Z161,Z161⟩,⟨(R u11 Z1380 11),Z6066,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u77 Z2336 77),(R (R Z7120 u25 25) u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3530⟩,⟨⟨Z401,Z5373,Z401,Z401⟩,⟨(R u96 Z1604 96),Z6424,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z7519 u25 25) u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3866⟩,⟨⟨(R Z775 u75 75),(R Z5583 u127 127),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6692,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2933 113),(R (R Z7704 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4913⟩,⟨⟨Z1101,(R Z5785 u127 127),Z1101,Z1101⟩,⟨Z2110,Z6887,Z2110,Z2110⟩,Z3222,Z5004⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5231,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1440 96),Z6134,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2363 48),(R Z7162 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3649⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5404,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1652 96),(R Z6472 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,Z7569,Z2646,Z2646⟩,Z4736⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5679 u127 127),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1988,Z6729,Z1988,Z1988⟩,⟨(R Z2994 u114 114),(R (R Z7728 u25 25) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4935⟩,⟨⟨Z1164,(R Z5831 u127 127),Z1164,Z1164⟩,⟨(R u98 Z2171 98),Z6951,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3322,Z5031⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5327,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1519,(R (R Z6190 u25 25) u89 89),Z1519,Z1519⟩,⟨(R u48 Z2409 48),(R (R Z7244 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3699⟩,⟨⟨(R u11 Z568 11),Z5473,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6524 u25 25) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2776 118),Z7615,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4778⟩,⟨⟨(R u67 Z981 67),(R Z5707 u127 127),(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z2022,Z6794,Z2022,Z2022⟩,(R Z3051 u127 127),Z4952⟩,⟨⟨(R u32 Z1215 32),(R Z5867 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2226,(R (R Z6984 u25 25) u89 89),Z2226,Z2226⟩,Z3384,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5132,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1347,(R Z6006 u116 116),Z1347,Z1347⟩,⟨(R u112 Z2281 112),Z7049,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3465⟩,⟨⟨(R Z350 u69 69),Z5357,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1561 96),Z6388,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2480 112),(R (R Z7501 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3829⟩,⟨⟨(R Z694 u13 13),Z5562,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1871,Z6620,Z1871,Z1871⟩,⟨(R Z2838 u127 127),(R Z7661 u116 116),(R Z2838 u127 127),(R Z2838 u127 127)⟩,Z4877⟩,⟨⟨Z1044,Z5765,Z1044,Z1044⟩,⟨(R u112 Z2071 112),(R (R Z6835 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3155 u127 127),Z4985⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5200,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R Z1408 u89 89),Z6076,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u77 Z2340 77),(R (R Z7125 u25 25) u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3566⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z5377,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u32 Z1634 32),Z6436,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2614 113),(R Z7533 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3874⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5597 u127 127),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1953 118),Z6708,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u50 Z2957 50),(R (R Z7709 u25 25) u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4923⟩,⟨⟨Z1126,(R Z5795 u127 127),Z1126,Z1126⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6895 u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3264,Z5014⟩⟩,⟨⟨⟨Z258,Z5255,Z258,Z258⟩,⟨(R u96 Z1450 96),Z6142,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2377 112),Z7213,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3654⟩,⟨⟨(R u11 Z513 11),(R Z5411 u127 127),(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u96 Z1656 96),Z6488,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7581 u25 25) u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z4745⟩,⟨⟨Z941,(R Z5686 u127 127),Z941,Z941⟩,⟨Z1994,Z6740,Z1994,Z1994⟩,⟨Z2999,(R (R Z7732 u25 25) u89 89),Z2999,Z2999⟩,Z4939⟩,⟨⟨Z1187,(R Z5836 u127 127),Z1187,Z1187⟩,⟨(R u98 Z2179 98),Z6959,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3327,Z5036⟩⟩,⟨⟨⟨Z308,Z5334,Z308,Z308⟩,⟨(R u32 Z1523 32),Z6206,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),Z7263,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3706⟩,⟨⟨(R Z613 u75 75),Z5525,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1799,Z6570,Z1799,Z1799⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7622 u116 116),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z4805⟩,⟨⟨Z992,Z5714,Z992,Z992⟩,⟨Z2027,Z6802,Z2027,Z2027⟩,Z3078,Z4960⟩,⟨⟨(R u32 Z1221 32),Z5879,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2237 u75 75),(R (R Z6989 u25 25) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3394,(R Z5072 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5078,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1238 96),Z5962,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2248 48),Z7005,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3424⟩,⟨⟨(R Z323 u3 3),Z5340,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1534 32),Z6224,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2463 48),(R Z7281 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3758⟩,⟨⟨(R u77 Z648 77),Z5534,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u67 Z1810 67),Z6586,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨Z2796,(R (R Z7639 u25 25) u89 89),Z2796,Z2796⟩,Z4818⟩,⟨⟨Z1017,(R Z5731 u127 127),Z1017,Z1017⟩,⟨(R u48 Z2041 48),(R Z6812 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3105,Z4970⟩⟩,⟨⟨⟨Z141,Z5157,Z141,Z141⟩,⟨(R Z1354 u89 89),Z6035,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2312,Z7104,Z2312,Z2312⟩,Z3505⟩,⟨⟨Z366,Z5363,Z366,Z366⟩,⟨(R u32 Z1578 32),(R (R Z6406 u25 25) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2485 112),Z7509,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3856⟩,⟨⟨Z723,Z5574,Z723,Z723⟩,⟨Z1899,Z6640,Z1899,Z1899⟩,⟨(R u118 Z2869 118),(R Z7677 u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩,(R Z4903 u127 127)⟩,⟨⟨Z1083,Z5777,Z1083,Z1083⟩,⟨Z2083,(R Z6857 u116 116),Z2083,Z2083⟩,Z3177,Z4995⟩⟩,⟨⟨⟨Z185,(R Z5207 u127 127),Z185,Z185⟩,⟨Z1413,Z6096,Z1413,Z1413⟩,⟨(R u48 Z2350 48),(R Z7146 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3616⟩,⟨⟨Z472,Z5390,Z472,Z472⟩,⟨(R u96 Z1645 96),(R (R Z6452 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2639 50),Z7542,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5649 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1960 118),Z6718,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2976,(R (R Z7715 u25 25) u89 89),Z2976,Z2976⟩,Z4928⟩,⟨⟨(R u118 Z1139 118),Z5823,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2146,Z6909,Z2146,Z2146⟩,(R u112 (R u96 Z3306 96) 112),Z5019⟩⟩,⟨⟨⟨Z265,Z5286,Z265,Z265⟩,⟨(R u96 Z1458 96),Z6164,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2389 112),(R (R Z7227 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3668⟩,⟨⟨(R u11 Z524 11),(R Z5417 u127 127),(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z6504 u25 25) u89 89),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2720 113),(R (R Z7587 u25 25) u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4762⟩,⟨⟨(R u67 Z968 67),Z5695,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z2014,Z6752,Z2014,Z2014⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7805 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4944⟩,⟨⟨Z1196,Z5857,Z1196,Z1196⟩,⟨(R u11 Z2193 11),Z6968,(R u11 Z2193 11),(R u11 Z2193 11)⟩,Z3337,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1245 96),Z5982,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),Z7019,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3433⟩,⟨⟨(R u67 Z333 67),Z5346,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1548 96),(R (R Z6358 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2473 112),Z7492,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3820⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5547,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R Z1839 u34 34),Z6600,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7652,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4843⟩,⟨⟨Z1036,Z5743,Z1036,Z1036⟩,⟨(R u48 Z2050 48),Z6820,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3121,Z4974⟩⟩,⟨⟨⟨Z156,(R Z5191 u127 127),Z156,Z156⟩,⟨Z1360,Z6050,Z1360,Z1360⟩,⟨Z2332,Z7111,Z2332,Z2332⟩,Z3524⟩,⟨⟨Z380,Z5368,Z380,Z380⟩,⟨(R u96 Z1600 96),Z6418,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2515 113),(R (R Z7515 u25 25) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3861⟩,⟨⟨(R Z748 u13 13),(R Z5580 u127 127),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6664 u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2924 113),(R (R Z7701 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4907⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5781,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6866,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u118 Z3189 118),Z5000⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5225,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),Z6124,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2360 48),(R Z7159 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3644⟩,⟨⟨Z501,(R Z5396 u127 127),Z501,Z501⟩,⟨(R u96 Z1649 96),Z6464,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 Z2643 50),Z7551,(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z4733⟩,⟨⟨(R u50 Z899 50),Z5668,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6724,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2988,(R (R (R Z7721 u25 25) u89 89) u116 116),Z2988,Z2988⟩,Z4932⟩,⟨⟨Z1160,(R Z5827 u127 127),Z1160,Z1160⟩,⟨(R u98 Z2167 98),Z6915,(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3319,(R Z5028 u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5312 u127 127),Z289,Z289⟩,⟨(R u77 Z1508 77),Z6182,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2403 48),(R (R Z7240 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3675⟩,⟨⟨(R u11 (R Z536 u3 3) 11),Z5466,(R u11 (R Z536 u3 3) 11),(R u11 (R Z536 u3 3) 11)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6512 u25 25) u89 89) u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 Z2769 118),Z7603,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z4774⟩,⟨⟨(R u67 Z972 67),Z5703,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z2018,(R Z6758 u116 116),Z2018,Z2018⟩,(R Z3048 u127 127),Z4949⟩,⟨⟨Z1200,Z5864,Z1200,Z1200⟩,⟨(R u11 Z2205 11),(R Z6976 u116 116),(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3359,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5105,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1330 u25 25),Z6000,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2275 112),Z7039,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3454⟩,⟨⟨(R u67 Z343 67),Z5353,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1558 96),Z6376,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2477 112),Z7497,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3825⟩,⟨⟨Z671,Z5551,Z671,Z671⟩,⟨(R u98 Z1848 98),(R Z6608 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2834 u127 127),Z7657,(R Z2834 u127 127),(R Z2834 u127 127)⟩,Z4868⟩,⟨⟨(R Z1040 u116 116),(R Z5751 u127 127),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2065 112),(R (R Z6831 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3150,Z4979⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5196,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1395,Z6070,Z1395,Z1395⟩,⟨(R u77 Z2337 77),(R (R Z7121 u25 25) u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3531⟩,⟨⟨Z403,Z5374,Z403,Z403⟩,⟨(R u96 Z1606 96),(R Z6426 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7520 u25 25) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3868⟩,⟨⟨Z777,Z5584,Z777,Z777⟩,⟨Z1924,Z6696,Z1924,Z1924⟩,⟨(R u113 Z2936 113),(R (R Z7705 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4915⟩,⟨⟨Z1116,Z5786,Z1116,Z1116⟩,⟨Z2112,Z6889,Z2112,Z2112⟩,Z3234,Z5006⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5234 u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),Z6136,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),Z7169,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3651⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5405,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1653 96),Z6478,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,Z7570,Z2647,Z2647⟩,Z4737⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5681,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1989,Z6731,Z1989,Z1989⟩,⟨(R Z2996 u114 114),(R (R Z7729 u25 25) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,(R Z4936 u127 127)⟩,⟨⟨Z1167,Z5832,Z1167,Z1167⟩,⟨Z2172,Z6955,Z2172,Z2172⟩,Z3323,Z5033⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5328,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1520 32),Z6198,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),(R (R Z7245 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3701⟩,⟨⟨(R u11 Z569 11),(R Z5505 u127 127),(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1796,(R (R Z6526 u25 25) u89 89),Z1796,Z1796⟩,⟨(R u118 Z2780 118),Z7616,(R u118 Z2780 118),(R u118 Z2780 118)⟩,(R Z4783 u127 127)⟩,⟨⟨(R Z984 u81 81),Z5710,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2024,(R (R Z6795 u25 25) u89 89),Z2024,Z2024⟩,Z3054,Z4956⟩,⟨⟨(R u32 Z1216 32),(R Z5870 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2227,(R (R Z6985 u25 25) u89 89),Z2227,Z2227⟩,Z3385,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z5137 u127 127),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1348,(R Z6008 u116 116),Z1348,Z1348⟩,⟨(R u112 Z2285 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3498⟩,⟨⟨Z353,Z5358,Z353,Z353⟩,⟨Z1572,Z6390,Z1572,Z1572⟩,⟨(R u112 Z2481 112),Z7503,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3830⟩,⟨⟨(R Z695 u13 13),Z5563,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6622,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2839 u127 127),(R Z7667 u116 116),(R Z2839 u127 127),(R Z2839 u127 127)⟩,Z4881⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z5767 u127 127),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u112 Z2073 112),(R (R Z6836 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3156,Z4991⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5201,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6078 u116 116),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u77 Z2341 77),(R (R Z7126 u25 25) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3589⟩,⟨⟨(R u1 Z415 1),Z5379,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1636 32),Z6440,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2615 113),Z7535,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3875⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1955 98),Z6712,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2958,(R (R Z7710 u25 25) u89 89),Z2958,Z2958⟩,Z4924⟩,⟨⟨Z1127,(R Z5801 u127 127),Z1127,Z1127⟩,⟨(R (R Z2133 u73 73) u97 97),Z6903,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u48 (R u32 Z3274 32) 48),Z5015⟩⟩,⟨⟨⟨Z260,(R Z5257 u127 127),Z260,Z260⟩,⟨(R u96 Z1451 96),(R Z6148 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2378 112),Z7214,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3656⟩,⟨⟨(R u11 Z516 11),Z5412,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u96 Z1657 96),Z6492,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R Z7582 u25 25) u89 89) u116 116),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4746⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5689,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1996,(R Z6742 u116 116),Z1996,Z1996⟩,⟨Z3005,(R Z7770 u116 116),Z3005,Z3005⟩,Z4940⟩,⟨⟨Z1190,(R Z5837 u127 127),Z1190,Z1190⟩,⟨(R u98 Z2180 98),(R (R Z6960 u25 25) u89 89),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3328,Z5042⟩⟩,⟨⟨⟨Z309,Z5335,Z309,Z309⟩,⟨(R u32 Z1530 32),(R Z6210 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2431 112),Z7265,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3708⟩,⟨⟨(R Z614 u75 75),Z5526,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u67 Z1800 67),Z6572,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7634 u25 25) u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z4807⟩,⟨⟨Z993,Z5715,Z993,Z993⟩,⟨Z2028,Z6804,Z2028,Z2028⟩,Z3081,Z4966⟩,⟨⟨(R u96 Z1229 96),(R Z5930 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2238 u75 75),(R (R Z6990 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3395,Z5073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z1241 96),Z5974,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),Z7007,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3425⟩,⟨⟨(R Z326 u3 3),Z5342,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1535 32),Z6226,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2465 48),(R Z7282 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3759⟩,⟨⟨(R u77 Z654 77),Z5543,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1812 u97 97),Z6588,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2797,(R (R Z7640 u25 25) u89 89),Z2797,Z2797⟩,Z4820⟩,⟨⟨Z1018,Z5738,Z1018,Z1018⟩,⟨(R u48 Z2044 48),Z6814,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3108,Z4971⟩⟩,⟨⟨⟨Z152,(R Z5164 u127 127),Z152,Z152⟩,⟨(R Z1355 u89 89),Z6036,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2318 u13 13),(R (R Z7107 u25 25) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3506⟩,⟨⟨Z377,Z5365,Z377,Z377⟩,⟨(R u32 Z1579 32),(R (R Z6408 u25 25) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2487 112),Z7511,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3858⟩,⟨⟨Z724,(R Z5576 u127 127),Z724,Z724⟩,⟨Z1905,Z6648,Z1905,Z1905⟩,⟨(R u118 Z2870 118),(R (R Z7697 u25 25) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4904⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z5778 u127 127),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2084,Z6860,Z2084,Z2084⟩,Z3181,Z4996⟩⟩,⟨⟨⟨Z186,Z5213,Z186,Z186⟩,⟨(R u32 Z1414 32),Z6118,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2351 48),Z7150,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3617⟩,⟨⟨Z483,Z5391,Z483,Z483⟩,⟨(R u96 Z1646 96),Z6458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2640 50),Z7545,(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3881⟩,⟨⟨Z883,Z5665,Z883,Z883⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6719,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2982,(R (R Z7716 u25 25) u89 89),Z2982,Z2982⟩,Z4929⟩,⟨⟨(R u118 Z1140 118),Z5824,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2158 u34 34),Z6910,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u112 (R u96 Z3309 96) 112),(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z267,Z5298,Z267,Z267⟩,⟨Z1466,Z6168,Z1466,Z1466⟩,⟨(R u112 Z2390 112),Z7229,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3670⟩,⟨⟨(R u11 Z531 11),(R Z5430 u127 127),(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z6506 u25 25) u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2724 113),Z7598,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4769⟩,⟨⟨Z969,(R Z5697 u127 127),Z969,Z969⟩,⟨Z2015,(R (R Z6753 u25 25) u89 89),Z2015,Z2015⟩,⟨Z3028,(R Z7837 u116 116),Z3028,Z3028⟩,Z4945⟩,⟨⟨Z1197,(R Z5859 u127 127),Z1197,Z1197⟩,⟨(R u11 Z2202 11),(R (R Z6971 u25 25) u89 89),(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3341,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5087 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),(R (R Z5986 u25 25) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2269 112),Z7020,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3437⟩,⟨⟨Z334,Z5347,Z334,Z334⟩,⟨(R u96 Z1549 96),(R (R Z6360 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),Z7493,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3821⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5548,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R Z1844 u34 34),Z6602,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2820,Z7653,Z2820,Z2820⟩,Z4846⟩,⟨⟨(R Z1037 u116 116),Z5744,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2058 112),Z6821,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3130 u53 53) u57 57),Z4976⟩⟩,⟨⟨⟨Z158,Z5193,Z158,Z158⟩,⟨(R u11 Z1370 11),Z6054,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u77 Z2334 77),Z7116,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3525⟩,⟨⟨Z383,Z5371,Z383,Z383⟩,⟨(R u96 Z1601 96),Z6420,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R (R Z7516 u25 25) u89 89) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3862⟩,⟨⟨(R u77 Z765 77),Z5581,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6668 u116 116),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7702 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4911⟩,⟨⟨Z1095,(R Z5782 u127 127),Z1095,Z1095⟩,⟨(R (R Z2108 u33 33) u57 57),Z6879,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R u118 Z3192 118),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5227,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1431 32),(R (R Z6126 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2361 48),(R Z7160 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3645⟩,⟨⟨Z504,Z5397,Z504,Z504⟩,⟨(R u96 Z1650 96),Z6466,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 Z2644 50),(R Z7556 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z4734⟩,⟨⟨(R u50 Z902 50),Z5669,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1977,(R Z6725 u116 116),Z1977,Z1977⟩,⟨Z2991,(R (R (R Z7722 u25 25) u89 89) u116 116),Z2991,Z2991⟩,Z4933⟩,⟨⟨Z1161,Z5828,Z1161,Z1161⟩,⟨Z2169,Z6946,Z2169,Z2169⟩,Z3320,Z5029⟩⟩,⟨⟨⟨Z293,Z5317,Z293,Z293⟩,⟨(R u77 Z1512 77),Z6186,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2404 48),(R (R Z7241 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3677⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z5467,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6518 u25 25) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2770 118),(R Z7606 u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4775⟩,⟨⟨(R u67 Z979 67),(R Z5704 u127 127),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2019,Z6760,Z2019,Z2019⟩,Z3049,Z4950⟩,⟨⟨(R u32 Z1209 32),(R Z5865 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u11 Z2208 11),Z6980,(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3372,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5107,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1332 u25 25),Z6002,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u112 Z2279 112),(R (R Z7042 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3455⟩,⟨⟨(R u67 Z344 67),Z5355,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1559 96),(R Z6378 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2478 112),Z7498,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3827⟩,⟨⟨(R Z692 u13 13),(R Z5558 u127 127),(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u98 Z1857 98),Z6614,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2835 u127 127),Z7658,(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4870⟩,⟨⟨(R Z1041 u116 116),(R Z5760 u127 127),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2067 112),(R (R Z6832 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3152 u127 127),Z4981⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5197,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1404,Z6072,Z1404,Z1404⟩,⟨Z2338,(R (R (R Z7122 u25 25) u89 89) u116 116),Z2338,Z2338⟩,Z3533⟩,⟨⟨Z404,Z5375,Z404,Z404⟩,⟨(R Z1624 u127 127),(R Z6428 u116 116),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2612 113),(R (R Z7521 u25 25) u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3869⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5585 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6700,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R Z2942 u89 89),(R (R (R Z7706 u25 25) u89 89) u116 116),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4921⟩,⟨⟨(R Z1121 u54 54),(R Z5787 u127 127),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2115,(R (R Z6890 u25 25) u89 89),Z2115,Z2115⟩,Z3235,Z5012⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5250,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1445 96),Z6138,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2375 112),(R (R Z7204 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3652⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5408,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1654 96),Z6480,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,(R (R Z7579 u25 25) u89 89),Z2648,Z2648⟩,Z4742⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5683,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1990,Z6734,Z1990,Z1990⟩,⟨(R Z2997 u114 114),(R (R Z7730 u25 25) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4937⟩,⟨⟨Z1181,Z5833,Z1181,Z1181⟩,⟨(R u98 Z2176 98),Z6957,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3325,Z5034⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5330,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),Z6202,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R (R Z7246 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3703⟩,⟨⟨Z591,(R Z5520 u127 127),Z591,Z591⟩,⟨Z1797,(R (R Z6528 u25 25) u89 89),Z1797,Z1797⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z7620 u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,(R Z4798 u127 127)⟩,⟨⟨Z989,Z5711,Z989,Z989⟩,⟨Z2025,Z6798,Z2025,Z2025⟩,Z3075,Z4957⟩,⟨⟨(R u32 Z1218 32),(R Z5871 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2229,(R (R (R Z6986 u25 25) u89 89) u116 116),Z2229,Z2229⟩,Z3388,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z5138,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1350,Z6020,Z1350,Z1350⟩,⟨(R u112 Z2286 112),Z7087,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3500⟩,⟨⟨Z354,Z5359,Z354,Z354⟩,⟨(R u32 Z1573 32),Z6392,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2482 112),Z7504,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3831⟩,⟨⟨Z697,Z5564,Z697,Z697⟩,⟨(R (R Z1894 u33 33) u53 53),Z6624,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2840,Z7670,Z2840,Z2840⟩,(R Z4882 u127 127)⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5771,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u112 Z2074 112),(R (R Z6837 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3157 u127 127),Z4992⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5202,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1410 u75 75) u89 89),Z6086,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2342,(R (R Z7127 u25 25) u89 89),Z2342,Z2342⟩,Z3613⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z5380,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z1642 32),Z6444,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),Z7536,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3876⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5611,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6713,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2959,(R (R Z7711 u25 25) u89 89),Z2959,Z2959⟩,Z4925⟩,⟨⟨(R u118 Z1128 118),(R Z5813 u127 127),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6904,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u48 (R u32 Z3280 32) 48),Z5016⟩⟩,⟨⟨⟨Z261,Z5269,Z261,Z261⟩,⟨(R u96 Z1452 96),Z6154,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2385 112),Z7215,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3663⟩,⟨⟨(R u11 Z518 11),(R Z5414 u127 127),(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1658 96),(R (R Z6498 u25 25) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z7584 u25 25) u89 89),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4751⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5692 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2004,Z6744,Z2004,Z2004⟩,⟨Z3006,(R Z7783 u116 116),Z3006,Z3006⟩,Z4941⟩,⟨⟨Z1192,(R Z5849 u127 127),Z1192,Z1192⟩,⟨(R u98 Z2182 98),Z6963,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3331,Z5044⟩⟩,⟨⟨⟨Z310,Z5336,Z310,Z310⟩,⟨(R u32 Z1531 32),Z6218,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2432 112),(R Z7266 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3710⟩,⟨⟨(R Z616 u75 75),Z5529,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u67 Z1801 67),Z6574,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7635 u25 25) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,(R Z4812 u127 127)⟩,⟨⟨Z999,(R Z5716 u127 127),Z999,Z999⟩,⟨Z2029,Z6805,Z2029,Z2029⟩,(R Z3099 u116 116),Z4967⟩,⟨⟨(R u96 Z1232 96),Z5954,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2240 u75 75),(R (R Z6991 u25 25) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3397,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5082,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u96 Z1242 96),Z5978,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),Z7009,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨(R u67 Z331 67),Z5344,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1546 96),Z6228,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2471 48),Z7489,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3761⟩,⟨⟨(R u77 Z660 77),Z5544,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨Z2807,(R (R Z7641 u25 25) u89 89),Z2807,Z2807⟩,Z4822⟩,⟨⟨Z1027,Z5741,Z1027,Z1027⟩,⟨(R u48 Z2047 48),Z6815,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3109,Z4972⟩⟩,⟨⟨⟨Z153,(R Z5182 u127 127),Z153,Z153⟩,⟨(R Z1356 u89 89),Z6046,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2326,Z7109,Z2326,Z2326⟩,Z3519⟩,⟨⟨Z378,Z5366,Z378,Z378⟩,⟨(R u32 Z1582 32),Z6414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2511 113),(R (R Z7513 u25 25) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3859⟩,⟨⟨(R u11 Z741 11),Z5577,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1911,Z6652,Z1911,Z1911⟩,⟨(R Z2891 u116 116),(R (R Z7698 u25 25) u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4905⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5779,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6863 u116 116),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,(R Z3182 u54 54),Z4997⟩⟩,⟨⟨⟨Z187,Z5214,Z187,Z187⟩,⟨(R u32 Z1419 32),Z6120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),(R Z7152 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3618⟩,⟨⟨Z497,Z5393,Z497,Z497⟩,⟨(R u96 Z1647 96),Z6460,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 Z2641 50),(R Z7546 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3884⟩,⟨⟨Z895,Z5666,Z895,Z895⟩,⟨(R u98 Z1963 98),(R (R Z6720 u25 25) u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2984,(R (R (R Z7719 u25 25) u89 89) u116 116),Z2984,Z2984⟩,Z4930⟩,⟨⟨Z1142,Z5825,Z1142,Z1142⟩,⟨(R Z2162 u34 34),(R Z6911 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u112 (R u96 Z3310 96) 112),Z5021⟩⟩,⟨⟨⟨Z270,(R Z5309 u127 127),Z270,Z270⟩,⟨(R (R Z1489 u13 13) u25 25),Z6178,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2401,Z7236,Z2401,Z2401⟩,Z3671⟩,⟨⟨(R u11 (R Z533 u3 3) 11),(R Z5453 u127 127),(R u11 (R Z533 u3 3) 11),(R u11 (R Z533 u3 3) 11)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6508 u25 25) u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2725 113),(R Z7599 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4770⟩,⟨⟨(R u67 Z970 67),Z5698,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z2016,Z6756,Z2016,Z2016⟩,⟨(R Z3046 u127 127),(R Z7841 u116 116),(R Z3046 u127 127),(R Z3046 u127 127)⟩,Z4946⟩,⟨⟨Z1198,(R Z5861 u127 127),Z1198,Z1198⟩,⟨Z2203,Z6973,Z2203,Z2203⟩,Z3351,(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R (R Z5988 u25 25) u89 89),Z1307,Z1307⟩,⟨(R u112 Z2273 112),(R Z7024 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3451⟩,⟨⟨Z335,Z5349,Z335,Z335⟩,⟨(R u96 Z1556 96),Z6368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),Z7494,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3823⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5549,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u98 Z1845 98),Z6604,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2823,(R Z7654 u116 116),Z2823,Z2823⟩,(R Z4848 u127 127)⟩,⟨⟨(R Z1038 u116 116),Z5748,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u112 Z2061 112),Z6828,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3137,Z4977⟩⟩,⟨⟨⟨Z159,Z5194,Z159,Z159⟩,⟨(R u11 Z1379 11),(R (R Z6058 u25 25) u89 89),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2335,(R (R Z7119 u25 25) u89 89),Z2335,Z2335⟩,Z3528⟩,⟨⟨Z400,(R Z5372 u127 127),Z400,Z400⟩,⟨(R u96 Z1603 96),Z6422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7518 u25 25) u89 89),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3863⟩,⟨⟨(R u77 Z766 77),Z5582,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6672 u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2930 113),(R (R Z7703 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4912⟩,⟨⟨Z1100,Z5784,Z1100,Z1100⟩,⟨(R (R Z2109 u33 33) u57 57),Z6884,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3207,Z5002⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5229,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1432 32),(R (R Z6128 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2362 48),(R Z7161 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3647⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5403,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1651 96),Z6468,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,(R (R Z7567 u25 25) u89 89),Z2645,Z2645⟩,Z4735⟩,⟨⟨Z920,(R Z5671 u127 127),Z920,Z920⟩,⟨Z1978,Z6727,Z1978,Z1978⟩,⟨(R Z2993 u114 114),(R (R Z7727 u25 25) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4934⟩,⟨⟨Z1162,Z5830,Z1162,Z1162⟩,⟨(R u98 Z2170 98),(R (R Z6948 u25 25) u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3321,Z5030⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5319,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1514 u89 89),Z6188,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2405 48),(R (R (R Z7242 u25 25) u89 89) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3697⟩,⟨⟨(R u11 Z567 11),Z5470,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6520 u25 25) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 Z2774 118),(R Z7612 u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4776⟩,⟨⟨Z980,(R Z5706 u127 127),Z980,Z980⟩,⟨Z2020,Z6762,Z2020,Z2020⟩,(R Z3050 u127 127),(R Z4951 u127 127)⟩,⟨⟨(R u32 Z1210 32),Z5866,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u11 Z2209 11),(R (R Z6983 u25 25) u89 89),(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3375,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5128,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1333,Z6004,Z1333,Z1333⟩,⟨(R u112 Z2280 112),(R Z7047 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3456⟩,⟨⟨(R u67 Z345 67),Z5356,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1560 96),(R Z6380 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2479 112),Z7500,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3828⟩,⟨⟨(R Z693 u13 13),Z5560,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R Z1869 u116 116),Z6616,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2837 u127 127),Z7659,(R Z2837 u127 127),(R Z2837 u127 127)⟩,(R Z4875 u127 127)⟩,⟨⟨Z1042,Z5764,Z1042,Z1042⟩,⟨(R u112 Z2070 112),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3153 u127 127),Z4983⟩⟩,⟨⟨⟨(R u67 Z172 67),Z5198,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R (R Z1407 u75 75) u89 89),Z6074,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u77 Z2339 77),(R (R Z7124 u25 25) u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3564⟩,⟨⟨Z405,Z5376,Z405,Z405⟩,⟨(R u32 Z1632 32),Z6434,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2613 113),Z7531,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3873⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5586 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1951 98),Z6704,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2946,(R (R Z7708 u25 25) u89 89),Z2946,Z2946⟩,Z4922⟩,⟨⟨(R u118 Z1125 118),(R Z5788 u127 127),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2130 u97 97),Z6893,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3236,Z5013⟩⟩,⟨⟨⟨Z247,Z5252,Z247,Z247⟩,⟨(R u96 Z1446 96),Z6140,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2376 112),Z7211,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3653⟩,⟨⟨(R Z511 u66 66),Z5410,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1655 96),Z6484,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7580 u25 25) u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4743⟩,⟨⟨Z936,Z5684,Z936,Z936⟩,⟨Z1993,(R (R Z6737 u25 25) u89 89),Z1993,Z1993⟩,⟨(R Z2998 u114 114),(R (R Z7731 u25 25) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4938⟩,⟨⟨Z1186,(R Z5834 u127 127),Z1186,Z1186⟩,⟨(R u98 Z2177 98),Z6958,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3326,(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z300,Z5332,Z300,Z300⟩,⟨(R u32 Z1522 32),Z6204,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R (R Z7247 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3704⟩,⟨⟨(R Z612 u75 75),Z5524,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u67 Z1798 67),(R (R Z6532 u25 25) u89 89),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7621 u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z4799⟩,⟨⟨Z991,Z5712,Z991,Z991⟩,⟨Z2026,(R Z6800 u116 116),Z2026,Z2026⟩,Z3077,Z4958⟩,⟨⟨(R u32 Z1219 32),(R Z5872 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2236,(R (R Z6988 u25 25) u89 89),Z2236,Z2236⟩,Z3393,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z5154,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1351,Z6030,Z1351,Z1351⟩,⟨(R u112 Z2287 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3501⟩,⟨⟨Z359,Z5360,Z359,Z359⟩,⟨(R u32 Z1576 32),Z6402,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),Z7505,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3854⟩,⟨⟨(R u77 Z702 77),(R Z5565 u127 127),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6628,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2865,(R Z7675 u116 116),Z2865,Z2865⟩,(R Z4900 u127 127)⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5774,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2076 112),(R (R Z6838 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3158,Z4993⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5203,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1411 u75 75),Z6088,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2348,(R Z7139 u116 116),Z2348,Z2348⟩,Z3614⟩,⟨⟨Z459,(R Z5381 u127 127),Z459,Z459⟩,⟨(R u96 Z1643 96),Z6448,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),Z7538,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3877⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5612,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1957 98),Z6714,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2962,(R (R (R Z7712 u25 25) u89 89) u116 116),Z2962,Z2962⟩,Z4926⟩,⟨⟨(R u118 Z1131 118),(R Z5815 u127 127),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6905,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u48 (R u32 Z3283 32) 48),Z5017⟩⟩,⟨⟨⟨Z262,Z5277,Z262,Z262⟩,⟨(R u96 Z1456 96),Z6156,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2386 112),(R (R Z7216 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3665⟩,⟨⟨(R u11 Z519 11),Z5415,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u98 Z1749 98),(R (R Z6500 u25 25) u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2718 113),(R (R Z7585 u25 25) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4754⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5693,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2006,Z6750,Z2006,Z2006⟩,⟨Z3009,(R Z7797 u116 116),Z3009,Z3009⟩,Z4942⟩,⟨⟨Z1193,Z5855,Z1193,Z1193⟩,⟨Z2185,(R Z6965 u116 116),Z2185,Z2185⟩,Z3333,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z320,Z5337,Z320,Z320⟩,⟨(R u32 Z1532 32),Z6220,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),Z7269,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3733⟩,⟨⟨Z617,Z5530,Z617,Z617⟩,⟨Z1808,Z6576,Z1808,Z1808⟩,⟨Z2787,(R (R Z7636 u25 25) u89 89),Z2787,Z2787⟩,Z4816⟩,⟨⟨Z1005,Z5727,Z1005,Z1005⟩,⟨(R u48 Z2035 48),Z6806,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3103 u116 116),Z4968⟩,⟨⟨(R u96 Z1235 96),Z5956,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2242,Z7001,Z2242,Z2242⟩,Z3412,Z5075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23580 ok23580)
