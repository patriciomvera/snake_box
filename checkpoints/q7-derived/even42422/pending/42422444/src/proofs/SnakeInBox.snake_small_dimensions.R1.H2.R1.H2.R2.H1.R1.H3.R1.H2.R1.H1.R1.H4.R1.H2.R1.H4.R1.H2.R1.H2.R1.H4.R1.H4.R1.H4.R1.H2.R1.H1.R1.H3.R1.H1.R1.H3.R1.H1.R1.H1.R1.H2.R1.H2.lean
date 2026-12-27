import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1315075283132653572) (lf 5829873772398985314328) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128106595147913) (lf 82465788272662) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 82466190950422) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 927831143637172248) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082833550) (lf 7379409283991684235292) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781587041621250719886) (lf 639585914816921608) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140204444672215) (lf 1044946171204288548) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108525670533) (lf 1116987276527599660) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639529) (lf 6862963501421172195358) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 78067741605900) (lf 135804653068487) (lf 135804653068487)) (node (lf 3449251) (lf 9076870049835984470086) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776331) (lf 1144027565989544014) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 88519813898248) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 882783596853886990) (lf 1826911) (lf 1826911)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 6641539518842936737816) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486237360156401674) (lf 91262015537185) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 131956697825452) (lf 108861718052886) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 6641602571436743295004) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 6124985639985762959368) (lf 16174948559) (lf 16174948559)) (node (lf 136904835801273) (lf 9076680881059448520742) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777031044749778950) (lf 819754099167117364) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1414164371881811994) (lf 7527091324072197799966) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14564384969) (lf 294924) (lf 14564384969) (lf 14564384969)) (lf 3375377)) (node (node (lf 85837127663781805736230924) (lf 1144052854756982908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 891801246032773128) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 130851414065166) (lf 17114587351) (lf 17114587351)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 7895963151853741735960) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793849541) (lf 891803996489564198) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144046262788145326) (lf 8560036932408750424090) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198828687) (lf 927831144039825438) (lf 113811198828687) (lf 113811198828687)) (node (lf 103366442524820) (lf 9371729701549977747484) (lf 103366442524820) (lf 103366442524820)) (node (lf 51132995510293) (lf 882780298319003656) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711438235534327868) (lf 1107994367903711274) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 84626873552489231146975240) (lf 963870386754863158) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107373) (lf 8043708244528061857822) (lf 12685107373) (lf 12685107373)) (node (lf 14832853195) (lf 16509747212) (lf 14832853195) (lf 14832853195)) (lf 3522841)) (node (node (lf 52231030431771) (lf 6420169578360718196752) (lf 52231030431771) (lf 52231030431771)) (node (lf 1026932878649892996) (lf 1318924) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 106390194915959185433296928) (lf 1071934784425279502) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342663))) (node (node (node (lf 756688309946753156) (lf 900809545336029200) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 13557309514) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 1107976775717404708) (lf 974965) (lf 974965))) (node (node (lf 114910844559497) (lf 954855490918711336) (lf 114910844559497) (lf 114910844559497)) (node (lf 135801968320663) (lf 8043699236229295472668) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996333166656798742) (lf 107761266884616) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1056893) (lf 13288505414) (lf 1056893) (lf 1056893))) (node (node (lf 1269787) (lf 963880282359513160) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 82472901722126) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 8191210140627843104910) (lf 7379409277394614468624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 882783596853862414) (lf 40136939708425) (lf 40136939708425)) (node (lf 1867938) (lf 1107966880112787476) (lf 1867938) (lf 1867938)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 6641530511643681980440) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 84664811528218) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020815994978472) (lf 1071939182068531222) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 24740152582155) (lf 1080953530968047640) (lf 24740152582155) (lf 24740152582155)) (node (lf 1450033) (lf 8043492070646436053020) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1044909887320064008) (lf 1712209) (lf 1712209)) (node (lf 139654621749462) (lf 1108016358136594468) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 954862087519273109) (lf 819750800632234030) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639129) (lf 7822194193255813709854) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 891790796242665484) (lf 1777753) (lf 1777753)) (lf 3358983)) (node (node (lf 981871590655615114) (lf 981902377450422358) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499769) (lf 10805583988) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 91268994875406) (lf 6376087583) (lf 6376087583)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826477860678582280) (lf 7600770210677578252312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981897982156300426) (lf 1318948) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574799) (lf 10067279894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81604190059559036492267526) (lf 981874339434151964) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 7600833263271384809500) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 6124994647185017716744) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302006923448) (lf 9076870032243798425638) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100615985504407) (lf 954862087988478004) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 7527109338470707314718) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 1107976775717404684) (lf 16711885013) (lf 16711885013)) (lf 3522833)) (node (node (lf 121508719730837) (lf 6346364587667236257808) (lf 121508719730837) (lf 121508719730837)) (node (lf 1515681) (lf 88519813791752) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 8781532962685419290638) (lf 17114587295) (lf 17114587295)) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833034) (lf 7600833261072361553944) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 990906280989769924) (lf 344097) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13577380161132323012656) (lf 111061009776666) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837191354318991) (lf 1080953531370700830) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12617949332) (lf 7379535384781250838556) (lf 12617949332) (lf 12617949332)) (node (lf 14564368581) (lf 1071931485487136776) (lf 14564368581) (lf 14564368581)) (node (lf 14093889002893308969054) (lf 1108013059601661994) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 84122774184073) (lf 1135007172595253302) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9150566932148176764958) (lf 12685058205) (lf 12685058205)) (node (lf 1827035) (lf 1107994367903711244) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 86441664234464075638292494) (lf 7600761199080276983824) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 111061479538700) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 7305604288900155785236) (lf 2105567) (lf 2105567)) (lf 3490121))) (node (node (node (lf 900812294652559497) (lf 1080953530431176720) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810471) (lf 7527109335172172431384) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 16509747233) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867093) (lf 13153894436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936845490254913672) (lf 1116985077504344104) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1107986675685179542) (lf 8855419025868775440412) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384967) (lf 130851011411976) (lf 14564384967) (lf 14564384967)) (node (lf 2105597) (lf 13556940874) (lf 2105597) (lf 2105597))) (node (node (lf 50029859659787) (lf 1144024267454660680) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325111) (lf 7896026217641687826484) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 8781325797102559870990) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 270365) (lf 8855148803294062952464) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 1044923633766301710) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841)) (lf 3424597)))) (node (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 1324087980348203014) (lf 7600761203478323494936) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8560226109437932765320) (lf 10805788698) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980517069) (lf 7453232285785140805654) (lf 16980517069) (lf 16980517069))) (node (node (lf 42334217707533) (lf 734173611149213724) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 78074452492296) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 1044926379994726438) (lf 2039929) (lf 2039929))) (node (node (lf 17044108140551) (lf 927837191689322542) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622837) (lf 6862972508620426952734) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 9932275724) (lf 5973401625) (lf 5973401625)) (lf 3195149)) (node (node (lf 1286173) (lf 1144031964036055126) (lf 1286173) (lf 1286173)) (node (lf 466977) (lf 725162012505718792) (lf 466977) (lf 466977)) (node (lf 8523604047) (lf 8781397854696597929998) (lf 8523604047) (lf 8523604047)) (lf 3522861))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 8855148807692109463576) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 111055640756257) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 9076680872263355498518) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87420906365067) (lf 756694358199435294) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 8855211860285916020764) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 7453160220494521352200) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980336827) (lf 15570108458) (lf 16980336827) (lf 16980336827))) (node (node (lf 100066162573463) (lf 1116991674574110772) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107771) (lf 8043618172535514284062) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 130849266024460) (lf 16711884953) (lf 16711884953)) (lf 3211543)) (node (node (lf 990895282853224602) (lf 7526956208386795044880) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1613893) (lf 88520618311692) (lf 1613893) (lf 1613893)) (node (lf 778273) (lf 8781541969884674048014) (lf 778273) (lf 778273)) (lf 3195205))) (node (node (node (lf 110510650499205) (lf 734172510832263184) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 9150359763266782461976) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 108862456250410) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194321) (lf 135250265948186) (lf 16175194321) (lf 16175194321))) (node (node (lf 26939175854089) (lf 774711505823563816) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508519) (lf 7896044218846057807900) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 7305658325498614562824) (lf 14295802005) (lf 14295802005)) (node (lf 115457138711701987074490430) (lf 111063828348996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119307280507017) (lf 927843788759089210) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091037) (lf 7600842277067709333544) (lf 16980091037) (lf 16980091037)) (node (lf 1794251) (lf 5682263785514463297550) (lf 1794251) (lf 1794251)) (lf 3490077)) (node (node (lf 87421577519247) (lf 8855139796094808195088) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468220762757849094) (lf 725160913396727822) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2105565) (lf 1044916484390027284) (lf 2105565) (lf 2105565)) (lf 3244363))) (node (node (node (lf 2885787659) (lf 734173610880778264) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 8043618169236979400728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491851) (lf 909835987185123398) (lf 131406606491851) (lf 131406606491851)) (node (lf 2023543) (lf 15972810788) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 810742501865848876) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 6346436652957855711262) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 882780301540491272) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033204142090) (lf 1080976071694614604) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 7231817309306648477710) (lf 16980353243) (lf 16980353243)) (lf 3260711)) (node (node (lf 1319069) (lf 8043537100045640073232) (lf 1319069) (lf 1319069)) (node (lf 114912455614661) (lf 88520618442772) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 8781532965983954173972) (lf 66527500509225) (lf 66527500509225)) (lf 3391835)))) (node (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 100067236438178) (lf 9297861658262689251352) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663051) (lf 891801247240732698) (lf 1663051) (lf 1663051)) (node (lf 16980418733) (lf 10066673686) (lf 16980418733) (lf 16980418733))) (node (node (lf 81000834017446539126980612) (lf 810737553593761820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 7600815248872875294748) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 8781289765007005958152) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 127554489745446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447000599) (lf 1080959579020197934) (lf 47832447000599) (lf 47832447000599)) (node (lf 9150418326558640242840) (lf 8043564129339985739806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 882790193923571724) (lf 8120901705) (lf 8120901705)) (lf 3326221)) (node (node (lf 33537051025421) (lf 1135039058432458864) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 747672307484598280) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 107761669537806) (lf 14967070927) (lf 14967070927)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 828759099802173576) (lf 6641584554839210524696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12249052440094493458444) (lf 91270269976614) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140203773255855) (lf 9076843001849941131286) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661720085) (lf 7600842270470639566876) (lf 33538661720085) (lf 33538661720085)) (node (lf 1753300) (lf 84671522357256) (lf 1753300) (lf 1753300)) (node (lf 139654889947322) (lf 909834881834975274) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 117659959279767) (lf 900819991971561526) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 9371783745845017919518) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 13556596748) (lf 52232909840411) (lf 52232909840411)) (lf 3408153)) (node (node (lf 34636696870935) (lf 9297843639466133225488) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 10804822028) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056857) (lf 909805197839646734) (lf 1056857) (lf 1056857)) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 783715955024183312) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055082509) (lf 7600842268271616311320) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271330831) (lf 13154656324) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175145169) (lf 882796790993436708) (lf 16175145169) (lf 16175145169))) (node (node (lf 82209907429036952849055752) (lf 837761900606865448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728470) (lf 9297996768450533867548) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1761367) (lf 9076545756577952743432) (lf 1761367) (lf 1761367)) (node (lf 17114718399) (lf 135253084520516) (lf 17114718399) (lf 17114718399))) (node (node (lf 7969714099905612644488) (lf 1116994973108994106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341791) (lf 9150485872852442087464) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9076464695083194810382) (lf 6241869909) (lf 6241869909)) (lf 3473695)) (node (node (lf 122606218076303) (lf 6346391609265000529936) (lf 122606218076303) (lf 122606218076303)) (node (lf 14362935495) (lf 747686058359308302) (lf 14362935495) (lf 14362935495)) (node (lf 2105553) (lf 8560036929110215540756) (lf 2105553) (lf 2105553)) (lf 3490125))) (node (node (node (lf 5033287691) (lf 810737553325326360) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 6420178592157042720796) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1044946175029739594) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440148023) (lf 1044942872669356068) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10182981059645553156100) (lf 927836092177694764) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825639465) (lf 7895963155152276619294) (lf 3825639465) (lf 3825639465)) (node (lf 14967038103) (lf 8560199052099731406856) (lf 14967038103) (lf 14967038103)) (node (lf 3293443) (lf 909834884653596740) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 981897979403911246) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 8855419042361449857082) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 693632415725469710) (lf 14832803997) (lf 14832803997)) (lf 3424553)) (node (node (lf 29140078370853) (lf 7600833256674315042832) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 891794094777704468) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1044916485195890708) (lf 128108474212521) (lf 128108474212521)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 1315079681179164676) (lf 6198808653873847435288) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107132035269) (lf 10805755926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621449416) (lf 10066624534) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624270987) (lf 954852741401444376) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731410574) (lf 7526983236581629083676) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125297806) (lf 74769206706184) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204444672183) (lf 1071967769371164708) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117110136348821) (lf 1135001675037114412) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 7379472335485979164702) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 78068144259084) (lf 135804653068439) (lf 135804653068439)) (node (lf 3482023) (lf 9076870052035007725642) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820747) (lf 963886879429279828) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 10805583884) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 1044913185855143950) (lf 6376087639) (lf 6376087639)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 6862900447727854010392) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290619402) (lf 91270269943844) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 138554572898476) (lf 111060741341206) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 43432789811215) (lf 927831143905607708) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 6862963500321660567580) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 81372987424776) (lf 14027448465) (lf 14027448465)) (node (lf 1153058410315186392) (lf 9076689888258703278118) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256777044239291973655) (lf 900818892459933748) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107355) (lf 7600878300367170224158) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 111055640756236) (lf 16711885015) (lf 16711885015)) (lf 3440913)) (node (node (lf 103914386186389) (lf 5756068777307456864272) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548449) (lf 1044909887320236040) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9530408974) (lf 14967038111) (lf 14967038111)) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936280432255112) (lf 6641602569237720039448) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13758980293) (lf 1044926379994693665) (lf 13758980293) (lf 13758980293)) (node (lf 139654017433774) (lf 10335109146) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 783713206245908618) (lf 954852741804097566) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12617973941) (lf 6862999529118679597084) (lf 12617973941) (lf 12617973941)) (node (lf 64327135043605) (lf 891787497707962376) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025498824769596) (lf 1044946171204288554) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84628054252200188107210772) (lf 981884785264377910) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 8043735266125826129950) (lf 12685107357) (lf 12685107357)) (node (lf 1810651) (lf 909834881834975244) (lf 1810651) (lf 1810651)) (lf 3244315)) (node (node (lf 34636696838159) (lf 6862891436130552741904) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026937276696404100) (lf 107756703195148) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827037) (lf 9076870019049658892302) (lf 1827037) (lf 1827037)) (lf 3408201))) (node (node (node (lf 900803498022609028) (lf 918823943845543952) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941189349415) (lf 7527091320773662916632) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967755) (lf 13557047370) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121131093) (lf 344100) (lf 8121131093) (lf 8121131093))) (node (node (lf 936836693155233928) (lf 963862690173468712) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 855785096552431766) (lf 8043708243428550230044) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12618104422856315822102) (lf 108860778528776) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1056889) (lf 135253218738246) (lf 1056889) (lf 1056889))) (node (node (lf 32437673631771) (lf 1080973872671359048) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 8043618181331607306286) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 7305586271203111387150) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 8191210140627843072142) (lf 7526983229984559317008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 891790796242821134) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 107762072190996) (lf 1908965) (lf 1908965)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 25841275035655) (lf 6862891440528599253016) (lf 25841275035655) (lf 25841275035655)) (node (lf 128107132035209) (lf 88521021095962) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980517093) (lf 1107967979624366102) (lf 16980517093) (lf 16980517093))) (node (node (lf 42334217674763) (lf 1116982327987077144) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 5534662808028219293704) (lf 5436465229) (lf 5436465229)) (node (lf 139654621749430) (lf 135247850012708) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 954862087250813060) (lf 837765199141748782) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622839) (lf 7895981169550786134046) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 1044913185854963724) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 981886983952629915) (lf 1080981569252753494) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 88519812939784) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 7305658328797149446158) (lf 6376054863) (lf 6376054863)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678565896) (lf 7822131139562495524888) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113263389532298) (lf 107756703219745) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574767) (lf 135249997512726) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370651179753903570950) (lf 1116982328255512604) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16174686381) (lf 7822194192156302082076) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 82472499068936) (lf 16174948553) (lf 16174948553)) (node (lf 1153058409375531192) (lf 13153894442) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 7600896314765679738910) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 344076) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 846764701413228692) (lf 6420151563962208682000) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1450145) (lf 78067540279308) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 9076680867865308987406) (lf 778333) (lf 778333)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342097980676988938) (lf 7822194189957278826520) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1695823) (lf 1318954) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 127553684439066) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927837191354310794) (lf 1116982328389730334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 103366442524820) (lf 7527109337371195686940) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368533) (lf 1107960283042971656) (lf 14564368533) (lf 14564368533)) (node (lf 14093889002893308969022) (lf 1108016358136594474) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 101715094462613) (lf 1144014371850010678) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 14967070875) (lf 1107996566926999564) (lf 14967070875) (lf 14967070875)) (lf 3391773)) (node (node (lf 86441664369572614550798358) (lf 7822122127965194256400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027664488512367419398) (lf 127550328414220) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1826977) (lf 747678904554389524) (lf 1826977) (lf 1826977)) (lf 3539273))) (node (node (node (lf 1138699) (lf 1116982327450206224) (lf 1138699) (lf 1138699)) (node (lf 61026049810447) (lf 7600896311467144855576) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439695047) (lf 16509837430) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867061) (lf 13288128548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9150566931048665137180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667287) (lf 9127755784) (lf 16577667287) (lf 16577667287)) (node (lf 2105593) (lf 135253487173706) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 927853684363739212) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 9076473702282449567758) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 270361) (lf 9297870661063897497616) (lf 270361) (lf 270361)) (node (lf 57729796874249) (lf 1071934784021995534) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 130851816718356) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 7895909108658213191704) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 10335821850) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980517037) (lf 8560036930209727168534) (lf 16980517037) (lf 16980517037))) (node (node (lf 42334217805837) (lf 756694358065217564) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 6420223628153316507676) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 7231763262812585050120) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 107763280150566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30238650343447) (lf 954858789453594670) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 7379481342685233922078) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 10066509836) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 15944730714125) (lf 1080983768276009050) (lf 15944730714125) (lf 15944730714125)) (node (lf 401441) (lf 725164211529007112) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 9529802766) (lf 6375989279) (lf 6375989279)) (lf 3457327))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 9150296712871999160344) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458688581) (lf 111061479538724) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735759) (lf 8560181045397803286550) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96216999387275) (lf 774708756708950046) (lf 96216999387275) (lf 96216999387275)) (node (lf 8855234388183685070992) (lf 9297933718055750565916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602709) (lf 8559964864919107715080) (lf 14698602709) (lf 14698602709)) (node (lf 17114554555) (lf 15972810794) (lf 17114554555) (lf 17114554555))) (node (node (lf 117658348617879) (lf 1135006073083625524) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094074925) (lf 8855274911780210950174) (lf 4094074925) (lf 4094074925)) (node (lf 9150562459341049888920) (lf 135247849406476) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3227927)) (node (node (lf 990895282853224596) (lf 7600743184681767469072) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 46734412161093) (lf 82465586855948) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 891790799330131982) (lf 761945) (lf 761945)) (lf 3227973))) (node (node (node (lf 92919001325701) (lf 734173610343907344) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941055131685) (lf 6862972505321892069400) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104534031) (lf 111061479538730) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175194289) (lf 891797396399898650) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 783718705078321192) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424767508503) (lf 8043618171436002656284) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 7453232278088559411208) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783983) (lf 127556503011396) (lf 17114783983) (lf 17114783983))) (node (node (lf 119309428007063) (lf 963872585778118714) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 14698504347) (lf 81373390077966) (lf 14698504347) (lf 14698504347)) (lf 3359007)) (node (node (lf 105014032031895) (lf 9150287701274697891856) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393167559) (lf 725164211931660302) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 81371645378580) (lf 1810593) (lf 1810593)) (lf 3293515))) (node (node (node (lf 5033271307) (lf 756694357796782104) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 7896134288639582126104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 1044943972181000225) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 950308) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 819749701120606252) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 6641584558137745408030) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 9076680864566774104072) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 15972860014) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426501148682) (lf 1117004868713644108) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819292319) (lf 8043699252721969889338) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 7305604285601620901902) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 1319065) (lf 6420241635954756255760) (lf 1319065) (lf 1319065)) (node (lf 119310502125765) (lf 88520618491924) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 882786898610257940) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 909811792090505242) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980222125) (lf 1044917583901704214) (lf 16980222125) (lf 16980222125))) (node (node (lf 81000834017453136196747268) (lf 819744752848519196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703081) (lf 7895963154052764991516) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 639585921662042120) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 130853024677926) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30238650327047) (lf 1116988376039227438) (lf 30238650327047) (lf 30238650327047)) (node (lf 1531963) (lf 6715425577628246376478) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 891797393312530444) (lf 5973286937) (lf 5973286937)) (lf 3211535)) (node (node (lf 51129237069837) (lf 1144046257687216240) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564849) (lf 747686057956655112) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 108861181181966) (lf 17114587355) (lf 17114587355)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432255142) (lf 6715371531134182948888) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12249052440094493409292) (lf 141298384584742) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139654084813006) (lf 10335059994) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 113811198713999) (lf 837759151492251678) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987297813) (lf 7895990175650529263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1786068) (lf 747672307484622856) (lf 1786068) (lf 1786068)) (node (lf 16913219770) (lf 1044943972181000234) (lf 16913219770) (lf 16913219770))) (node (node (lf 1253401) (lf 918834390481076278) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 8043681222930297585694) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291458122) (lf 15570108428) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3424537)) (node (node (lf 52228882915351) (lf 5829873768000938803216) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 17247272972) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 729121) (lf 9076707889463073259534) (lf 729121) (lf 729121)) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 810737552788455440) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672508940) (lf 7822203197156533583896) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100948774286038799349235726) (lf 13288128545) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174948529) (lf 891803990382395428) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 900812295390167080) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 9371783744745506291740) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 9127149576) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310388959) (lf 111063962566726) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7969822190145161576596) (lf 1135009371618508858) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 675618011847245838) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 7010483411371519295630) (lf 6420178585559972954128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14362984647) (lf 88520215838734) (lf 14362984647) (lf 14362984647)) (node (lf 1712289) (lf 747678909788897300) (lf 1712289) (lf 1712289)) (lf 3539277))) (node (node (node (lf 2885902347) (lf 819744752580083736) (lf 2885902347) (lf 2885902347)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491791) (lf 1071967772794011722) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523800631) (lf 1071964470836232228) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339658901) (lf 954857689941966892) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 8043537107742221467678) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 8781695088973470040072) (lf 16577650887) (lf 16577650887)) (node (lf 3318163) (lf 9076870048736472842308) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558603) (lf 1080977171206242382) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325151) (lf 9150566947541339553850) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 747675606019506190) (lf 16980353229) (lf 16980353229)) (lf 3457321)) (node (node (lf 24741763391493) (lf 7379481334988652527632) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455614601) (lf 891801246838079508) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 84672461881366) (lf 136905372803273) (lf 136905372803273)) (lf 3473761))))) (node (node (node (node (node (lf 141837671120900) (lf 3211625) (lf 141837671120900) (lf 141837671120900)) (node (lf 1315079681447600132) (lf 6346382606463792283672) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912455598217) (lf 882787994900373526) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621449384) (lf 891795194289356822) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624369291) (lf 963859940656201752) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 7600770212876601507868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125265038) (lf 747672307484426248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775308983) (lf 1071984262045827108) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810733705035423876) (lf 1144008874291871788) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9529573388) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 1107996566927343690) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 1135023665269669972) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 88521021857818) (lf 516129) (lf 516129)) (node (lf 6376087631) (lf 1071934784022020110) (lf 6376087631) (lf 6376087631)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 7379409281792660979736) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 10804871204) (lf 120410416455883) (lf 120410416455883)) (node (lf 138553767592108) (lf 127553416003606) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 43433863553039) (lf 954852741669879836) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 7379472334386467536924) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 8559955857719852957704) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315186360) (lf 8781695105466144456742) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84023517546408279848181766) (lf 918833290969448500) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325083) (lf 8043600158137004769310) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 130849265975308) (lf 14564384921) (lf 14564384921)) (lf 3457297)) (node (node (lf 121506572230805) (lf 5829855753602429288464) (lf 121506572230805) (lf 121506572230805)) (node (lf 2105533) (lf 1044923633363648520) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 135249460641806) (lf 17114587343) (lf 17114587343)) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 7379472332187444281368) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738507) (lf 1044926383820439590) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 107762474844186) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764490) (lf 963859941058854942) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103366442524820) (lf 6863008536317934354460) (lf 103366442524820) (lf 103366442524820)) (node (lf 12544308438262711230484) (lf 909801896485879816) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2072765) (lf 1107996566926999594) (lf 2072765) (lf 2072765))) (node (node (lf 84628054252200188107210760) (lf 1080963977066709046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 8043744273325080887326) (lf 16980091067) (lf 16980091067)) (node (lf 14832853147) (lf 1044943972181000204) (lf 14832853147) (lf 14832853147)) (lf 3277083)) (node (node (lf 52228882882575) (lf 7379400270195359711248) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276964839556) (lf 108856349040652) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1827033) (lf 82473304375316) (lf 1827033) (lf 1827033)) (lf 3424585))) (node (node (node (lf 900812294115631236) (lf 927831143100301328) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026184060967) (lf 7600878297068635340824) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967751) (lf 15570575464) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131061) (lf 127550328487972) (lf 8121131061) (lf 8121131061))) (node (node (lf 936845490254913678) (lf 981877088682983464) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1107989974287311014) (lf 8043735265026314502172) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12618104419557713690646) (lf 111059801817096) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1056881) (lf 127556905664586) (lf 1056881) (lf 1056881))) (node (node (lf 50029859676187) (lf 1117002669690388552) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 7822347324439237607470) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 7453160223793056235534) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 1318945) (lf 7822131135164449013776) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 891801246435426318) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477)) (lf 3539279)))) (node (node (node (node (lf 10872766596) (lf 3285391) (lf 10872766596) (lf 10872766596)) (node (lf 1324083581899038726) (lf 7379400274593406222360) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8560262142083443769540) (lf 88521021145114) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175112397) (lf 91269531746326) (lf 16175112397) (lf 16175112397))) (node (node (lf 24740957921293) (lf 1134996726496591896) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 639585916293333000) (lf 5436465225) (lf 5436465225)) (node (lf 136356019486902) (lf 11140415526) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 954862087519248516) (lf 900815593925050414) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416622761) (lf 8043555122140730982430) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 1071934784021839884) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 981886983818403978) (lf 1117010366271782998) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499745) (lf 725157614459142152) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 7453232281387094294542) (lf 8523604055) (lf 8523604055)) (lf 3457325))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824393) (lf 7895918115857467949080) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860459298954) (lf 108856349065249) (lf 119860459298954) (lf 119860459298954)) (node (lf 62129856700463) (lf 7305793441184017317910) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370723237347941498886) (lf 1134996726765027356) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879653521) (lf 7895981168451274506268) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 7231799291609604079624) (lf 14027399313) (lf 14027399313)) (node (lf 17114833115) (lf 13288128554) (lf 17114833115) (lf 17114833115))) (node (node (lf 118209782161559) (lf 981883685752750132) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 7822257243650597011486) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 107756703268876) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 990879889489084564) (lf 6641512492847125954576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 2105521) (lf 88520215609356) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 7453376396575170412558) (lf 778329) (lf 778329)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342104577746755594) (lf 7895981166252251250712) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 61028331806735) (lf 1056810) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380161131920359472) (lf 130852219371546) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 7600896313666168111132) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 91268592222216) (lf 14832804037) (lf 14832804037)) (node (lf 14093889002893308837950) (lf 135247850012714) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 119307280507029) (lf 900822190994817082) (lf 119307280507029) (lf 119307280507029)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 14967070923) (lf 1108013059601661964) (lf 14967070923) (lf 14967070923)) (lf 3440925)) (node (node (lf 86441664369572614550798350) (lf 7895909104260166680592) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468216364308684806) (lf 127554154201100) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810649) (lf 9932406804) (lf 1810649) (lf 1810649)) (lf 3162443))) (node (node (node (lf 1006739467) (lf 1144003925214478352) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 7822257240352062128152) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717255) (lf 909834887673495620) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 13556596772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944596496389) (lf 1144006675268616232) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974220062870) (lf 9298140883638609985564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384919) (lf 135249057988616) (lf 14564384919) (lf 14564384919)) (node (lf 2105585) (lf 130857453863016) (lf 2105585) (lf 2105585))) (node (node (lf 50031738707979) (lf 954875282128011340) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 693632410356760590) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 270353) (lf 6346436645261274316816) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 88520216444942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 9933062164) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)))) (node (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 95668787273890) (lf 8043483061248158040088) (lf 95668787273890) (lf 95668787273890)) (node (lf 8560262142083443769480) (lf 882790193923629082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16174915757) (lf 8781397859094644441110) (lf 16174915757) (lf 16174915757))) (node (node (lf 80999653353768227677749252) (lf 774708756574732316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 6641584557038233780252) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 7305550239107557474312) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 108862791794726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47830836387863) (lf 963865988708352046) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 7527055295275178770462) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 1071939182068416524) (lf 8120901717) (lf 8120901717)) (lf 3260685)) (node (node (lf 33537051025429) (lf 1144034163059310682) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788214909369626001440) (lf 74769206878216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 891790796242894862) (lf 8523603999) (lf 8523603999)) (lf 3522863))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 9297870665461944008728) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336231399437) (lf 127554154201124) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 8560199059796312801302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113809185431691) (lf 783715955963707422) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 14631485652) (lf 8781325793804024987656) (lf 14631485652) (lf 14631485652)) (node (lf 17047716058) (lf 950314) (lf 17047716058) (lf 17047716058))) (node (node (lf 117659959230615) (lf 1144013272338382900) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074909) (lf 9150422816960100646942) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 13153894412) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 1302559) (lf 7895891089861657165840) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 84664610144268) (lf 42336097181701) (lf 42336097181701)) (node (lf 761937) (lf 9076689875064563744782) (lf 761937) (lf 761937)) (lf 3293509))) (node (node (node (lf 110511187370117) (lf 756694357259911184) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124898341) (lf 7379481339386699038744) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197556239) (lf 10805477418) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192074449) (lf 91262283989028) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907429036952849072140) (lf 810740302842593320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65425170161687) (lf 8855274910680699322396) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 8560036922513145774088) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783967) (lf 130855037943876) (lf 17114783967) (lf 17114783967))) (node (node (lf 101715094446217) (lf 981886984287633466) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341815) (lf 7896026211044618059816) (lf 4228341815) (lf 4228341815)) (node (lf 1794203) (lf 8781316789903305113614) (lf 1794203) (lf 1794203)) (lf 3408159)) (node (node (lf 122606218076311) (lf 9371648630159615164432) (lf 122606218076311) (lf 122606218076311)) (node (lf 117661570236615) (lf 78067741761550) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777873) (lf 91269397528596) (lf 1777873) (lf 1777873)) (lf 3342667))) (node (node (node (lf 1812062219) (lf 774708756306296856) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 6198817663272125448220) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 1071965570347876385) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827109511255) (lf 16509747236) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801187861) (lf 900814494413422636) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 6715371534432717832222) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 8560181037701221892104) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 135255903092846) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769739) (lf 1144026466477916236) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325175) (lf 8043708259921224646714) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 7453178238191565750286) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 1319057) (lf 7379472327789397770256) (lf 1319057) (lf 1319057)) (node (lf 128106595147973) (lf 141297176625172) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 8560181044298291658772) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375457)))) (node (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 6346391613663047041048) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060747) (lf 909815645750247450) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554573095116) (lf 1071939182068580374) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1171471) (lf 837759151358033948) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 8043537106642709839900) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 9076437670186895654920) (lf 14027448525) (lf 14027448525)) (node (lf 136905775456441) (lf 11141021734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 1135002774548742190) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 7896017198347805163550) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 909811792090447884) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 1135043456478969976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 88519813185544) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 111060204470286) (lf 14967070879) (lf 14967070879)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915957384) (lf 6862945483724127797272) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 882796790993436705) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654084812974) (lf 91269800181786) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 96217938911371) (lf 900809546275553310) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950966136852) (lf 8043564128240474112028) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1786070) (lf 74769609555976) (lf 1786070) (lf 1786070)) (node (lf 17047437498) (lf 1071965570347876394) (lf 17047437498) (lf 17047437498))) (node (node (lf 13745439023113) (lf 927841589735833654) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 8043699237328807100446) (lf 8389107741) (lf 8389107741)) (node (lf 1558297154291458074) (lf 15972810764) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3473689)) (node (node (lf 34636696870927) (lf 6198808649475800924176) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 91270269943820) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 8781695092272004923406) (lf 1056849) (lf 1056849)) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 819744752043212816) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068316686594672459788) (lf 6715425574329711493144) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 100949364644900102929465358) (lf 13288874054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789224625) (lf 1044926379994693668) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 918826693899681832) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 7527172387765978988572) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 909801896485928968) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881518900173848766) (lf 127556637229126) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969822190145161576584) (lf 1144016570873266234) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 7527109346167288709164) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 6124994650483552600078) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 8191075032088930599054) (lf 6641539514444890226704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1646665) (lf 10805690382) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 9932455956) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359055))) (node (node (node (lf 5033385995) (lf 837759151089598488) (lf 5033385995) (lf 5033385995)) (node (lf 855780697969049742) (lf 6715326497336932417564) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125297862) (lf 111058459639841) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 1107993268392067108) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525703317) (lf 963864889196724268) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 6420241643651337650206) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 9076842994153359736840) (lf 14430036119) (lf 14430036119)) (node (lf 3326211) (lf 8781695123058330501190) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603019) (lf 1117005968225271886) (lf 120407060603019) (lf 120407060603019)) (node (lf 9371806279240076607646) (lf 9298140900131284402234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 78068144439310) (lf 14832738461) (lf 14832738461)) (lf 3506473)) (node (node (lf 29139809902597) (lf 8043618164838932889616) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 909815645347594260) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 7305604289999667413014) (lf 136905372803241) (lf 136905372803241)) (lf 3490145))))) (node (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 6420169582758764707864) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 909809593067249686) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992018976014504) (lf 1044917583901655062) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 111061010333835) (lf 981874339165716504) (lf 111061010333835) (lf 111061010333835)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 9126903816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140204310192311) (lf 1108013059601661988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954848893111279748) (lf 810743601377476654) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416639145) (lf 7600833264370896437278) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 882783596853706764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 9076870068527682142312) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759242) (lf 1144030864524427348) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1056831) (lf 10805583914) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 1107963581577854990) (lf 8523604059) (lf 8523604059)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 89462576903014139050622984) (lf 7526983234382605828120) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119860593524939) (lf 294945) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 963859940924637212) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686313) (lf 7527046286976412385308) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 675614713312362504) (lf 16174948557) (lf 16174948557)) (node (lf 1153058410315055288) (lf 9076843010646034153510) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777044239291965446) (lf 927840490224205876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466222637210) (lf 7379535385880762466334) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 11140382732) (lf 14564368585) (lf 14564368585)) (lf 3490065)) (node (node (lf 121508719730843) (lf 6198790635077291409424) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515697) (lf 1071945231127920648) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8560172033800502018062) (lf 14966972575) (lf 14966972575)) (lf 3473729))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438613270539) (lf 7527046284777389129752) (lf 32438613270539) (lf 32438613270539)) (node (lf 14027432133) (lf 1071947978161569825) (lf 14027432133) (lf 14027432133)) (node (lf 13577380161132323209264) (lf 108861986488346) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 927837190414786698) (lf 981874339568369694) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12349513876) (lf 8043600157037493141532) (lf 12349513876) (lf 12349513876)) (node (lf 102762974726248130400518164) (lf 1044909887320260616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089087) (lf 1071984262045827114) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107194376) (lf 1116992774085738550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 1071965570347876364) (lf 14967070923) (lf 14967070923)) (lf 3326235)) (node (node (lf 86440483642843358226989070) (lf 7526974222785304559632) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 108862456250380) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 675621315750838292) (lf 1827025) (lf 1827025)) (lf 3457353))) (node (node (node (lf 900812294652502148) (lf 963859940119330832) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 25841409253391) (lf 7379535382582227583000) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 1319028) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 135247849406500) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252850312) (lf 1080956280485314600) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 8043744272225569259548) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215052822) (lf 127552476479496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105599) (lf 130855440597066) (lf 2105599) (lf 2105599))) (node (node (lf 50031738724379) (lf 1135017068199903304) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 9150512897748741242926) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 8559964868217642598414) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 270367) (lf 8043492064049366286352) (lf 270367) (lf 270367)) (node (lf 48933166948361) (lf 909815644944941070) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 111060607123476) (lf 1876165) (lf 1876165)) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 1324087979945549830) (lf 7526974227183351070744) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 7969930299079227113608) (lf 10335035418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175112365) (lf 7305658333195195957270) (lf 16175112365) (lf 16175112365))) (node (node (lf 42333143965709) (lf 1144003925751349272) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 6124958618387998687240) (lf 7583965263) (lf 7583965263)) (node (lf 139654554370230) (lf 891803990382428198) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1237015) (lf 918829992434565166) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 8855211861385427648542) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 81366276538380) (lf 8120901719) (lf 8120901719)) (lf 3178765)) (node (node (lf 981886983952621706) (lf 1135024764781297750) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 725160912994074632) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 8560036925811680657422) (lf 6376054815) (lf 6376054815)) (lf 3506477))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 8043492068447412797464) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593516682) (lf 108862456250404) (lf 119860593516682) (lf 119860593516682)) (node (lf 69826438094895) (lf 8560172038198548529174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370723245044522893318) (lf 1144003926019784732) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16174686377) (lf 8043555121041219354652) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 7305586267904576503816) (lf 16174948497) (lf 16174948497)) (node (lf 17114833083) (lf 13556596778) (lf 17114833083) (lf 17114833083))) (node (node (lf 118209782210711) (lf 1080962877555081268) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 7896044219945569435678) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 108856349114380) (lf 14564270233) (lf 14564270233)) (lf 3326229)) (node (node (lf 8117414157133615939732) (lf 6862873421732043227152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445588753034933305504) (lf 81366075211788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 8560181040999756775438) (lf 778321) (lf 778321)) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 734170311808974864) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342104577880973322) (lf 8043555118842196099096) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197556295) (lf 2105386) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 10335715354) (lf 16175194345) (lf 16175194345))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 7822257242551085383708) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832803989) (lf 7231871349203642138632) (lf 14832803989) (lf 14832803989)) (node (lf 14093889002892771967038) (lf 108864805060676) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 101715094462601) (lf 918836589504331834) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 9372062969021915398174) (lf 16980091053) (lf 16980091053)) (node (lf 14967070875) (lf 1108016358136594444) (lf 14967070875) (lf 14967070875)) (lf 3473693)) (node (node (lf 86441664369572614550765582) (lf 8043483056850111528976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762355195910) (lf 10805477388) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1810641) (lf 882786895388770324) (lf 1810641) (lf 1810641)) (lf 3195211))) (node (node (node (lf 1812045835) (lf 734172511369134104) (lf 1812045835) (lf 1812045835)) (node (lf 61026049777679) (lf 7896044216647034552344) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 909835981346619425) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 15570108452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 9371927859933582409756) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 8560172030501967134728) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 15570206824) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845128286218) (lf 963882481382768716) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325179) (lf 7896134305132256542774) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 84671925010446) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 1319071) (lf 6420223621556246741008) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 725164212334313492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 135249863294996) (lf 62129453998121) (lf 62129453998121)) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 100066833784994) (lf 8855139800492854706200) (lf 100066833784994) (lf 100066833784994)) (node (lf 8560262142083443753096) (lf 891797393312587802) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980418765) (lf 9076545764274534137878) (lf 16980418765) (lf 16980418765))) (node (node (lf 81000833945388945089052676) (lf 783715955829489692) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 6862945485923151052828) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 8559928836122088685576) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 111061815083046) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30238247673863) (lf 981880387217866798) (lf 30238247673863) (lf 30238247673863)) (node (lf 16711622809) (lf 7822203200455068467230) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 10334978060) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 51129237069845) (lf 1117024659922944112) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564861) (lf 88519813136392) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 1071934784022069262) (lf 14967070935) (lf 14967070935)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160329) (lf 9371657641756916432920) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132458688525) (lf 130852689133604) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507191861423) (lf 8781695096670051434518) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938927759) (lf 810737553727979550) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638464533) (lf 7379481341585722294300) (lf 31339638464533) (lf 31339638464533)) (node (lf 14631485652) (lf 9076473698983914684424) (lf 14631485652) (lf 14631485652)) (node (lf 17047716026) (lf 16509747242) (lf 17047716026) (lf 17047716026))) (node (node (lf 963870386419859607) (lf 837769597188259894) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9297996769550045495326) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 13288128524) (lf 51133398212635) (lf 51133398212635)) (lf 3375385)) (node (node (lf 17044242358287) (lf 8043465042451602014224) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 88521021014028) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 761889) (lf 8781559984283183562766) (lf 761889) (lf 761889)) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 774708755769425936) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 7527055291976643887128) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 135250735710250) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 11140382756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 9150422815860589019164) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679573102740) (lf 8781397851398063046664) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17114783935) (lf 13154287684) (lf 17114783935) (lf 17114783935))) (node (node (lf 119307280490633) (lf 1080966176089964602) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341807) (lf 8043618178033072422952) (lf 4228341807) (lf 4228341807)) (node (lf 14698504347) (lf 666610817961197582) (lf 14698504347) (lf 14698504347)) (lf 3440927)) (node (node (lf 105014032031887) (lf 6198817656675055681552) (lf 105014032031887) (lf 105014032031887)) (node (lf 13826064583) (lf 88520215789582) (lf 13826064583) (lf 13826064583)) (node (lf 1777825) (lf 7231871355800711905300) (lf 1777825) (lf 1777825)) (lf 3457357))) (node (node (node (lf 2885804043) (lf 783715955561054232) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221903) (lf 6346391615862070296604) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 1071965573770756166) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 909834881834975268) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10182981046451145187332) (lf 918828892922937388) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8120639543) (lf 6862945487022662680606) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 8781541966586139164680) (lf 16577716439) (lf 16577716439)) (node (lf 3260675) (lf 16509747316) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 963883580894396494) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 8043735281518988918842) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 8781343811501069385742) (lf 16980353237) (lf 16980353237)) (lf 3408169)) (node (node (lf 1368227) (lf 7527046280379342618640) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 10805739540) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899561) (lf 891794097865015316) (lf 136904835899561) (lf 136904835899561)) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 6420178589958019465240) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486230763086635018) (lf 1044923634571608090) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 138554573095084) (lf 107762206408726) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 17043571204103) (lf 900809546141335580) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702701) (lf 6420241642551826022428) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 666607514057605128) (lf 14027448521) (lf 14027448521)) (node (lf 136905775325369) (lf 135251071254566) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856673923078) (lf 1144009973803499566) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1414164371881812010) (lf 6863008537417445982238) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14564384981) (lf 1044919782924828684) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 85837127663781805736280076) (lf 1144050655733727352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 10805641224) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 127552879132686) (lf 14967038159) (lf 14967038159)) (lf 3350935))) (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1044936279962468488) (lf 7822176175558769311768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027432139) (lf 891803990382395425) (lf 14027432139) (lf 14027432139)) (node (lf 131957436039342) (lf 7305658335394219212826) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113810124955787) (lf 918823944785068062) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593222676) (lf 8855220867485170778140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 9127100424) (lf 1744981) (lf 1744981)) (node (lf 1711438235534524476) (lf 108859436351530) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 31337759285257) (lf 954863187500105782) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107381) (lf 7896134291938117009438) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287955624935450) (lf 950284) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490073)) (node (node (lf 52228882915343) (lf 6346382602065745772560) (lf 52228882915343) (lf 52228882915343)) (node (lf 954875284611965060) (lf 10804871180) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 663585) (lf 9076842997451894620174) (lf 663585) (lf 663585)) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 837759150552727568) (lf 110512261243017) (lf 110512261243017)) (node (lf 12617908397) (lf 6862999526919656341528) (lf 12617908397) (lf 12617908397)) (node (lf 100949364644900102929432590) (lf 13556596769) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464106941382832) (lf 1071947978161569828) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114910844559503) (lf 927833893154439208) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669463) (lf 8043681221830785957916) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1044909887320309768) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056895) (lf 130855172161606) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161560200) (lf 927851485340483656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 675618012249899022) (lf 6241869853) (lf 6241869853)) (lf 3178789)) (node (node (lf 8191210140627843104918) (lf 6862900443329807499280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 9530515470) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 882786895388819476) (lf 1876131) (lf 1876131)) (lf 3408207))) (node (node (node (lf 5033517067) (lf 900809545872900120) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176731410598) (lf 6862900449926877265948) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8191291231262545068174) (lf 111061479882826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826975031351) (lf 1107994367903711268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 1080958479508570156) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 6641602572536254922782) (lf 3825541145) (lf 3825541145)) (node (lf 16577650839) (lf 693632409685573644) (lf 16577650839) (lf 16577650839)) (node (lf 3350935) (lf 9076843028238220197958) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 1135020366734786638) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 9371927876426256826426) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 9529753614) (lf 16980353181) (lf 16980353181)) (lf 3522857)) (node (node (lf 29140078338053) (lf 7527172381168909221904) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125705) (lf 1044923634168954900) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 747680004066017302) (lf 132506789159081) (lf 132506789159081)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d327d2c6e51f713e462938f9082fb07c40be4f8d83de3e92784c4a51f1903a60fa80e881c707d407140e783ea039a0d7c1f1035d03960fa80e4835b07c40d641ab83e206aa0d8c1f10361078e0f781e283bf07bc0ef465f8dda197a373c6e51e11057e0f9815e82b307cc0ac415b83e6056a10ac1f704291aae37586aa842f07dc10b46dd8dce1b72354c6eb0d511a9e37586a68d4b1bac35246a38dd61a8a0eec1ef03b907860f781e0882707d4209500183e640027bfc34d0ff91de641387788f570e542e08f7f0f551e863d08394a0630e543d687aa9f5b11e41ed4e8f83a23eb2243c00104011206137826b1d1d0a1e24385c709010a06140839b050d3cde03a8f36a05f3c543b04775807a1dd2794c0371e5140b602780c28def1bdc002502b9f7a0f32814c0230771409e111820ea04b008c1dd480b903e202a37cc0050df21dca80bc03d202d408e01282caa043154c217501f83a204e280ec03b09be406e1e887bb800a1eec41886f0a033112c21150179e8e084280ac4d907a13f5e1ef83b69e6f06dc019871d815e001479b871c8e833f5c3a05013808a0a540468fdaa0231b9414d85ef0c99403e15480e482ab05540854413895e0ac4073441188221754209500d804a06b2805c4a50ade1772325c6e50c9540260f9812b03c5401e25680e4a00b0a4432441b383e206ca801c33d0d813f1e01385e51f8d400609683091fdd3ffe2f383c09ffb14842cf849f0bb93fee2fd85fd00c93f3e2e08fcf039d3fe60f6808f0ad206827fbc1e9067202340d04ff587460e8425480e89fe71b842b1866f0d853fc615d8de48e4b0c0c28e85c10e4a050a7f7c52502b53fb602c80c28eeb1dd41074feb8bce0f0a7f4c25f0892188a7f3c4fd07b11ca63948fd78f5a1f2a5bfc81b0e4f1ffc3934b4d853a126c06a4b3989fa04ca577c1eb060614740a18fd70d312b6e41e87518ffe1d423aec75d15de2b6c0b58a908ebb2d3459c816516fd1c1e383875c9fcb3d6c3264b4d82ce058c5a64fe387ee018a7f0c02500193f7e12f861e9fbb1ba437385510d693f460f5856b01de3f423bdc8190ef51ce60f587388e77209c39d47a58f4a0e527edc1eb028e03647ecc73b104e1c8a3ccc8430f313f5e415873f8ffe1cfa7eac08300193f4e096815c9fa30cf40d04fb78cd63eda7e7c7530fe93f362e087258e76209c3fc47038e061c923a9c8430ea53f2e01483c48e73051c39c81a09f93052409a4fc788120f027a6cf4d04053f1638387288e970edc7a682008e731d2c41b8738902f1c0c40b4fc390521f1e40c87c69f831f1441388148eff1c1c3bf4fbf879e3ef61dc8fbb8f5e1ee27dcc29d093619327dbc3370d853ed619e856b0d321b0c4118835906e20d27d9c789041d3d363b387b58fe61ed23b4c0230ed23d341dd4fb18e0e1d027d7c079083d3eb6040818e93ef07440c447d1886a095c06789f68eeb1dd43e883ce9f5713f41ed4fa98102003278bc2bb1e2d3e9e37385a50bb905f62b9817d03613e961b6818103c13e8e2fe86aa95673e8c198832d15653e8e551833b15b13e861ca86970e021e927c8c4a51f213df67be81a09f3f05ec00646178c2e17827cec5c10d9a21043fa4f8f83e215cc7c74f9b86e20a84109827c97771bac5dd4f9982fa00327cbc1f106860da41d74b5b86e22d6a785c3a707323c2a7cac0a50146287a7c9c33f064d3e461de840e9f1f16642ee45c98b92172c1d74f8d877a15d422445f98bf2178252cca29014229623d1c7a307293e2e2cc84bc9f13148425c4f878a4a14ac25c4f799ef20e527c2c1f704713e0e1718f8183ee00327bfc70710012d6e10982e2904b1b7c3718b5a8e031c044124f7d8b821d2c41b87f68f1720dc3c547fd83e215f40d847e7906e1f9a382c7050ffa17027bdc3bd09ad1f663ff87d89ef31e84420c84310811cc641887309eef08e410cc1f704311d0e40f87429eeb17941e14bbb8c021aaa519ca350cd628ca5dccbbb17720eba7b9c2a7068e097a3cbc8270f2d3dc62f185e09edf0d1c16141db83de076a7b6c3bd082d3dae22883cc9ed307bc0f98a1a989f313c62583ae987730e461d83ae9ecf0da41934bf597e62fd41d74f658bce17820aec1f302b93d8e40f871c9ec31b4c34746d18dbe1b427afc8370e953d76372864b1eb70e5440b88190f4d3d6626884ba8fd7210c3f54f5790221f7642187dc9eab3cd43c147718ee21cd640687348f7f1fcc3df4f399e72108a379c6f300093d4e03f84231ea33cb41274f4f80ee099c12747898ebe1daa37fc6ff0f113d3637f87b69e971e1c37dc0050df31bec37c4f498dfe1dd27a3c77507a21f4637f87c08e3720c438d4785903e1f4237ac78504021bd43b14f458dfe1da27a1c75f0f013c6e0028f1b04091cae417872a9e8300f41074f3f84d2092a79ec03504de084279dc3df079903e60c9801901f11d7e417875e8e1f20bc3874f39800a1f4479bc81f0de53cd63b6820c9e6701fc2104f3180460802797c7d308453cb63c387d38fe61f4a795c44f1e53108c793c3d11e2a1f3a792c42107763c8e3e687af905e1eba790c03905ae083a78fc2031e3b001478dc75f105e1bba78cc19301353c5e00f82049e2b20c43dd4f13903e1e12788c4fd09793c3e3c1876d90621db2786c03d04213c2e0fb827c9e13125c14d85ef0c95) (q (ReplayFast.packedGroup 6 0xc2c355512786e604bc2d181e2a24b169c2d48642a247064c5c7512187ba01a2539c029020d26d60fa81ef03e629cc4da80a31459447e2508637054a197a88ec3df0be60f3488dc7bf100d101e01285e709a23f2c1e184b90976101c2cb8ffca233168c0ee51178a3e44562cf83aea2271b4c34451118aa210b2887c76d1e2a00f48278679041d443631d80bb0c79442e041842ca2130c2c883cf710d554416342907aa207148c354510189fe12e25ddc315177543fe1aa82f10f4543f62b590fb906a1b0287cc12902b50bf617e866b0d2943de14b8648a1eb032406385a3025e0dcc04081dea1e7110c21550f18a620c5c0af49f5a1e2023c04989f4a1e32a9404889c4a1df0ac407450ed8a4214bc09a50eb8a62056a874c02503652d4e0ad815f1f8e135c27f856d09792a5629886aa947328e45a980f11529439e2ef8604a1cb154425d50838c9e18fa836c56f0aea12ea1d2c3a520d9419e1d29082a0170e948334325874a0c927fec3a520153e5e1d28ffc9f1f0e947c745dd874a3e5a1d7c3a50bb90b261d283ae858f0b241cf82c6a1c700dc1e64aed95da2d2a56cc16515b143861d6864a9e9b3d341dc4f9d8b2a0d9c7ce50df86ce1b3a5aec8410d9d2b865708b3d02c62dca586c55503112a9e5ae8aa702c62c12580ca77161a059c580505b8146028482d50dd8d6a061435b4b55833e2d34381874e95eb192c5bf80d694772bd45aa811514752bb65be816315d91ca639483eca183007c86050c9a1921a5a86dc023076d436610f8774a1af154c21650d580ea4192869d0ab03bd434605a800ca19f00a41e050cd89661554865c1b10219432641088410d993d467a88b5aa18f088410650c587ba0f5a861c23b00c9430615d82028e97008c3a5505b80fe416c20f50bf836e02ba7eec21b1e610e967ee83a4a17b09bc01a820ca023239c476862b11a5174648f862912310e961d285d09fd320d43d34fdf9f4a2dfc5a64f2f9e5e1e1a5adc07f083d1bb603690108dd301b45ad43ad902e21221d2c5e70dda1ba41d683a51fbd17660fb85e08ba31bb437485d90ba20eb41d28fe8a17701c41254fbb9f760f3285cc6390db942de18586a8a16b06b40d88349021542ce2bc90b1868606c2857c37703c142b602f831302bd42ae2aa84baa1531eec1e650a786e2429618482e49f6f09847db50a3889e107a850c5a508f9427e41a87a2a13b12fc29a84baa1370db41935099897e12e284bc5550979425637b874502e1424e2aa86bca123117c7ab864aa11f3d2c125508d8a56056a7bccf790d9d416e82d87d4a1170eec844c4bf0975421e00b802d0de5421637990650f0a20da841c4bb097213a4833508188ca416283fcf1d040141f62ac83baa0f70c2c353507988ca41de1fc83d685db2504174c2ed07320ba283ac0211b9941ce0b580aea0e312fc837d03f0775133e26784baa0db134425c84bb077e13a41f89066906f0f7441b506b8a6a136425e50698c0e180c18a86a69913088464450678a8615242ee5065a07e0eda831c02d00261bda830c3510d751c661db80990e321eda82fc2a304fd417616b80390421416e37f824aa0b30fc41eb505784d6092a82ac75b0729414e29a8422a0a3099c01a8210a09f00f41e7504d8fc61fd2825c3f507b1412629186a6a08f1e6c3d150458bca1782821c149208300940334f239e46107a81fc7af000940f61848132a077006437d503984ce092a81bc3e3079d3c9e01b84511e4e107a81ac7350ded40ce01586faa033074406141d7843208540eb830705cd0c961918325075d404e2bf8351036540460678098a00b00ec1e74837906e0f5a801c225002a08027dbc2cd04313ed601686fa9f4709ec10a4f7d8432085c130821b1ef93e5622583d69efb1bd41254b5b8056033c00886f30e260262577c24b14b3086c130821490871c1442548378896107a418c6f11e2a0f3a413c037104d20be32185352031209e22883d0903f192440cc8170fe920360f48f7c900b1264809472583d61c92401c6e11f6920061838b5a8fff3e5452c47fb8dca40120aac02502a91fce3718aee8f931b8480147ad8dc63eda375c6eb1f451a6637186988d2f1b8c34b419f83d2067a0cec1e9033906860f481a08d9b1b7c36646cf8dbe1b3a364c6df0d911b2e36f86ca81a707b406946958dc61a5235fc6e10d7d03660f680d881ab07b406a46478dca191a326c6e50c99051e0f58146828707ac0a1414183d605020a2c1eb02891b0e37086c28d831b8436046498dca19223cac7ad0f291e463d687908f3f1ffc3e4475b8ffe1d6a37ec79f0df91d1e3cf87468e5f1e7c39747198f3e1c62386c79f0e191c5e3f987168fc720643f147d790321f5a3c9c8190f251e3640c878c8fdb209c3f647e9904e1fa23e2c8270f891fc641b87f08f3720dc3cd403f908600fa3f7c8430fdd1d1640687448e5b20343964713903e1c4a3fcc83110091c2e418870a8fef20bc40145c1900217023fac7fb0b811ea63fc85c08f4f1fdc2e047098fea17021cac7a907291bbe3d38394807f1c2401f40058dde001237ec6fd00091bc637880048393079c0e441cb83ce072a0e6c1e70399071e0f381c681af07b406b41cf83ce073a807c497202140262d19008a01b07c4806500783ea403a7f9c1f5200d3fbe0f98fee9f730cdc7f94b4d83da) (ReplayFast.packedGroup 6 0x7d44fe81a116be0a540ca81f314e247fc0f2838b0b7216cc28e8ff715d61d448f68394871707d44fe81a116be023414a81f314e225548ff85d703de07c42ed880516e20e2c2da85690aca3f6c5708b770082010c1de8b570bf2105a1c5c1f513fa07cc53881a116be20145b8808d052a06540f78b3123fe175c0f28ff70e721d343a880430e762d5c0a18bbb03722bac3718394834306540fa89fd03e629c40f78b3123fe175c1d483a303322bb4370856b07120e3c14c829d16ae2de4375861515d62dcc335851d092a023c5b582cb01d60684406874d03761cec0a1438983322bb42b581f513fa07bc59885cb0bb60e245bc861516e61254047838b0e061f5c06a8439013a0284051841916c62dd431b8482871707d44fe819915da0e245bc861516e6023c0ca81f314e20ea41d1874f1ff23f4407582c5858a2daa1c4c56b0dc206540fa89fd03e629c40f78b3123fe175c1d481e503e21c9424d8aeb0d5647b42f48fa51036207440b872720622db417a8b57158a2eec8f08b710eba146c2ca87f4833306540fa89fd03e629c4309861b16f22dcc047856903321d3c0d080eb22ee03bc5b5419983ea27f424d829d0b96176c38187d7102e2d3421c8649013a115420c862709062dd20cad1ff07120e2c19c8199066a065419e8b5f16d62df43098b791fca07d44fe849b03e629c42eb80d91fb61c9c28e881b15d619342f491ae9fcb07d44fe81f314e225541d483ab0082010c0228b5716e22dee2fc8242968f0a7424d8fe49033126c40c8fa495d307bc0f88ae902c62d1a5b6c04305fe03640cc903095d747fc5758b7a95db47fc0f781f115d92c7e1ad86cc8e5703e4395800495d707bc0f88aea958b47fc0f781f116da2c7c0b28ac4a4071aec0fb8616a403184431d51ff83de07c40c58c10a3fb193c31e51fb89f612f2239c473085d47e614e8648a3ef2b6c0cf481f853a126c40f51f59e9642ea7d0c3030a3a3e828f9c1f103de07cc50085110a3a2a1c8f18a8ca3e3476c8f7c0410485476e7d88fc523b531e60f783d308da2c9c2f58c78a1bf172c2ed84fb08f92d262ca90de8383070424d829d0f560e540cb819b0e4e1cfc5a681b70285070614e81c08e4b0a7428e8303067a1c940e0c1c1037e06ec1ca87270e7e2d22392c33d0ad6126c14e851d06061eac2e081bd03723f145a681930e4947b60f78b3103e20d9c1af875d23c22db28f5c73f0e4e146c8ee51e98bae07bc17f8bbb15f5479e2eb83a9109a479636686710d4d478e2eb83a90d021a9a8ecc1ef03e20d541ad8b2523c21d728ebc2ff0532010c1ca91d70e4e47628f0c5d70d0641ea8efc3ab073a09fa8eec0450932476e0a391d9832603628ebc04305321e940a347998082105216cc7a10f320b628eac7a90fda138a8e9c1f503de277c14e8b32a3a307bc0f88b3502ca2b5a56cc1ef03e22b628e7c1f503de277c24d8491166618cc59551cd83de07c40f98a0b02ca288a5a4cb4d0326050a575caeb02c62d228e5c1630ad62d2a8e4c1ef03e207cc517816314292cde08982f520aa073a56ccad9166d471e8d3803d0f820f328e2d163075d470e01080f5077547062b981aea37f095c100503980ee40e28dec1e903da079c4dd805b1501310e0f481ed00e202525d1c30f01fe14ac0af4b9998862e8c1108b989887087c1128c42a37715dc1a880fd036546e600d8023087546de28a86690d2946d60bc91b38ae606c28d8c12f0b46077a8d7c3110d5546b615480e8a35701d437e51a980f61bf28d3c03d0df946961ec849f07b5468e29584b4a34300040db811e9f7b0d3c14f825e87973ef41e5519f885a1274217519d804e0efa8cdc3e9044a400c2f987f90ec14666250865ea32f0fdc1ec51958faa108a4fbc00713ed464e1f983c2a22f127483684bd222e12ea3b2c25701f208143968764a32343cc8c7c59908594636369863aa31707bc0f98a2902322cfa8c4c5d703ea176c0f9806100d2009c206518783ea07bc23780c48f131e24100518587c2087c3a5517f83de07c4586517da2fe45f28c1c4fb09712ce60f781f3167146068c08c5300f630728c0c07d00fe30328bfc07f00e22f228becbbf00e6314a3a4c19d03961d4c3a447a58e761e928bdc59506ce07328bcc33d0d8545de1d483a3058145d616181089e9b03c40778f4c845f08bc8ac8068a29f128c8a75173861a0c1410b5171806e114480d4719886a1c628b7c06700c2148425683ae9e77115c79d516d853a126c325516b86ee16a431a86dc9fb30c0c28e81451fb2035a120c3070542084c120516986061a528b3c5a903c545962ce84bca2c7149c28f83d8a2c30dd42d086870db9457e041846f08551dde41a8776a2bb450c32f84af00c9456e29186a28e5f1cbc3db51598612085a8a8d15122b2115422b8edaa2b33b9c2288edea2af0dec2d481e0a2ab128c07451538cd638a28a8cda11b36113c6ce514f854602ec07245a586f21692896c5972259453618482e2a297168c85751498afa06ca8a3c3e9076d1d1e3a387d4a28b033c02551438956197a8a0c27b043144fe76e83e11da544f62ba83aea2771274241513980b2057a89bc68b0d1e42e629186aa8e1b1c343db45a58b4a42e288dd11b0be944d62cc859f097944ce2a884bca26308cc10a512f9ec61cca896c5211ff944ae22a8422a253))) (q (q (ReplayFast.packedGroup 6 0x1e7c06b83ed013a0f1c22b8485150903b60f781f303e247fc069816b140207d44dd804305320bfc0b681e50dca126c7d288111036207442087270efe035c06c822b0452006c01a86f70de61cb438980ed23e62c7c3ae40ed80361cfc17f8705028e156c2ac80f903f2026a04fd1ff01a606fc1d485d70d5617a40768bbb04ba07d40f781e503e247344e18a7f15aa2b240b485890dca0a7424d8fa50a36011440d87270f3e1c1406b80d907de156c2ac809f003a41ba12ec3a90bae034c35585e923fe07d40f781e503e207cc0b6816b137628045458a810dca0a7424d8fa50a36011440d88170e4e1e7c06b80d907da0fbc01b801d0dfa1edc0e087f50ab641f20e0c0d323fe07bc0f885870b061d748f18a86837f07bc0f891d102d62a320ddc5d707521a9a076c5d7075207c407686eb15ad03b606991ff0bae0ea40f781f102d61bac54640d381a603b48ff81f115a607d44e7829d15d20a54557860f115217820ccc1b7037e3f340a240ed83e2034c076809d03de2a240fa89cf01422af40518ae3032f1af40cac3ab073a18e414140ed83e607c40698a1503ea273c0768043153a011456f804111520ea41d58b7a81db175c1d48195032e07c40fa80d3139e03b40f78a8903e628541d4839d1fb2043c08982e7158d06560f881f501a6273c07680d70e4221043938ad303de2a241ac81f3142a47fc338819515d63f64089811503762b1c57386cd0d0e1d720cac19503e2034c56981ef15120d6445481e5033207041ca832d155e090630c85e0838307c40698ad3115247fc3728ae90337182c2f0419983e607c40698a1505ea06645634195832a1ae20cbc6a715d506560f881ef23fe2bb40ca856715c2034c54481f5139e065c571819b01422af431c920323bd066e06981f1032e2b8c57681950ac62b940f791ff0ace2b842d58ad306621b840768a8906b207cc50a81f5139e079459b8ac723c22bac18186ef072a1c0c3ad80d7039e0104022811515be2b9c1e98f90832f07c40698aed032a158c57281ef23fe159c57085ab15a60cc437080ed15120d640f98a1503ea273c0f280a3166e2b1c8f08aeb06061bbc38187e301ae01040228adf1e123e4420c83c708b5065657681f101a62b4c19886e103de2a241ac81f3142a47fc2eb83a903ca1b04419883f108240c417a8303158e2bac8f0875d0b2a4792076c1f101a62b4c0f78a8906b207cc50a81f5139e47fc2eb81e50b7a16d424a849b15c22ba430a861115da2acc360883f20620bfc17a8303153a2b1c57585fd2251034e8ff81f503de06548e4816313ce066c0e0819707020d5c8ec8aeb0a3a097457691cb0f9220e441d883f0e761c0c120814723b605140c980ed09223cdc0694241a3fe06540b181ef03ea279c8e4819b0382065c1c0825d23962bb43e4883d23d62cec41d881706ae2c641aa8b250082010c57d82410bd217fc7d28ae884bb47fc0ca91c902c6066c0e0819723b22bac28e81ef03e20d6c3ae835716320d54592831d03ea279c19785cb03ca176c12e8ae909360b14580861b167a023c2b4838b10361c9c3ec870501aa10e4229809d08322d0431c8482871707d40f789e709360eac1ce864d23f217b43138afb0713084c13f42c58936023412d878f0f161c9c40980d90c9a010402185e904822bea12ec1ef03ea279c3088b3d011e2efa0e0c1f503de47fc0ca816313ce1b943708ae91696184459e808f1705066e0fa81ef23fe06540b189e7053a2ba40f882951602183c46385e0832f07bc8ff819502c60cbc8e481e503e2065c2d685110a3a146c5a28aeb1676478c8f4875d2062479a0cbc1ef23fe06540b191c9032e0bd41818b2515d606668f086bc832f07d40f791ff032a058c4f3832f2392175c0f281f10bb61bbc81887a3072a1e343eb8817107e3d7c39f91eb1676066c8eb819903821eac8e58569032e159457081471686184402083bd15d2105c2f48b46838347fc0ca832f0b560b143248ae9038207d40f791ff032a058c4f3832f239207c4309861116022cf4046825d1fee10ec8dc8f4c858b16ac04e81ef23fe06540b188c703ea279c2e585db0c4e11645a0848308321aec30b8b3d011e10e20ccc1e5032a0cbc3d1819b206220fc377870303ea07bc8ff816313ce07c40cc80d50b5602340478b0115c2186c0e0c6c115d9066e0fa81ef23fe06540b189e7065e07c424a849b15c22ba430890fd15d9066637787ab0e06066c06a419583e629c41c58aeb0a3a1b8c162819503ea27f40f78b3112aa47fc0f2819916f20a7424d81c1037a06e41b1835f1fb22d8c5628041008601145ab8b710bf209020ccc1ef166225548ff81f10bb60eac0cc836706c61d745b181a18c6a3dc432f419983e629c41c58aeb0a3a0b140d0819503ea27f40f285db07560e3c2f4865f03320e245af808d179d06660f98a7107162bac28e86e3034206540fa89fd03de2cc48ff81e503e20a541478b5f16c6066430a863515da2dcc3ae856b0d8612542ca8fe8871f1b8c401869916fa20b43099031052a2d7a1c5c2c5034206540fa89fd03e629c48ff85d7075207948f68b890d5617a45a38b790dd617ec5ab806900862ea2162c1f314e20c0c57582f5158a25542eb9108834307cc53889550bae068417a8303158a442457541a1874607cc53883a9034203ac07782c48343) (ReplayFast.packedGroup 6 0x2d4a2dec1e71f3903b61aa80ec832b07b40ca45b9865643fa1d2c029074916d603c8f268b07146c4024199853a066206cc29101b114e600d91be892b110c8c8445b806e3cea21dc0110dd910e624d91f8847f15ac8bc423d847e0e9c11e43d38a3a45a21dec30921f10e3e01e820c871715ac3e4438386e646c21c0c083230d0dfe1bd9166863b14b45dd42ff862e2a52162c52322090ae625790ee850b0c5c875425d8a5e42b2120d10f0be9070600b83e9077106fe189815a837b128c07241bb8c9e18120dcc3df21b506861cd83a705c5066624d80d516fe47e20cbc5190bd61a5a0b6c29f04f905a6148864a81db0cac17886ee81b318b432540d3874e0e84160409f8d7607bc0f891ff01a603640b5816701da14e42d785ab013e07cc5008303112207d44dd86e303ca185c2f08a830c322c0404884390fb62efc18e819481db1aec04f86e323fe034c06c816702d607bc0f981f1140214740b4837f06aa29f41ab8a79034206643c8831d070607d44dd81e507560e7407687f5102e06e454181bb1602184c545881f02da065a0ddc09104b506e607681ef03e218440dc8a8a834307bc0f88891034106e60f881f503de26ec1d5839d02da19240cbca750c4e0e220b4c1ef03e247fc04f80d301b2059c0f9816b1402147444886e302d2065c580832d033206862ae855b151e185c5414199907e07bc0f281f10b821b040768a8e832f07c40fa81ef137607940cb85c1092a126c54186151515065e0f781f1032d05a604f91ff01a603640b381ef03e607c40b58a01060607d44dd86e303ca06545808169032f15742ad8a8f0c362a0a0b4d1ff03e207bc06980d902d6079404f86e302ce07d44dd81f314020c0c0ca8b01112205a41208a8e832b0cb414a903082d3027c8ff80d301b2059c0f781f303e205ac50083030a3a07d44dd86e303ca0cc43609031107a0a7414a870515162c0424a8615150503b60f881f503de26ec24a849b1506184454540d983ea07c406991ff01da05944e191cd02d2156c2ac8acf01b2010c0ca8a9681b347fc069816901da05940f8855b1596156456781f51386036456a809f239a066404e80a101462ad40cb8acc832b07c4565889d03ea270c02281950bf22b220ccc1f503e2270c24d829d060614742eb85d301ae1c8c393873b1036051c7d280eb0bd6135c1de8ac8832b07d40f889c30bae176c02080451eda2b220b4c1f503e2034c8ff80ed02ca270c06c8ad509360a742c4809f239a0c0c28e86e3075207941d581a11032170454b85e91f8a47bc0cc80d681b307c406991ff01da05942c4809f239a147437181e5037606e454b81690b821fd43828fc51f621f5c41e81bd154603640ca8aca837b06ec0fa81f113864734181851d07520e8c1d5861315b21eb456182cb01d6051c0208045048617fc56440d983ea07c44e185d70bb60a5404880d90876010402283b1159217fc20b4195837607c430a861115661b0456c416981a647fc076816503e206e454b81f51386027c8e683030dc607bc24a849109322b2c5668ac90c2a17fc5518169052a1d741b38194837347fc069809f239a0c0c28e86e302ca07c40fa89c303ca47342c481bb03421254565861115b2185455980430532065436081b910721cec0a241bb83e215742ad8ad90c222b2a0d0c043053206642e08fc501ad06560fa81f1138607942da8495159618543088ab315b240c441f86c081db1af40f780ed15ee07d44ef809f01a647fc0ca849509362ca459986110d7506568e681ef03ea277c021829903e229fc2af88bb0606147437181e523b620742e08585165605b45998f7102d105b62f68fa481db07bc45d81f513be176c1d580ed23a60a3c58881a10d7903b635e80d303de07c453f855f1176027c8ff91cd0606147437180ed1ee207bc0f88a7f03ea277c2eb81e50bb60eac0b68b330cbe05a431391cf0c6a2cac38485c116221f747e28fb123b6029422f91dd00820f1c20a8b2682db0ea40f283ab093647c42e040ed83de22ec8ff80d3239a027c2e583a907560e742d785390b0a160c5958b2f01da05a4599816d0dba437c34386bb0c2e08ec8858195043105b60f781f114fe07d44ef83030a3a175c2ed862718f247e440d881d23d6476c3cc8b2682d3176c1d586330cbd03b60f788bb1ee1027e8ff80d3013e059c0f78165166a22ec2eb83a9220d027e06991ff0bae0ea40fa81f1037e06ec355809f01da47344e1816d02d2126c24c8ad50bf62b220b4c1f503e2270c54b8043053205a406b416d83ea07c44e18a9700860a6417f81ef14fe0ea42eb86ab0bd207941d1809d036e028c0de8acd02da2b543728fa5168e206c40e873f0efe050411580eb05720b2c561416d8b9607d42ed81f30bf6193c0348485172214141ec416983ea07c44e18a9700860a6417f81ef14fe16241d485d70d5617a40f285d303e61c8c3938fc50e761f1440d864d15aa17ec0348ac91702146c1f785c1028e0ec42ac80eb09ae2b3a076c3a90bae034c35585e9037619c48ff81f503de07c41d181f302d626ec50081c114ea0bfc14c804301da2a2c2fd864f00d22a045d38ba90a3612640b4877d045608a40b680d70e461cec0a380eb05760b2c53d416d840e07bc0f883ab073a0274137828514f105a60f881f503de26ec24c81f31402146c2e585db0e4e)) (q (ReplayFast.packedGroup 6 0x7b40f389e50862017c11689e1077e0ecc5f08267187943de51b834d21ee0af28b4c1ed03ce214c00642bd83da079c0d581b101d603ec07e857f13ba27944f5866f0b6e0e441c686c310721e5c15e4a3783d607b40f389a5146e43de1a690070b9e06c251bc1ed03ce07ac4d28c490b7e0e4c1c883850b6207940208a1d0fee288c1228a1f1f360dc4151828304fa286c313820722d20b241a48a2103f2089c3bc8847102a1b3c87b8a370c6a28c28b4c1e703d628741828a21184f07e4613516786860c9a8afc1ab216600940855145a01a45062bc84b6a27b05e42b9911da01a0032877c0330f7140d610a82e29fa712bc8774a33a00206b42b984b68fb70d3416482a70fb51fee0bb87f786863d9a3edc2a900c11ee681a811e8f1b07ac0f38a3314411a560f581e903da079c500804d1375145618487da84b70c247e9408b807a088401183df154644741e6902b09261ee43e0875f0fee3d2410185f5041e083419982f70a2a19b48e3808b04b620a4339869484b70a5c3c6881704b609a43fd513b86c607324fec30513f94456134820ca2170414085857903611f6e2928fd28f931f243ed510981c208d4205806882b703fc0ad5107a38a1212882c5992275200e3358802a1f30cac87c50ff895e197a87ec57f036143e617c87a0a1eb169c05c81dca1df0ac407250eb86e20a9416450df8a5a1a8a7dac5e31f6943662b6851f0b2e0eba847d08f0785108603984350841435e1b982e4a1ab07dc74650ad8b421af2847c3c5225a12ea841c59b097941fe2cc83aea0fb177c18683110c1141d64918927079224aa834c34b0585413e1e183c10a3e44f281fc5df20d1409e133826f1d6540861f090d88c6f0d7c31b472f80f21cba30cc6e50c3117fe00e85fe8b7b1b7c2de40d9891e03620ddc5e303753f8e0138fe2a02b021486b4ff7810a40827f2c30f05853f661a083269fab0fa411291448133011c04c4fd188da0f6a7e6c4010c113f162cf868e9f8707dc7ea4fbb88de0f6a375c0830dd53ed632786029f6700d46b14fb1886a41ba7d2c2d720a103de0f481eb01ed3e8628f868c823f079c0f5811e9f3b18b42f94aef803a2bba7bec27b21053cd63b990bc80db01e40368d388f5b3cd4378405d88f23eb413d805d07ae14843d684168c6318c435e4f6d8c9e181a7a6c30705c93cf61bd86dc9e77019c03182ad04753ca637c8f3c9e4f00bc8134f23802e3ed278dc7eb09cd3c267d982009aeb01d401981b71aea1bda09bc2cd026d35d639a81269ae71b440e787078e0e2132691cef10cc23bba68ec36f0db931e677a86611de52eee7758ba98cc23ba25b5c221006a2daa5d3c26f015d2e463308eb6971319846f74b8385ae37ba0cac2f303292dee00b8b7a9703198473a4b7d9d3a198474f4b7b87d200b48324b798cc236925bbc6971f860fb20b9c07f02e503e601182bb098603e25bac43116a503e621a80f895d7095c21a87470ece1e1c5754b7380fa01ec7574b719e46436a5b6c4fb1ec12dae37c90bc96d311dc23383ae906f1d9c3a3c7b50fa620dc86d41739e661d1c0b94b6383e60e8c0f883a922e92d7e0388d1c966700e45994b57806609ac8474b538066435202ecfad08f209ec8a08fa321ea01741eb4b4b89de0ffc1ec4b4784fa18fa5a2c37104f91bae1c086ea968700cc8d546eba2be11bc1eb86eb07b52d06111820c967b0084261906e967701f42288ac723292cde34791290d112cd61b681de9667088483f472f88a23ca21ddc5d50d5503e607c872f07752cc6011801d1a452cbe00e8b2b87be4192565c01f15952c962f18eee963f006c03882571e352c76225901496370f740334b198da61af2588c2210a711e261108789218d2c0612b8f7c95f718c43474af784ae3c5a395c2bb00de1caa577c06f0df92bb60308ff300cd2bae29c8a5921752ba61148ae78efe2072572cfcd028d2b8e734801f1bc52b8622b826f1e6d2b7e01d8dfe95b3008c83a4ad795de3cc225ac4d909692b4e22b901a959f112c80d4acb85763c6a363c219060e0852318c6c70c612b1e01b91aa89e713cc8894ac584423d02561c21504320c1c1214abd9cde088c72b4aaf80622aba55ac06300c22ace1ee821b0e952abe1f083cc87970f7c1e541bf837e0192551c3df1f7606e254ec2a305912a5e01c8269211d2a560e0802d207d2a3e1bb81de95130b0c1a481068ddb0f7c3764a81861e14940ae4a7f8a3e135a53ec33f058529ee8b982c294e340bc1e646ed80761bb2530c17f1139297634386bd0d6a0d147b349fd86d20b224f3c39707420e7c1738243042d22a61cc81e2913b0d0c0d7483f89d2458c25c481f885e467c88a481986ea190a409c5cf0baa135a406c6d30d69201631d860b0d691f6e5b48b1b022a29723ecc5670e091f5e6ba8d77089e35ca3e4c7c9163a044c53047c9823a0464510479189721e4425e47ad88ca194431f47a383e607c408247998546039a3bec77d1b451e462b684d68f1f13a41fe83d88f171edc1dd477d8576354a3b2c52500cd1d76369868a8ea309a4863474f8a521a8a3a6c07d0df91ce61ef904e8e4b13b425c47238aa2444488b842e8e3315b41d746ed80fa20c2375d12d085d1a6621883dd20c918de0f58b368c3307b45a3461783d63e82307c0190ec917fe03987188bf301e48b845c18a56) (ReplayFast.packedGroup 6 0x4a40ff800d004a40048d183bc83fb02d41b981290706077c2e1859d03fa06b20ffc1f705c507f607e84b6834f21d41228876834b21f400641a383d6293c5248a4d148e291420d83c918dd04960f5824514ce28f452f8a6f14d607e40ff40b583ce07ac0928871016a31240d1811f143a06940d383430692288c5108245143e07f46138a1a83fb3ea47cd41a7989202d409281e703d6068c08f8a1d034a21c47cf8c49016a04940f381eb0346047c50e81a503da269443881e51446091450f84c5060e2c6c5128fa91fe506960f381eb03da26940278a1b00a22894013800703ca010439981a5034e0d0c1a48a23031e288412281f9143e14ec8a78a31145212bc0fe8a2b21b228b41ea81ff879230b20fec1ed03ce07ac4d283b3144e154c1df41a583d6079c0f689a500a2289401290e9229206920d1c1ed03ce07ac09289a518920e8415482a3143a287c1228a230346009c012805121d21ccc8a48a25034b15e451383b31455068e05a81e703d604944388f9e824b02d40f2830903fe068c0a4812500b2131425a8c49016a07fc09281a3035207f40f28309098a016c07e8157034a00940f385dd0f2e089c15f818f09523e3c0bdc0cb01c904960ff80fb03ce07b44ee817b13d603f44f2866f10a6052405a81a3004a03ac15e8f9f024a2764153825e857b16dc1c8838d03da079c4eb83ef13b207e415e86c287df0c2412f839b053e40d20bdc1ff029202d40d1830903da079c263817b13b20fbc02f8fbd04be12d61cd903487df07b40f384c702f627640ff80fd13ca02d40d185bf0b7601044f0825f05560a9c30d89e913ae403c4f185ef10360ecc3cf83ee82f707fc2638149016a0094184812506d205ec7c1412583da07fc07e81e701f627744298149016a009462481eb059a277c122824713b620044eb81f9180245a47cc808117aa00cc054871f0e6a12d4092453b87260e442f7900f15ce08aa263c1ff01fa02d40d181a5004a0c2462481e503ce016c0d481fd098a131c0bd82270f2d131e0f28309098a01640ab814918920afc25483af0a9e063c1b49034844f079c0bd80851fd61ccc1df8226898b0dc454e41fd80b6016407e80fb034a03ac2df85bb0b6e079c02081fd010a02047e98af116062c2457f8b0f0bde13141f787c30fce199c26344c587620ecc58283bf89521122113c5cf07661c420ffd001212e02d20bec1f9044e1ddc36041238b6e16c429e40b5816a048c0be81fd03da079c0d5834d13b222cc026800c83fb079c012917722d20d340d4c2a904bd05f609181ff03d607b40f389a5143a036c08f4123816a07ac0f38123069205f44388fe1035505f61a480fb0355048e05a81ff189205f418481a9201a06b40d8814901fa45a406e805b057e048c7e1839705c506a60be80b5189215e42be83bf03520afc0fe43bf8af228cc0be42bf83ce013402d83bf0e660afc26283b3117e0032262c8c300190afe45e800c82fb02d40ff8c4903d607b40f389a51442036c3fb8a23048a287c1b8914f02fa13142bc857d14560afc51344c5816a079c0f5887122390afe0f381eb06a228d433785bb0b6e3ee441988390fde1fa415f81ad01d6131215fc1e703d628a42db85b10ae628bc20d853a82fb079c0f58a2903ca1ff48d981b10592289c2148a2f0afe0c2c20d878d18f902d60ff8c4903d607940f681e7016a05f44d280db0166287c1228a23068627f48af417d816a07fc04180071892079c18482bf01b60374059805b0bba048c2e7817d035a15e41df87110e660ecc3cbcb27048a2c4a0bec1ff057e02cc1848059029240d41cb817d099e06c2399cbc304ae30aa388cb2d048a2c5a2e7cb15048a2ca215fc1e703da02d40fe834306a227ac1a4917503ce07b462489df048a276c4ee8391071a03ac0a480fd100227944eb866f1f7207e415ec8390f2e0afa0fec5bb0b6e0e441c681ed03ce06ac0d880eb01f603f42be857f13ba27944f189eb0cde3ee441c87970fd20afc26381f90766275c02f89e0816b07ac0f681e7016a26944ec834d057902d60ff80db016a047e1a6825e816b07fc05a80dd0106001c0f581e7143a016402d811f024715f40d6844901fa3faa08fc1e716062c1c0f58a1d03fe020c035800718920b345828711023e173c0968b0b07aa0f2462d411f83ce2bc458381e9024600040fe811f0e661d0c0b8841b18611c465da8c1b086a3ffc60a45cf9766301c21a8fff180907f60f381eb143a07f400d801f15fe03ec5d741238f7200ec0918c4307ae2f12091c1eb03d2079c38887150e621d14091817109b2106c1ea8c6e83ff31240f382cd146e43dc61e804d00b2016c2e7814901f603f48c3806b03fe2c0c5848af3077e2c141d98bc317c23014615801b21dd2bce25487fd074203920ffc1e71812095c5d58bb303fe2bcc0fd90ee83ff07fc8774c0983d207b40f38c0917aa30040199171023d461e0f390f7146e30f402685cf22ee016407d800d116e309c45845cf8b9e30f28bcc8bb001945de459800c8b9f06ac0d683a10b9e039261eca37187a45d60d68579146530f60f681e721ee276451b830918920b34012814901f603f48ba8f9b13b609144ef83430bba06c461e857d13c545d60f381ed13ba27640f581e913ae07e46048bd5180201ec01990ef234245c63998f630e8602a4122816e987b)))) (q (q (q (ReplayFast.packedGroup 6 0x79c020804f137646f402c8fd314ea2a2c2f78125150a06f48a782a914f229dc0ba817d8ef22054326417587260e44114822b04ce095c5d541258bde07b40f381e9137616fc2dd839307220494548837502ea03643738a790c4e0a8c141417586ea0c2440d881d0f3e1dfc1f682290792081c543812d0d0e0baa092c5ef00a1013e01f8309016a31241c98391070a16c40f481ed00820dcc09481e306fe076c0ff85c70b8a169c1de802502ea013c0be89c51392275402f89bd0306014409282a505062d1431382070d9e08a43bf884c80a316fc1c983850b6218a432583ad0d9d013e01f812906e6076c0f185c5077a009489385a707b6171c18481ff06fe02d462481e903da013c02c8fd301ca401c09282a30c82068c0288ab9155200341228181159901461e4805083472ab455d800d048a0604568405183d22f8c63a80510c522b02027c3dd02ea00fc094837303c617141de8025224e169c1ed80b503d207b44e689c9079231cc0328be3016a31240f481ed1f3608cc02789c082eb00fc094837303c617141de8025224e169c1ed859d061207fc0ed837f016a31240f481ed02ea016402f8f9b139a27244ea89cf138a270400683c90c5e06040428c7518de270c320841b048a271c30a89be82eb17a401f812906e6076c0f185c5077a009489385a707b6171c18481ff016a31240f481ed02ea05f44e28f650819060e184903482fb016c072900705462a940068ab7048a06045644175a24e00fc094837303c6169c1ed85c7016a31240f481ed02ea26f454d8a9901ca0f241518be300a22a4a0bac5e9007e04a41b981db03c617141de80250b8e0c240ff80b5189207a40f685ef0be204947e982ff13a504964e880e5200e00341518ab103022afc1228ad4824717a42f88a8d0a6244a207bc5e90be22a34342910280a309841338215187d013e1338c3e807f312405a803f03d207ac0f38a01224e284c027837310de07b44d1800d00a2281415480e5037a3fcc2e384a914220f5450681e1141e0f24042818318de106c50a405183d607a405a886f03ce2804624803f224e284c027800d03da268c02884ad01ca0e841518a07048a282c0c08f6680a307ac0f480b510de079c5008c49007e449c509804f001a07b44d18067055a3e6c503824514163e342e380e4809f07a40f581ed134616fc2dd8041009e01447e98a03141a285c2f780f7140a14ec12b8bcb0bc6181a07bcfd3142e17bc15481bd1422403c1e4881b0f3e0fb201fc1e903d602d443781ed1346079c5008c490082027405b80b90162281c5088123021e04bc0e88fe1001a284c007804f00a2280c50683d50792305c5e28bf9185a01ec12b8a05188606a438a8713069e0d1c39686f31432282407b820b007e20cc7dc412383d207ac05a81ed1346079c50080b706e604940588122824b07a40f580b5024a281418283071412309c5014125824a0e7c15e412583d207ac05a81e714020dcc0f689a3016202dc091c86f206a013c00640b5816a0dcc091834903ca0c14164812501b605f40ba84c5055231243fd81fd03d6408c263417d83c2170c0d84125989202d43fd83730692079418282c903fa07ac0f681250fb6018415082be824b0d241829022824707f42db839307220e340f581ed0082048c0d18207034a0d44123817d048e069c0d28343073e02d41b980b7206a04bc0e88124848f069c0d283430346048c0fe80b5189207ac0f68213057e02c402784c6834f06941a883430742048c0d1820703fa02d41b98c4903d607b40d38f9b057e039402785c7098e06ae0ba81e0834f07f42db839307220e340f581ed0082173c0bec9ad1352269c0be89b8834b048c0d181fd016a0dcc62481eb03ca14f40d58175034e449c12382c90bba0692123c373074e0c1c16d83ee834f07f40d580b50a7a46d409181a306e631240f281d903a2069c185830705ba3e8c79e8247016e0184874857f0d71091e0d581750a7a46d40f581ed057e02e425b41a7859208b413a9034834707f405a8373048e069c0d181ab03a20b8a0d1c1a7048e048c0fe80b506e631240f581ed06860b8c09781d1024a213c15f80bd227a45140064125824607f405a8c4903d602dc05c80b1098e0024013804f201a01442bc857d07aa049489e8429034504960f58125096a294a0d3c12303fa31240f581ed034e0e841a18351168a0afc2e7cfd301ca12a431141a7816a449c123812303fa0dcc62481eb03ca46d429e81ab059205d42e781a5834a069c15182a100c1177605a91b50b9d091e09181fd016a312416683a7073e0c2c18391b5048e449c57685cfa28243a2123c1ab0a7a074412341ab83560094885453d82ee457a123d1b5048e02dc05c80b1096f07ac25b84c7834a069e0d3800c896f07ac013802521d201448a48579085212dc39984b514ce29a41d98a6c896f293c5218a4914a229145238a4b083619b41d98ef8896b07ac399824514ae29541d98a5a848f07ac0f689ad134e26a44d7806103f2091c0078c21180200e43dc43ef83c6170c2e390e901ca018215fc9ab135209144d7412383fa02d41b981e5069a0af43ed81e5016a0dcc0fe834d057a46d40f581ed05920aa44db85b7071a009487481ab0afe05844dc86c110661fbc09142bd874e097a113c2290efe20b20fec0b503fa05e40ba83730612) (ReplayFast.packedGroup 6 0x1fe43da85f50cc60ee238fcbcf2182080c16e8bb08e2b10d41db87b10f661edc3fc8f130f0a3d1438a8c25186e30d45ad8f9d049d1c5600383a907460eac1ce81f30a72080c62a82b50576442c5fa4711881e00cc5f3840f006600e45ec802d171a2eb45eb83a317da03e45e8802514f61e8a373c02d00662e32326c64d13511a560fa81ef03e22c1453b808f13b1154e20781ef03e609345238b050aa61e1a326c1f103e628140478a468c9709ac320cf4b049d170e21a8f328b13103c01c803b1881157e01981b72129045e20781ef03e6045c08d8a268aa7044437d453d804a3e02125c257049514ee3ea8b5a887707bc0f8843a896f0244555443b8aa602140c4440f826e300a1fac3a9075608ea165c137075207bc1d181f30596300c6338c2917ee0aec3e4426d89a212e20d3c06f207504fe01e86f9071d04de5e085c3013e0e8c1ce8137064e07bc0f8853a826f2f7425b82830b86043c1d481f503de07940f883a307560e740f986e704fa08e409b8b8718762e74612821f019e27c44de89a713ae27bc4f6855f067205942c4828b04da1d240e5813f20a904de1d583a9096e1b9c11c839d04fa1a540d3864b22fa0a0c2e1809f063607d40f9840f18462e5c09b8267019e30bc4f789ab009219341fa89fa881f07d40f781f104ae09343c387810e2e1d7c2078b9b04ce27cc57e8a9f011e416a207c2570b9607d40f785db03e6033c320843b200627644d489ed014e099c218853d188a012423f83f5081d1b9e25b864b22fa170c04f831b03ee312c6148b9f04ae09343c0875f20063dc463244b78d2a069c32582830b9607d40f785db03e604c40138fe30266018423f84d91f362f7462e84b70b691a563258c60834f174c2ed864b08920a0c2e1809f03ea07bc0f883a3073a312c1938c6118b230a45ee81890fa210d412b8007034e2e7a342cbfb03262f1a09bc45104ce3d3c09b878285b7193416d8c448c9b087c1118c348c97170c04f81ef03e20e8c1ce83270b7e0622320c0cf04ae27ca311c0230405170e29a81ef03e6188c2a98c610b862f7409984d916721cbc62e462387460e741938c1118960ea40f781f103e62f042a882830c4616ec5fb8193026612cc61482c104ae2a8450280f31555188e6308bc103de07c42ed85d318b211242eec435154e095c61445cf87460e742a8809f064e16fc8bf45c3810245fa207c1f503e227d456e89ff011a2d821c6c5d703ea176c0f9838d081d16fe1d1839d010a0c9a2ddc1f103e6134453945b787ea3dd22d8c4d9106115f663f8bfd167a31b225bc1f503de12dc2be85b10126276405389f28b6307d40f781f11382029c4dd457d83de07c404880a3011e29da25bc53d011e12da29ec1f503e227e404989c88a7702040c444d58b96176c23f81ef07da26d45b78113167d134e27f82e487db134c63883ed18ed134e228845718f504de01e81ef03e63c543b683d11e1a136409b44b783de07c455c80a1150912d63dd90e287df07bc8c58b2287db113c22a8be487ab3cbc12543bd8472181a1d6c2670f110e4e01b8f6a87230aec1128a38871b0184119840c870b3c5c261876885d7008c0fa81f320ca00141ee875f1fba01a216ec2b50f450b6e112822318450afe04f83a3073a0c9a141c3ab0746097a139c189064d091e00e9064845307d40f980628417099c1c741fd804200745d841db961a0c9a0dec5350636027a0d3c1f503e62ad20d2c4d309aa0eba0d1c57f036505060a0821906ee0b220c1c3df1f7d05d621a8f2482b714a425c4141842e0a8410c412d8a56056a092c2ad01d103de6c68d91089e362a05fc1e702260bd43d28140817b147c2bb83ae816b0dcc09a81dc816704d40ef40558a32011c2f8872901ad014e24e84490af6187a027c41b0ab61e9c026c7f10a7d00fe01f830901660dcc09482e3007e02cc094830903da07a41c883930b7602d4103837305ce19c402681ff001a081c01f80b302520dcc027809d061202d42df8393070a16c40f481ed017a02fc04080b1138240d44e4838303be273402f85a9138a27541e4862f08be09cc3ca87e4809b0104012805300aa013414289bd138a274c2f882270d2d02ce02780b503d207b40f389bb0d2a224407b80b30019048e1e483ec81ef07a405a81e7007e07b44dd805914ea013c44891bd0d2a31242df85bb07260e442d8804114f203dc3f0812302ea19c40c18215025a04920c1c891013a0fb43e5877f045209a422f812483030f2422f417583ce07a405a804f0d2a07b44dd8891024a03dc3f08847016a07a40f38a79007e07b44dd805914ea013c8de809d189216fc2dd839307220e142d88041042a06044148697151a05d43e5877f045209a4368845f15221a0c096417587da05d41e48685150d06063bd87c704520fb40ba826907921b445438687152103de0f381e9016a010401f804f0d2a46f40f689bb00b229d42df85bb07221c043e28181150a085407b8175152219c43418a8d0be21a5a0c0c1e903ce22440f690d1137503de3e28701016a07a40f38a79007e07b44dd805914ea013c8de809d061216fc2dd8391070a16c402082150c5e05d433886d110921f8c22f83c9150e03dc3428697151905d609683ed0bd217c45468531216d04b61e48a87025a0ba2092d0d11509013e01f80b5189216fc1c981e903da)) (q (ReplayFast.packedGroup 6 0x842dd83a90bae01a42e58507073a0b9c165409980420424004904503e600840fa8fe3075204241d5824307460e74193809f005204dc03482e7013104261d1839d04260e7409b806907520b9c0f9802103ea3f8c1d585bb037a090c04cc21702de042425980988213042408841bd8042412c25985b682130424207416f85b62e945cb82211735044620781ef03e628ea084c109023a04647b44109881e07bc0f98a4102262be2055cf65004102661d483ab04860e8c16181f103e62e7c6148c6518ce0e445fb406980d2179c010409790ba082442c40698b9e04dc1d4839d0bb20b8c01080ab01320f141e1843107ba01a427d810880d30e8c1ce8327013e14d48c080690b121bf43e087d5012e13641e78c511e6631c204bc13707520e7417185cb03ea07bc2ed83ab1ec209fc23e80c9012d02661d1839d064e027c09b83a90bb20b8c2e581f503de176c1d584b31ec209fc084847d01920262084c0210bae0ea4346904b0d5502ae00485e0813304dc1d4839d05c612cc04bcbdd07da172c2ed8483081e07cc1f784d5023a04545324069804201a400d801f0b762ec2034c02107520e8c1d5839d177200642dd8bf080430a0c21d802101320a0c08883a3073a0c9c1eb8425013d008614181110042157c04c83810986316421883dd0802107c8324021812e0a0c04c8381098631640108bcd17d200740b7819317fe01a4055802507ba08a2055c40f18b22dd40884069898631642078097050602641c0802117d200cc5e6801d0de63d8c0db85d70bb6105c5d280cf0155008620780970506044404c8381098631642188b7b00420f74034822917162e3400e816f22460a0c04c838100420f740348229083e103c62c81110862130c5bd81f103e62e2c00e84b680d3103c04b8c59022210c42618b7b050602641c081f103e6003c0348b8b083e2e34837816f097e064c5c78109172e0ad458f8b9c80d3003c01083dd081e025c04c81f503e601a4012821b07ea0f5c1ec844b09b206f40e1cf371f6e35d20dec1110506109404c838118b210c45e88bd7071a1d9c3da90892049008662c840f012e0a0c08880990702130c21881c3037a003c0128b53076e00845d68bd10f66064c389809b04ae2f6a0e1c40f18b2044421884c316f60a0c04c83811716107c12341bd881e025c141811101320e0462c8431075607cc576821b037a07f45a983b717a21edc7a2838d004106f60f983ab0506044404c838115da086c62c8431081e06f40008033076e1edc7a28bd705ba080a0dec1110986316421881bd20c9025e62c828302222edc00e840f01320e045e98033170a130c21881f503de07940f881f30dfa1bec3db8767012e2e4c15f806900c6086c0128c0b17de436c812820305d6144c2608333056e03cc8e182591402268c0e281c309321eaa15fcc59050604445db801d081e02641c08bd30066130c34c409789863164207828301320e045e9803302222edc00e86f31ec61c4c5c2843103ca1ba4067809706720afc832906f07ba0f941f38565033a3d7c3d381c501573e5405542bf8132316420781110862130c5bd8c1f05060e045e98bb7019e07d40f9813d109e3dc204cc553057e130c6178c5902222f1c00e843103ea07cc2be821b013216246209065043e16fa04cc40f022215f410d8c59178e00742188c5104ae174c5d0802d210e419438980988ba707dc7b891888b7f44845d0457d98b22f1c00e840f022210c40fa81f318a214e412b87670e961c5c79183dd01362e8403180250d09154e26185528abf06f462c455398b206f4207803b18b20444218906f097e439414142bf898631640888431081e306401d8bb7057e00745958c1e857f178c15f800b0bc10afe14182bf085e154414142bf82220a0c21282be8987130c5db80711819130e03d806f177d107e373840e871b43045f6402198b20444218840f17e22f5c605802116a50a0e08885db0ba611220b7c40f00661bdc3a2816e8223316408881bd803a2f0208bc21b0a7104460888551013e16fc21641119782045c8be840f07460e74141838d0aa606f408886fd0faa130c6068c1d083e3cca261d17d081e0a0c1c68553037a044483890aa871b0e3434a41bd83e207cc50781f503e6291c04689b082df06dc0b781bd0abd12de8388106871b07d40f781f1071a2a0c04689e2871b07d40f781f1012602444dd411785062f040378117071a12dc21a85dd18aa2cf45f944b78bae174c26b806f03ea07c45fe8c7f0afa064c26184b71395177657787d502c20e8c1ce841f0b850e365b1811717822bbc3db806f097e0e348128553886a31821c6d06f086a30ca08bc283071a045c5e0831b013e14d4207803b000610d42a98c511e4a12fc62a84b90cc213ec62b4553863607bc0f885dc871b07d4141840f03e6314c5e48c3304ae1a54088864c822f0a0c20780390006045c5de8c39086a154c12b8c22822f07d4388816103de0e8c1ce838d01860314130844b022e10d45df8f53083f14d4109c327013d045e130840f005a000c0fa81ef03e6045c7a88b9d184a107c3e687af21b60f74034821316420444531438d8506103c0168003071a2e2c5ce8b97086a095c2a9438d800e1c44001816103ea07cc0308063043608cc1ee838d00ba0eac00383a907460e7438a8bcf17722f3438f87610ece) (ReplayFast.packedGroup 6 0x168c20a88ed1162236c1b08113008a2154073809d0196073c13f875b0c4e212c36847fd882e07c4841868e8ff7105c0f881f31f8a1fea3a2c041062a0c5c43980090bbe0c2c291852d0a521a8409a873311b60f641e1874507c20f8c71747fb90e6235c20b81f103e6169c2cf88ed02621ca4471867f1c551fde251849f0fdf21543f4c04511b51f9e2ef86208fcb07e412f88f28fb707dc3ed47e183ee1f443edcce7194e088465447d183ee1f1a3e5c2251c251f264af84ad10c91f1e55e821f044a3a623e1c04710fd1eee6e582231ba11ee621885df04a218923d3c22119891e8e02288548f3f33841ef8ce28f2f088466783df19a11e561108ca08eef1ddc65f478d8086012443047898b421ad23bbc1f70eed1de66708ce307be339a1f4d13f07c60fa47674777999a0884673477182c637ea3b4c8d303f223ba3a5c8d7009224e23a2c7230e660124671473391ae0464471472d91f20f2447e47298e52250408988c48e53045408c88b88e4738b471983e9195d1c7e44f88a70792228a38cc0f301de229238ac0bb1e151c4e439820910ed15ee2bd84a50a5a07c418a830b062e0e9c1cc90df0daa1a3c30885010b3e168c31d841504fe01840658ff28cc707dc18386628e230abc20b81f70a4a0c4c0f8865504751c1e0fb8f4c8deb072c38386cc8dd31b9414d87a08dcf163c2ca899081f703ec1604195a26a06541ed80ad1d6e01fc73a8ee30dce00f42c28d408dcf002c13082690196449477a4195815a3adc03f81f70016165c2d185a1018a032c1518261032a00e473a86bd06360dac127827f0f0618ec3b690c70c9e3bc20cac4f91c5502b60fb80ad0b2e1684373819505011b9e6d280ad0b42190c75b82671222115477a40ad9d6e02b41ed8db504ce00d473f807f0b0a3522056c6e7015a07dc14085970b42065631d82a504fa0dac35e40ad83ee1b9c14086271b4a12f42288261007a160475b807f03ee14d42cd859d1ea6108c4c085bf11820d643e787d50dbe1b44174871b0eda1bfc426893d015a0e3c0ca90388dcf3adc374826704d21b9a374c91108a2113c373cdc30c861a662d090828d2b132c25c46858612198e1ba82e48c9b147c27690d28bef0a8413e45dd8d5a18722edc5271f11175e90086b48ba7105c1ec83d70b3e173e23281f08b9707dc0058133027216fc18480cb05ca20646e145bf83ee04cc85381388b7712e42cb84ba8b6f13d47c583da8b13087c00a813e8b0b095c00d91f48aff03f425c40f581ea03cc437457d933a261433689328ae3177c25284a70c05055e0048157020d15b60fb8dcb1b9e327c6e883e90446236a208c4110abe15c46608cc307be15b22b8c1f70abe088c72c83e90adb25942f689628abf239c47485eb11b5154e0048063111621fc43985f1198e011c42744d5854e3e12262c97d0792259205ac0b503c1130e15d8d1089830a9c1a044b79bd20aec7774417882e15dc2b884ba882f105c23b85750bbe10ee21d8624896b122c20d845c88ef150c25d447383ee0a7c13f43418682097a21dc34107dd08fe56d823e883f25d445f890f22f6027405080e510c5105e2a186ba881f028444b4407914a0ecc450440191f6024c4b643ff811a023c47b43f5868e0af615e8f6e87df177c30e82ab04bd013e2c2848b009d0fb618882c287cf0db47c943e5801207dc2e685c522c623ec1f685230a42149427884ef12020f5c47a887505d20f9c47983e5056e018c156823b07320c340f1815511e222cc33680f30226371a1f6c5df0012458c8c981f711fa0f6429683ff0a5e240411e887511a20fbc1fa90ed0d1a23cc1f68679023217b47188cb72336382a1fac3d90a5e21d4296890106060ffc1ed916311f614242ea81f7060a0fd4087813306e60b94338840110ae010c0a2873f105646dc8348902880302e407143f583ee0ba417183750d110fbe0fb823d11a221d448088fb001223c4085866d01e60e946e982251bf10fb629788750a5a240447e90ed0d1a23cc33c81191c710f9e23b846703e2177c0049163232623ec23c86eb03ee07d4291852509e213bc47a890110ea0ba447983e5056e018c15680b90892197c45988f711fe044c1d985eb1c5d0f960fb823d11a217c40248ce6807f17a40fb803f173230841118b94878b0c042f68696876f0a7406b40298052134401043af87b646942cc81f0815704cc09c852b015508460e88132824f00e41088771024d0eae0a48132875315fc1a881ae874b32fc1d1cceb0576328a1cec49d08060f02126c6f50499008601084b887233d1c1c7438d893e12ac8c640218042423a1c0c02109890c96010904e834b00840d240bd804202f2175c02121d50b86010881e85bf008486c42dd804227f216dc021220d05060108140859700843ed42c980422da215fc0210e450ade010916e856b008489642838042445a12cc021080d091e01083a48487008483342298042402a109c021064907f60108ffc83eb00847cb41f380423e9a0f8c021075d07be01082c883cb00841ed8599234a12e441f8718838b14a417f86ab05be04d20dec2e1042e1a342fb8183862a14a4355416f803a060a09bc08308e5044601b84b4821300842b684fb234a41fc1ed40ab8612057a04fc3f71fcd02663698642804300840f781f1161a002c055406989f6425a010c099026e))) (q (q (ReplayFast.packedGroup 6 0x2204427804710fe10542fd88890d3a3c2c38985008d3b07dc00583a70732031c062827f0b5218ea280c1f71e1618fc399862d014a364208cc437082e20ac0f887d100820b640fb830b062e010c3c6885d10ca105434e85fb10d204642d085a30d3e18ec436813110a63c2c31481130e66082470a41198086217409a8867023238ac33f908310d9105635184150a020f6a415c52302b51f461d384370082039c3e886450d3e4594322869f03ee002c1d383990196207e13f90830c750cde195833712b51f4616c81f70fa21f1a40cc84b0eb645ea3e8c3a7086e010407381f700160c5c1cc87d1111220a440c80ca8fa31a741d384370082039c18583170fa2002c40f80cb1053168c8b2481f83ee0e9c1cc88198c9e09fa40ac63504fd1f464a2869f026a262c08c8e2b0cfe420c4cd469f83ee002c1d383990b42168c31d827f019510de34f8317062a1e7c16c80090bbe002c1888437124e1f441eb8923102a12bc254892f0c0e10ac1e089250bde33bc67a8cf9076641d420d8929096624b240ac31706220c543cf84370fa20c2c49082d903ee0e9c1cc87f704fe1ea43bb47d1862e0c4418a879f086e21e418589210baa122416c81f7074e0e6425684ab10b624bc14c87f704fe1f4431d85e90d461a0409a892b02321f6a3fbc85b124e07dc0058907018e08240528c8e8fa307dc1d383991e1609fc04e862715e91e7e0048061095a019a34fc2d90d3e1e7c3e8869d0fee087c3fece750ff7198473947f783ee2df23e8c5d5071a1a8a3cfc69f062e0c5416c85d50f521e7c35147a98bbe1954303479f8f521e7c3c647a990fe011c427879f895e463234fc2d90d3e1f42399c87700862162368cea5044a397a34fc317062a0b641d3839903ee09fc185853708ba002c34f83dd095a12941fc80c708561b448a887c88da307dc02188810af621da34fc5df03ee002c30383d7095e129c3c680c70856220443b884f0af7029407b453790f61d2c02184ad10b9117638982090092010c48684ad10b110de2e382d903ee0e64666845d0eee1a7436e8537041210da22ec30b08ba17542bd8f610d4515ee2ea85c700160c2c18b83990d3a1954288903f1e1612b40629097016511761d2857b0d3e10de16c81f7074e0e6422e8777123e10dc13f469f86220c5c00485d50b8e0c2c1cf83990d021a8c36e90790a22141c785813103a2442a2bdc1f7199a17542e382d90732098410485370d021a8c28886dc8a6f0c2c22e894a8a23195431f445d85b21ddc16c81f706160e9c1cc843704fe33a422e8911127a0824666445d8c5e18a432c8918886f195431d42d9882e00240fb831506220c2c18b83a70732235416c857b0f3e1a8c34f88df0a22171c21b845d056e09fc36e88d311da18bc6744511862a1a7c46f857b0f3e1a8c16c831710e607ac18888d50616235c20b800b05de0e9c0f885810da217ec47386e5091e1fdc09a88e30e66144471581450cfe1cdc39d88ed0ea61ea42cd85a9085e23944588e230a6e0d7c0e547f791ce237c43988d70b42168c476863b026222c431481131c4d1b462c0887311ae002403388db074a1b4428d80eb0b42168c0a388ed11621e8c39b8361022603943a9809d039d1a7e3cf857b062a177c18583170d3e1fea3cfc2d9062a002418583170a4614b403386d08d3f175424f84a10c0e1a8a2bdc315062e0c2c1cf83a70d3e15ec3fd84a1093a097c3f3457b8d3e0c5420b8009062e1fdc3cf8067095a07c436a869f082e1fdc18b8009062a1e7c03384ad03e2237c34e88730616235c0fb800b0d1e140c2d18597116210bc47281131c46106c46e857b0d691e7e3fb869f0d3a0b6418a841706160c5c368879f09ee07c23cfcce70012177c25484ad0f3d1fde18a869f0d3a0b6420b80090bbe0c2c18b83a70732018467386d10d021ff43d185a303e2129c255879f87820f5c3cf88da8f472154004806111be21cc46b800b026222c406281130e8b028c64546d190e604d43998caa85b30c5418b887303d60c4446a830b11ae0bbc1cf83a707321b443fb88df0e8a19c434e87a3095a1294255885511ba239c14e86e50ffa1a0447187330a22205446c835506560b6240ac3270d66058402788e48ffb239c42a88df03ee002c476863b0c5209fc46980c7014a36823d1c8730fee00242ef83d711b6011442a84a907820fa23a2c315062e21cc36887f70e8a0c4446a830b0bbe07dc1d383990d46117413f87fd0c0e236c25787a28ffb237c00584ad094a0fe4063842b22a1117621b85e90b8e21cc0f588d7073e0e6431390790caa18fc28388e7207e3c2c09886e5095a074442a8327053a45b446c881701d910de2f488df0b8e122443981eb11ae0e6409a88e30e66162c2888e2b0cfe23b436e86270caa18fc473903f1e161b9425684a5013a215446e829d22da204440d87dd0e4e1c1422e843701a91b463a28315062e21cc18588d7082e07c436887fd026a238c3998e2b0cfe420c47647fd8e8a1b443518315062e0c2c3fd88df082e07c42c0887311ae0e9c1cc85a30b4204c445888ed02260d7c3fe88db0bf6239c31d86291c4d1ff645880410bbe07dc00583dd008a181c42a8413013a032c0e7827f0eb6189c4258b488da30c5c18583150e8a1fec20b81f10b02010443988d703ee002c1d383990ce21a743fe85010d02) (ReplayFast.packedGroup 6 0x26042a7817f03fa07c44578969091215ac28683c914e33c6c38446f58dce0d9c37a47b98f72243a3e8c7d10ba31744317862d133529be4bb88c1130214342de4a6d8bbe10ee21d86b694d7195453547b98f7223ba535c41703ee26d48c6827d0b3229a623481f094cf0a4c5154a658dca1b8c4cb4a63801612148c7828694bf0de41b586b694b716741b6818503c1295e2d08d1c94ab1aec2cd86b688bf0f2422f4a5386d20b9251fc1190fb51eee0bf8f7e8f2b1e5451f87ba94a302846de49b3836a1364394811d10f526ae45788971056228a4d2c5951ae515be2b7859703e11ffe3ff89b3134a029c4d54a2d809228b46778221199d152e506854b03e126ee4dd84b8949f00947d44a4d8aa2109a525c45520e627c224ac5e7088643cc24a8fcb219e127c0d2412d861e04b2523c03d148d29261339039006a3d521c4c2a106e20e22523d1151e1e276a522c149146d290e0628a8f018d290600a9032947f087c1128dd8947b211c3f684e68e6f1fac39b4a3b8792028c6da472387921c8a51cc219047528de0038062946b02dc8a54a33857638a21f6c34b07d928c649a8927116e20ac48349ad8ed207e4459890511f220ae1b189ac8337066c04b882b0d5524a604b90b881e303bc07889288f4704ec3f787a2945f0abc11d46a5812e1a92516ccc11cf2088c72c4795994a1e5464f4a2b8dbe3de2289c5130a3628fa514c3df1959289e10f822119bd2896134826f1abd288e51086d119ad288610f822119f527464e884e2943f1b7c1ad8b5d21f128760248146847f0d9c366419f847e067a50dc42b0a9a0c5250cc5210a463ed250bc4f7231a129c0f84693840e17a434982210d4608f45ac443d887a07c2509d1130bc2284c7b04a1587be4012509c5e3058a056c8944a118bca00a2507c083057d283625e84bb141713d426681f0941345cc0f74a07893e12b406249c987be272439c4a058e6a0482501c9c9079d28062768151026927fe0a481308b9f1f0c7478343036511d623a85ce8177128c05d49fda31a190c1528b4493f719846754437804610da4fcc41301ce27de254862093eb0b5c09349f380fe01ec5af49f180f244aa4f7c1b509b204e24f6c4fb03c916e619585b90f360c824f5c29306660e5216ec33f05b927a6356868893cb166424e81f093c714b435349e18b3e0c924efc5291f41277621a8b708f3333cc3308cf08e4b0e5c1d0827c8997132c39240bb81761e624edc2692175276622a84351f5d275e18282e513ab0e5c161404b809608324e9c3e314e2400a4e8c7ed108d103627f913280c300940a4806700c212b420649cf9512042a4e6c3490585272e0c487f70319272626c90990771271e29a908a938b0e841d382c28c47088431141bd89fe06f488049c389fa07924e0c4d1230526fe26890aa937b42d408349bb9502041a4dcc525020d012e052804a83cb079425e47e587b646940f946b986f61f922b9c3a9035e15cc35c48338b1a20ca3a2c58d0e8926de157830703dd26d6369863c936312644144181891a0602113c5ed044e0f124d7d00f008e17bc57449ad8b2a029c3178d7293530c4c11c448f891e424222fc48f0c5a03647ab845e8b0f161c1b086772191067e2b5833d033d269e1af8593039d268e1fb83d6930b166424149798c3a3ef4310492f899a12ea481c4990a36011417d80ef1fb50ede8b68b7f076d229634d81f090730d640e648338cea1b32414c0a1051e035a40fc11305ea051240ec1e70922028c2c98fce862f0c5c298815c8fef0db40f147e58b52077a3e1c9f71f5115d62ba84a503e11e3625491ac8eff14c418b86a68e8b19fc3664493892619220c0c58b0301126e3409048876f126c1db47138a4a07c236dc4f709791a8619f869f86d607ba34cc64f0c7504962518124886f005c00e8c8285b3178c7b64097812e44d416c43158a5a0c2e24f81f085b3025c16c84170bbe0c5418b882b03e2128c24f84a10f3e181c0bec77702331e343e1884e812f0b6408c80970eee025c21b841700120c541858317074e0184033852d21be07c40be865f0db613dc347417d874e05f407245019d360884776417d874e0e640fb817d04fe002c34f80cb0b521a3a0bec6db0c75025e21b8009062a0c5c1d3809702fa17ec188c06701d108ae2808caa82fb10dc1858311062a0b6408c86a10e26105c0f885e905de0e7c1d3839902fa1a6431d417d83ee09fc34e87450412246414d848f0efe05f4115477f8412241c12f87688e8b24844a289090536036440e877f0fca08aa389c097086e105c35081f10232002418a8317074e0e6438980670bf61d1434f80e48fa324444bd862b13011dee005842f22a225e23a2c41703e207dc40f841703e220a4005817a898f002400584c68e2707dc6664097823200240fb8315062e01846668437082e1a840f8800b012e20a4062450185ae33b204bc2d906163c2c04b830b05b23c2c34e8317062a10540048061086e105c35081f10bd2046418882ef073e0e9c28085fb0e2624240528c908e270a643fb8209074a2434075851b028e1cf43bd825f0ed208aa280c69d0c7e140448c820912891a7649e82091221140628089090c5a33a2280c20919d218a448f85a10b5204d4394874511691056389887a823310dc16c8417062a0c2c18b8041105607c43e8811910f6)) (q (ReplayFast.packedGroup 6 0x7dc529403f897205a446788c50b1a00fc2a786890ce212f429486df07da22dc20b80090bbe002c358859913ca45e418a81f1117e0f041ad832b0942128c40986cd1192214c0758845109a0a740f68f5f20623fe417d889101fa21c20b4c03f0d12025c347841702d20dc40ff81330a6212f42cc89e5062a07c425084b9026614c404b85df0d56170430383ab05423e120b4c03f0d12153c04b868f082e002c0b4839707420d140ff86bd0266166429882ff062a07c41ec84a314d607220b4c6e7007e153c34480970d1e19c4005825d02d20bac3588369064e07fc0f781610312043c09981910dea265448f88ed06c60ab40e580c30eaa0a1c3f884190a7e15648dd898685d71a242a7803f04ba105c00586bd0b320c541ec815b03e2128c0e4c0c322660a1a0b4c03f0a9e1a2404b868f082e07dc0b4810f05c60da435e859903921284452819a839300fc34484170d1e07dc04b8169021e0b8c1b486bd0b320c5410d854f04ba177c30383bb0d12105c35e8599062a0f6418e4169807e002c0c886890a9e09740b480c3094602741f680970d1e19c420b82eb03921af42cc831da26611f20e4c6e703ce0da419381ef02c20aa437a81c9126a247c4cd89050eb60be41b186e513d50bae251819b05621a6c0f781f106d2166435e425d936a193c0cd4191807e1a2420b83d90b6e0c520b4c6890a9e00fc0b4821b012e105c2ef800b050e06442168a63143617540cec6070d55064637381e7007e1a242a783ed0d1e19c421286bd06d20c9c0b086f5126a247c4cd82f906c61b940e5875b13d6186c48241698942066c2fd83d90c22298a01fc6890a9e025c347867100160f6c01f86bd085e0d141b4832703fe058408781690c86032c0c886f522a226020c8c00b0196190c21783db22a223020b4c1f700160e0417580c5231a0a02028c21f1b2100fe344854f07da1a3c338800903ee002c358803f06a60e5c1cd83710c86032c0289179118a233c46088b7116a1634366862f1092205c0b488b1051a287c6248beb04ce311a0b4c09703ee08ec2f485fd01b22322028c643012e07dc37380511f0a08ec02085e90c0217f43e8819d047e211c42487c5102e0644488895f12f6125c0b4419183222454486850d091a048a0cec6e71322260448f89691336029c22f40518dce079c32183ed00a225744c0893511da247c14680a717be43e43a9883902c2058c8d988ae80a3079c36f823f108201440c8890711a6097414d82931232184c4774191814e18bc6d0405192a2249c46f8911051a43e201fc54f0d621a241f680970d1e19c40fb81ff021e064401f81e70dce01440ce86df06ce08fc42588410eb6073c04e89fd050226ac518835103de0a2412e882b12a243e446f425d921643e4469419d8ce2002c4ae8981126a22bc476835906560d4417c819d0c260bac482891f019626b405382451af906764c081e703ee46344cd86e90ea6073c04e80a70502247a028c03f0a9e1a2404b868f001606744ae8981115e0d440f789b7054e0a848c687d1120a247c06580a700a10676373868f012e07fc087867103ee1bd41b3823f02c2212442588170eb6073c04e8f9b13560d441d481ef136e0eac14482ad0fa208f42f4864710d2028c4bd403f8d12153c1f680970d1e19c4004800b22f223144678891118222dc1ad858d06a21b340f78841007e22c44db82a705420ab48c688b301961f4445a8853014a01461228d96807f0a2436f835b21f207b401f805110a60ac446441918d1e1a2404b81ff0266043c2a786b107da19c4004800b032207a427384090dbe29b42c6819d0a1645e41ad86cd10922104381825d063a0432285c67103ee0d9c11f8163109625443ad882b039e242c04e89fd05010c7629880970d5603fc18e85fb116e22c4464829b21f10676338810f14da1634273813307b61a24347800900161bd48bc832f06b61b3442288491ebe1c0c12e80eb075606742b48565117e3e44461425d918207dc00590f104ba010402d88b110a60314248829913fa0a0406b80a511691026338854f0d621a3c344809703fe043c27381330a62105c4c888cf12ba163c1ac832f02c616bc2d9850b0e92261c07586ab21e2102426b45af8d6225740b183590d1e1a2404b81ff021e26442c781cb0eae1fb433884e289cf16bc4c888cf12ba26044b4858f06b2058c1e4850d0396139c3f687568b5f16bc53689a1129a28f445e4a6d918a254c51ec1630de92686004800b0a1a26848bc88c106b60f2451e86cc9343143437a823f02c6211c4a887ed0792139a2a7c689012e1a3c33884170d6e1ad41b481ff021e04cc2988a6d13ca26840bf854f0b5e29c45378967131e23344bf850d079228f411f4a719122229c2d7871f113e08fc2868a3c82ff05fc8b345af8b5616ba537c9a1082e1ad4344868f012e1adc1b481ff026614c453689e50ce215ac2a78a710b5f16bc2c6859114de2582538c6890d6e1ad43478369012e07fc099853114da105c4f2854f0ad60cf40f489a10dbe043c3388a71047e43ec4224a71918a230453888bc8a9f025c0fe854f1fb21aac2ef85fb0c3d268620b86b50d121a3c04b86b706d207fc099853114da279408786711322233c4d089810b1e079c3708a73064e0d0c457856b14e225a4252822894e314341e4848d14e129ce370841713ca) (ReplayFast.packedGroup 6 0x1ab40968953131e0cc4370814d03ee0ba44a08245118a0d640f385df1c5638647018e0d1c420b440b9816102c6229c0c3811b0ea61e841448253043a23f44718f7f047617f430e418783ee0274133891506f2169413e82a312ee028c433411b9c3201ec0fb8e0d007a38ac1748941118a105c6b089a712ee406c08d815b03e505ce29a83591bf60c842ab879d1c461d6c39781c6825b07dc1748941118a044c3bf888481f707dc1748941048a022401f82ed025a1ab407d412d83ee0ba44a0898f025a24ac3358172825b263c46281f705d22504089888512a6002c09689cd1306061c453866902c6393a176c2450112254c462803f0016098c35682ed139a061c3b888a685db263c8a9892a84c707dc17480fb12810916462808912a60d640f3803f07320e9c1cf82ef012e2634122888504c624ac182830d0e52238c14d82ed065a097c47e429b83ee0a3414d8915102a262a176c51d0dc60e5439f814301d60b1a131c245110a025c4c686e3074e0e64462808912a60d6401f81f70656098c17483070ce21b4c471827f122a0a3430b85e90bda17c44c5914312c1098e1228885012e2634044803f12821ca434680fb0d5a454c4c74245812e2634044803f03ee0c2418789410d1a24ac07d86ad131e19ac71481739d3a0b5c77b40fb92a623140fb800b1312063c0b58e511bf60b5c71e4089807e1acc25e403f862a00fc0b980fb0112091409c81f713ae04cc18482e502d2079c37385bf07361dfc35e909709723e1c11482ed075603f411c83651cae38ec131895d02c622ba1b2c1f706ca198474e436583ce098c4ae88af11da058c10f8cb884c719d44ac891b11d224c41348263143d0c560fb803f01f60224122813902660c24172816907361dfc35e90d51cc63e1c11482ed075608e466d821f11da19d447442ed82663e1c25c80090bbe1e44055840505d7111c1e0424583ee0ba411f84b9039214a40ca423f8cea19e44a541c9933e19fc4a3408981f600fc0fb8089047e16fc09c8133122a0c240b486b70d7a254c1b28ead1d2a091413488fd03923b7a11fc99103ee0ba44a08677032226341ec809713c506460fb8e2105ae3a520a6c3d90a5a0baa044d133132203ec01f8089029a3e1c099414d83ee0c52044c3810112264407d81730dce00fc48a814d06ce07dc6c98d8904d22d24425875b039e043c16b82ec829b00fc0b980fb122a105c05380a112ee219c25181f10b321af40c8899103ee08fa044c14d013a05cc4c8836701f61b9c01f81f716e645ec3aa87590eb61e6c381884b0d9e189c1d785bf05d2250433b898d011209fc1b58a5f12a60fb4190832b12550226151829f054a219c47e898b01122d321d7c17313220d9c373809d22f61d6c42586cf0eaa1fc420b800b0196030c48a84a30c5607c44c585990d6a2624308896f0ab6107429f414d829a00fc20b81f700160e0406580c30896128c80d81f1007a00ec2cc8e0d03221af21c0c99101f600fc0fb85bf062b0ba433d8940829b03ec01f8417029a07c418a8f8b12ed0d6e1868a7c862b00fc07d899103ee002c22580cb0b7e08fe17489410cee26340cac0970d4d05364c880090bbe002c50389610236112c06284a9095e0f044b7910d13160ed43148ed48237002c5038961000200242ef81f712ee0f4424e84a30f820f044b780c31e920ed413085bf1c3e417474940fb82e61b9c01f84170012177c0fb8e9f1d6e39d407d81391c561ca40a6811b023a0b3c4428991047e211c3808381062a3b8c1ad807b036e36941d784091dd606540f8845f12ee406c24e802307823b6222fc00b0896113c0628ef5085b12bc31d4409882e002c204901b089610bc21580c50a9a12a40f844099cea006c6a043af83ee3a7c73a841700160f74503883103e2008c00f81951db237bc24a8eea86b700fc1ad43818012177c284852b0a5e14c41ec83c312c226347718ed907be1a5a0a6c03f029a0d6e84b8e50829b00fc0b980fb027238ac0a6894b128226cc0b08353113605944a186b106ca2524771856b09b616f42448f8704510d4e20b90b0829b25044d986b7126e425c25c8e5102c6226c07e83a881f700fc75b81f71d3e05cc174810f0b7e04cc184816905ca1adc35e835301f6058403d835b02c604cc1b28ee30b7e043c73a8eb703ee3a7c373814d047e212c3ad81cf04ce162444b8ced07560ea20a6c1330b7e3adc0fb8e9f123e22bc134826707523bd42e58da5029a11a47c740fb83ee0ba4099830905ca0e5c1a98169021e1b9c0058e510dea072c0c3895d0eaa03ec3cd893506560c821b2c3d90a5e0baa1adc95d121609a413389a48323064409c431d82060b1a17dc1f704bb0dac392832682e700fc46790991186097417d831b118a07dc17488b906c21d14425867f0dbe16346348e2b1d6e1ca4438852b062a3b8c26d9097226612f41148e511dd614d4358848902e61f64466431583ee3a7c20b91a507b607c40ca846b1dd50bee46288cf007e07dc12e82e911720d843a2884d0cfe426446186df0012002c35b91791c561ca4438812d116e0cac1788c691d3e3adc73a90310512094c10e88b31162184c4d4805911920a7442942eb882e0eba12ed0991186233c462858d007e043c2df8139026622d4184852b06ca1a9c46586750a1e274441941c98c2618f20c8d03d02d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251c28781f901c224241bc828104fa16943138635054624f44a2885d0bda028c1db40e1860201042e3800904c20a34176832901c21b741cd915d128a17b41138dbf04ce3b22070c0090db207bc32b80e10c7e127c03242ed851a0d8c18086e303ce122437790310e0620b441483c510ba12bc4a241f983ee0e9c1cf830f1e1607e20fec1f705d207cc13285d502ba0e9c1cf830f1e1607f408e81f99212248412f88f303f239846c382671ccd07f60fb88b9116a1ddc1048e61044a3a9a0e5c0ab02b6171c01f85df001604e41bc81cb08d218d406284a912f107ce46b811d116107a6055819102b6171c01f85df03ee002c0f48a0702720de40e5911308d218d4062860301ba38e43f0823d0abd07a6055819102b600fc0fb81e906f20a0413e91130c720a841518e0b1c2e35ac1328e39044222c446f80a310a907a605581911c5602ac0ad803f0dae1b4c34681ff060e0c24132879f0fc2234c0a690d5144a38720e5c1f70dba09fc0d0868c8273002c06184a3019502ae05584bc81ff143c286896481a7158c2b3896c815700fc35986ad027207dc1ba813306120b9434186d3021e06440ad8089212e44cc88080ab03d2072c44888ad03ce163c45586e30baa171c244800903ee138c3f5882105fa1c2444c8567174603fc06988a103fa12a42b890c2839704cc20b81ca83d3105c28788ab039703f40d640ab821e469424481f3065e07a42c7816306b2072c3ab87ed09c616cc287850d0e92259407580ab080a204a0f4c1e90912232c46686e30a1e15ac8ea858b11821274250849f09460a1c45f88c9117a214c04e85eb011e3f7a0f9c1e9117625644ad858f0dc6143c2b591d4832300fc0fb8671032204e43428132832319c40ad91a5011200fc0fb82e9212e12f425c86b303e6061c26f82ed0322391c45c893702c6226a176c0fd23820e7c84641f38ce219f40f9429b8bbe1274250861c83e707dc174800b117224dc0f9893d0b4a128c484885d018602846b041f391720d640fb829b1ac2029c0f9429b9172163c005809d140e073c49c87570a1a0f243f684e083e7028c484885d06f205ce151827c82b7056c7c3803f082e07ca0adc03f082e0a6c0ad83d907fa1f920adc03f02e60a6c18a8089030e04e419082ed02b6177c14d82d10c0600fc0b98089030e04e471084c5226618cc850432182b60a6c2f4808902e6061c09c803f10f6251c25e86ad0452252434a82c71242380c3358a330fe50c7e0fb800b063d056e01f841702b607ca18fc27f05020a8c0624315882e1b54452868c853705cc01f841705361a9436a81f113be12e2179c00903ee3cea176c6791c550a6e0b9868d0112061c09c829b1c550b4625e85db04510a6e0b98089030e04e4122c6611c5107ce84181f0830f26cc394887082e7022401f84170012177c0fb837502e60e9c04b8307060a0c2409982e90daa1b4c0f8827f0bb6019c304865f030e065e0fb8197144607cc3ed821f0f9507ce0fb81c703e60a6c08a88cb048a232214dc1f711162224122c5ed1d3107ce1348a26838f22d408a8876832f07dc0cb81f3022a232c45a81c7119107ce0fb888b111221dc0e3c5ed1cca3a141348e5c832f07dc3ed8dff0446381a0c3c1f7116221cc4698115030e380470482691bfd061e46a88e9001238942af852702162384519866d1b8d05ce01f8375082e07dc17182e502661b540c34089807e105c0fb8089027204cc1ba830905ca1b540b981879f0e07c20b9c03f011204e40fb837502660c2417286830da6061c0b9819704ca09147c24197a1aa07dc11e88e3144e32f41118e6482e723141ba81f705ca19c4341898d02e624541b184890dc6079c00581f303de08e419488e306020a6c37790310e0620b413282d11316071c0cb82cf140e2582168d0ff2286219c4b08047105109962ef86090956439a0f9c91503e609144718265059e197487342cf83ee094c133826b0da1094e0fb8253044608946bd42658016037c061426384ce09ac752425383ee360c10f8d8e848b0e842ef81f7136e0a9c11e85710c4107ce1d08915234a0b3446285df03ee002c0f9821b136e0ab411e88670186180c05083dd191e1dd464a41f3922a196c0e3c8e3131a177c0fb898b0c0a17b467d826919a905ce24482cd03ee002c1308281071209fc15182a5013a281c06288e30512219c4c5896108960c0402a8519008e405c113414d82e607dc0a64187807e07dc044813906ea04cc18482e50da603ec48a811b025a05cc0a6c14d1b1105ce0fb826704d63a6a096c1c721a9046e00581f281f707dc096827e8113231401f84170112254c12280fb0daa1b5c36981ff12821a3408d8113110a14c418b81f103ee002c0b990d51d36061c13f891504d636240f9c0dd0185061e0fb8e9b21aa002c070812d018624541358d8882e72314089888506b2079c00582cf02e6061c070812d018624540e3d0271b25061e7598c4d03ee313c13f8329122a0c7c132904682e707dc005817304fe2454104826704d2238c7f68da082e7002c070812d122a030c133814d84d23682096c0e1001207dc00582810542281c032411b848a00fc07d86d703fe250436988c50112254c1ac81f71c32380c7068e2704d2245413f847305420a8c15288fd11c6219c4c5825505e6088430c40fb811203ec4c6803f04c6) (ReplayFast.packedGroup 6 0x2440cc405580aa07cc044803f06f6171c79e81cb0bbe09dc06b82270c39035e40d872710221f7404b86270912127425285710c7e3c2c04e80d7041206044714209801207dc10440d7873e0e9c14c80d7008e097c47a42778bbe094430f82278d5a12f20c0c8df0302236a0fcc1770d7501560f9803f0b8e3cf431380550872262a02ac1f3007e0dec2e38f3d039602241cf83a70c4e07e402a825f11fe23dc8b684a50bd623d202ac627052a10e404b8489001207dc4b8849d094a15c431f897b12c63c2c1e4809d00aa239c104c31303fb018c11e41f983e600fc2e38f3d0c4e07e421884390bbe17744c941f98a6a12f20f9c089007e0dec2e38f3d03960e7c1d3886703e6097c42b41f390d2189c24485df04a20a5c3108649093a1294408863f10ca21843ee8f0b013a06020e5c4af039502262e3803f1e7a017c04441e9853e0a9c288849f0f51048e49d8971129e048c492405f8caa17542ef86a7207e181402f849f054218fa0e5c4a3015602dc31f419780161abc356818c82e724f44bd8951124e048e372811d86aa16e2044c03f0112038684b9156815707dc25181730c7d02262ea86a9015607dc01f837b05ca171c79e8627234a02742348089047607bc19480d922d602dc070898d11c6262c43385ed032d038653280e10246251c4cb886b0cfa04720cbc7c7076d056e40b8438823b07dc08e8e9f044239d208ec1f70239048e0cb8123127a056c4bd419790ba21a433c81f88247122409184a5032e24e44b1815b8cf2056a0cbc299079201520adc1f702b5048e0fb81231276065c4b8412383da162c287848901f6072c35681e90cf22514091894883d3143c8ea84e30ace1fac4cc88210789072e0fb89431326065e33c815b8bda04767538e87043e0eda070ca650912235c47488df11ce215428786790b1607b407084a511ba048c47580fb0d5a239207dc4b50ab64132070c8db0abe0f2477f40d988d2002c06384af0c7d0226234800b011102ae2e3803f06f6043c84b81de811309dc06f80c680bf19542ef81f70c0a180c2058238807f056c2ea80e1012e1a9c07080970156056c8d28089007e07dc36b86d30d06017c06c80fb023a065c0e3c2a104fd065e24e85df001604e414385dd233d048e2b386e51fd21b0208ec1f7063e04e408e88c1122225ec3728291024621940508d5f1aba09a46b44123927a24441ae81e7019a0ab43e48f7703de143402080590652220440f82f50f49047618f8139091204740c384ad055a3ddc51c81ef008201642f48329032e029c484890d10ee14340918741103d065e45c88b5119221c41ae82910c5a07ac17a8f5c830f07cc45a80a510a504760fb800b1ac635746b483c9089e28946b2890d0237129421540fb82b6469405580e1007e1b5c369868300be0364044800903ee002c08e80fb0236071c032849f094a102c0cb842b022a061c0e581e903e6356c1108d6683e7029c051885883d338442288d5c839707dc43289110d3a02846ae41c7815603840ad91a5007e1b4c341805f0dae036404b85d50bbe12b40ce418783ee383c70282211c65047600485df062e047425684a90946181c1e087e111b61c8c46f411d83ee002c08e8a07093e1294140842b032e071c0e5818700861ccc432862d10d1061e0fb8ca9195e061c65841cb83ee10543ff8d5c838f07dc70a8e09043e32d20cbc1f7050222c442a88e711be234c31680a31ad1047600485df0c0e28fc439885511b60474022849d196632bc1e08a2881b307dc00584a1094e12bc255831f0856036418b80f7023a04646548caf196232d40c3c44f0d3904763d1887281ef025c0fb811c81b312bc04b800903ee03fc7fd8a2e80bf00fc07086830da61b5c04b80ab02b6469404481f7030e0c5c02080fb0236036402f805901ee04762fe8a2e81ef03dc45a88bd10a62324286811d118218b41e480a51b610476372828f03da122400481f70016127414388bf233e1ab435988cd22f2159c19886c1107620f438188170e0a035c24984dd090103de244800b03ce163c08e8909128a24e442e86e50a1a02844d887210e061f743fa80f7127a1274143893b233e159c356894881ef18b40c040d982360104244800903e603fc08a811d1212251407b80651272128c28685ef127a048c7e080d881ef07dc00584ad093e129442e893d0856028431683b701ee06461108d84822b07dc00588b9116a082408a84ad093e129442988c1085615ea08ac8c921aa177c0fb88bd0c0e17bc1318d8e81ff002425784ab00c90386055815b234a022401f81f703d2072c07086d70da61a3414081ff060e0c2413281c70f3e03fc08a88b1032e128425784ab1182046442988bd0792029464a40ff8f3e099400485df03ee21cc0cb84a1094e12bc2558881078204642a9887f07921e5c67a40e1839607a4055819102b646942ea8089007e07dc174818701c20c4c0ae804100be016407f811d127221740fe84a1147624f20fec939128e177c0fb8603128a08ec2f582a11d4e36fc7648267121103fe07f85df1172232c45e82f703fa180c46485eb1de107f624481f7094228bc46085e907922dda070c1f705d209940f981fd0082038445c88cb05ee143c15188b504120a341138ea7119217c425588bc854707dc1408635119207e62f68ef081c3010413281f7023a)) (q (ReplayFast.packedGroup 6 0xe64021803f082e426c11f81f102a6077a0d2c097073e0e9c1cc8043007e105c0049097213608fc0f880b3060a0c1c14e80670a660d940d280e907030bb41bac11910aa1fa44394365812e177c84b803f07320e7c84d823f01660c1c14e86090012019c1ec83050086105c0f8869505ef0b44176c5df0c120e943bb88d485a307dc1f487c711b50a7602182d08523177c304800900ce0a3e43988db0abe21540228ce684ef025c17788e911aa224c475855f100508fe2ce85a90d7903d607a8719110508261b28f06833b34fc2618d20814b32146448c8280ab0e7c1cc86b70d6a061419340438086002c25084af0b8e00fc0fb865b0ca201541cc827f05d9015602a80430cb200fc25084af0ca2030405282ff0d1208fc0e484a70c261b1432d85d503ee28bc0f780ff06da057435e81d3236606060488d40814b00fc02a8043094212bc32880a501831adc1b680c0814b07dc02184af0ca2196c25085c7007e002c052839904fe031c0ce40a58086002c25786c50cb612842e3803f03de0dcc1bb8135018e425c0ee40438b8e00fc2ef81f70086025c05284ad0302181c02c82ad047203740ced097016906060218097077504a651182911cbe088c74240a58086025c2ea828f014903060fb800b0d6e1ad40c28a5b2136031c1d0827e814b00fc02a80430182025c8d285d50912177c0058181093a12940ce82090c3e1b1435386ab0ce21a3c303837303fe04a40e381ef22121f440638289014a0a74436886904ee219214ec29d0e3e023469e429d99ee351c0678db0814b029442b42098c361adc35a836d030a3f620cec4a5093a01542e3803f082e002c06b819d018e078405a83970411067601f80550086030404b85d50bbe071c0ce40a58fa2241447e88ff11f223d4477858d053a1cb4052848e8303015402180970baa0bdc34786a6812302440c088f685ef010c04b85d5007e00242ef837303fe04a43f382f7093e018c1b1c4d503390bde01f805501820dcc3f384730b8e002c176c0c705ed09de2c882ec83fb228c432808f12d505e622890a881af05e40bb86bc8183177c0fb863d0c7611a41bb849d02da1882021c0550b8e00fc021863d0c7611a484b90ae8087015401f8689008608fc0e485df03fa035c06087d106ee11cc13b84a50c410c864be85ed12f509de01f80550d12010c11f81c903fa035c06087d1038e439c1bb81f704fe0e9c2398281234a175400484b100ca057480f827706c60d942af8321133e18a44cb436583ee3bfc7538ec91d0e33f46a6821f04ae291a1b1c8a310ca257c4be897b11f202342f58d4c81831a2411f81c903fa035c8d281f7093a127c1b180c105010d8e2ef860300120f040e4868903ee0d8c7538ea11d460f7c4b489630c5624321b1c0090bbe0f040e4868906ca0d8c73e8e7f1cce0f7c134890c86cb177c30181c90d123bc21b1c5df0c0608842af83131472046e153862081af469400485df03ee3a247808ea9007a035c08d844b093a127c1e086031df63c1c01183df011608841e68315a05e080206bc1f71d523a241bb828108e6071c04e90e71e0e088442a88e70abe234425280d711b9046e00580c7023508fe0fb83732149046e8d281f70016370c7658f011d52099c48a891107921144486811b1e05072611f81c9131907f625183150fa207f4189805883fb12b42ef860303fa0cbc77641fd8bbe180c34483628087015434491a5007e00242ef8043095a12a42518603078218ec0fe879f062a1f44180836391da23a4471855f0cea3c1a18ac1f706ee417a180c1f71446104474241fd8b8e07dc18082ad047a071c09a8a3901ba22a2021c0550d12171c01f800900860c0409a831500c6102c24f863b038e07f40f18399073628e218ac5c70bbe07dc11e8603093e18ec0e381fd03c60e641cd8238847f08fc4c8867712810c061b98706838f07dc1bb81c685db4384364404380aa1e7c176849f062a010c476885511ce238c46f858d0cea18a4364815b82b62122021c0550f3e0bb424f831521ce1a240fb83011336262c43488890cea010c1ba8ccb04423362180c0550f3e0bb424f83150c760f7487386890bda0d941ba888f06020d8c44043758086339a1b2c86d10ce1f2433a83638c523c1a18ac63b21ce267c4cb886b111623a44be80430c520a42176c79f00aa0bb418a832f8642265c2f78964864317b42f88962862b01543cf82ed0232439c6734301910a223c33a888a85ef425c0f042eda1ce1a2447688e910aa238c439855f11b619d40228cfc854707dc67c87a719a50a460fb8cc91442335a0fec0090bbe07dc00580c7093e180c0fe4227893a1f9a027c8e910aa21cc46e88e50a3a013a0f9c89511e203bc43a41818122060444a4055844e0152048c091011a07ca048c85101222282027c1ed009d0a3e2f486aa82e721940f68172851b0a1c8a8897a84ef105c0fb800b093a031c13f83a1041315fc0d741f982f207e20f9c86303030ffc049885680ab0a6c02a408990ae011443a40558302177c02a84a90c3901660fb82ad00b208e202ac03f00160dec02a86d3030202242ef84730c3d066604b85df0339060602a86d3007e0dec00584a1095e0224070c1f7054a09fa02ac03f06f6171c0058f3d03960154250916b0113031c07040558112025c02a839f074e09dc12f890081af) (ReplayFast.packedGroup 6 0x7c440b84a7201e23fa0e9c0ed009e0024031803f03ee0fd412f8341020a0e7c36282390d6e126c17681190fdd03b6077804f0012018c1b280b3007e168c0fb887b10fe213c43780ed10ea0fd443c82f1066a074c12f8341073e1b1443e8239111a0d5443986e107160a6484f41d385120a9c14f82ab10e610544d7888881db213c437800900c603b40be887302320b3a0bec1f7061a271411c40ed909e21bc046829504a221fc24c800900c60d9443c833d023221cc0be8f8507320e7c04b81e12136222c04e887d0dc6035438180ec82fb0e84150909b098e34aa077c04f0012018c05981f702fa025c15e80ef10f6213c437887905e20cd40e9833d023221cc07b8239047a0a8444485e910ee0d7430c41d38012013c0be82bd020a00fc29181d281df0024027817d057a041401f852301de074e17190dd033f025c00480630bbe1aac0cf861309aa181a0cfc00900c623d44788089074906562918194830b025c24d40ef812e002403180ef1246226442d83fd059d03be004810500c6061419e804501de21420c2c0ef113d05f60b0804f0012018c0e9817d05960ffc157839f061a097c0828331030a21fc44f80ef12450616027816103a605f4165800900c60ffc18682af073e097c1988185111621ac45582a312620a5448141858166013c004806302c2074c0be82cb07fe0bbc18681f7047a17a4157839f04be0cc41bb810506ca1b8c28c833d071a213c1d78879052a047443e8185110e161c4478197033e19ac446438d808a214442d80ef81de0e0e6888dcd04ae37721bbc87b10ba226c49080ef0b050dce0fb90d51976095c642433d997e336c12b8c86866300240f9c10500c623d40f9808919450b2e004806311b621cc42a8893008a0b3c16588d0859f023464342cb8c26185447588dd0ace0cf41c5808f23ed0a8e43588ab011e02344b9861512010a3e4a385f1127105f6027800900c6177c10d860902f9074e02781c98012018c0bbc5df0c0605f40a2c1f70012018c2ef8603047a0a3a052c1f70149048e0fb800900c6177c301823d007e187431086c504be271408282910f2a03c4060c0ad0179013e01f85a3082e00242ef81f7001607d429081f1095612940a2812b06622994060812302ee05840c6861d0c4225e435784c10c7e1f4415b82650252013a0bbc0c1007e168c20b852103e212ac00581f5094a177c0e4909b0d7a05dc8ab41c98b46105c29081f1094a12ac0fa85df00160e5c0f0817792f2031a091c0c1039200fc0a2812b082e0cdc09181b121664182091c03f028a04ac0e480c10b46105c29081f109560cc40fa84a5016605840e981d1053a05dc5328365001610ac00485df0c4225e412f863f05120e9c15381230596099402782a30a6e1ccc22e82cf21a90cde20b8009216a042c14e81b2818300fc20b85a30a4207c425284ab0bbe177401f85a3082e14840f884a50956177c3108417007e07d42d1852103e212ac31d80c1069e097c1cd823f0aaa0782091c12302e6106c4a1892d023a2552198c097007e0514181c4ff20910b8e04b849b007d0af61f68097007e126c86e41c9807e168c20b852103e2129425585df0c3a18841a582bc834b13fc36e4145807e168c20b852103e212940a281f50736078c11f85df01eb12ac31040f181ea03c444c41818d021b720a2c03f0b46105c29081f1094a12ac0fa85df0016051428383fb07f204d40638a4306ee04bc31d81810d5e1872027c04f11bd067e446819f10dd0606855855503ee08f4059800b031a1d3c14e81ef02a60c7418c415381fa056209ac03f0b4604d20a2c03f0b46105c29081f103ea002c1c6812f018e04d60ee837f0fee424a097c1f706ee09fa059c03f0b46105c0fb800b025e449c1b981a105d202cc0fa852103e20e34256827f018d02ce01f8383025e07dc174868701ae0dcc171830900120c1408285a3082e13ac0f890ab015b00242ef82eb1025010e23383d6807f051484b8043082e02b40f88153007e12e47c386950a52444c0d2813501661ae459a839706ee18f40e486b70ae6190c309861121ea06020a2c043082e02b40f8850902a600fc1dd810f078a19c489984bd09723e1c2ed86950a52458c163868913d211f43598409028a263449884c505fb0f4c7704145858e05144c7892b12a60bf4198866b104620d435f414586060b1c19b83c912460ff483a81450e6e13921e4c66b12ce25fc1e483d39fe239aa19bc3d31042208c3f5883509ca138c83a85ab0b160cdc361897e88130b1c442888b10f221fc44688810cd60f24770433f80120c9c1a1833f02090ffe2ef81f71f0a08f4157860287fb0104024804511aa216c1568f84878b06947c38134877744cc01f90970d7202b40ef83730d1e010c20b81f109721a5426485290392394473a8ef71dd6350476c83b781f237ba1dac6d305c907660ec863c875f21bc43a808d109d0e263368dec86cb07b40f5884e853b0d440fc423f80160aa414f80c683b3184c15582130d6d0756137826b21a903c607a80f110f106960fb90d6815b054c01f81f7001617142d3859d0b5208fc21786b506da0d1419381770b9207640ea82e30d1e02b435381c8815b07dc056863b05021f440d240ad8562184c0568611012102b60fb8d29015a352a0a9d09702a506960fb8ea9015a3c0a0a9c1a5073e))) (q (q (ReplayFast.packedGroup 6 0x47412d88b88147036c0f680a3119222d445b86e503aa0d5c06fc2f906563d6c32440db90a6058c42840a382c6103a047c8bb10be028448540558bbe25e46bf82a7074e105c2ef81f71922094c10f82650c0e07a46c8849b03ea1f42028c8b110aa234c46e88e711aa236444980a10656058c2b4808f16a9013e2ea80430016030c01f8417001201941fd81f5080a102c215863f0d56013c458885511be236444980a302c61f5a027c63f001610ac02180c3007e013c35686dd0d0e0454146877b00a2015406bc18703aa244202ac63f001610ac02a832103fa342a02ac62d0fae059444b40518c7e002c061915100a9013e31f80430016030c01f80090d7a1f442598055021a061c6aa87d71b8236dc6d48d8501f23432023c5d50bbe18741a7825f054e0e9c0218979001602dc0618251007e105c00481f7202a013c0ec804703ea1f4406b8051056e102c17f8055030e36f40c88d9080ab07dc19085011d09014620b81f507ba002c06181f7019e100c1328055058a01440c3869d1d3501460288c9881af1f44458885511da239c0ad8b48819f07dc09440478016030c00485df00ca181c35580b320220cbc06381d5121a21640238ce6818f094c64b40b38bbe181c004806503ee02cc1978a231d0902ce2ef86070016030c458885511a6157c528405599923a0c73d8d251b0a033c2ff404f8086002c35786ad031d010e059804f007e010c02a85550012105c2d18fd3223228d40f09157096604ac31f839707321f4485a89bd05820362059c009082e00fc2d1804f0086128c0594055809e00fc2d1841700aa128c0f880b98a3e12ea059c1f10a4a02e202ac0550086013c01f85a3082e002c05981f921ba272c1bd80c703e2072c07740c780860154059803f0016168c0fc84ed139502ce005842f009e00fc2d184170012177c05984a903e202f41df8521078502ce02180c706fe013c01f80b30b46105c06b84af082628040f840d7809e177c06b40c7807e168c20b80c703e2013c25785df0952035e05b8620818f013c02186bd06da00fc80485a3082e00242ea80b981ca038c15682b680ab010c01f85a303c2455c1b686bc808700fc2d1804300aa0dec32640b7869e06a202ac04f017200fc02185210b4600242ef85250a46147c05b84170c86031c15b80d70c061f44179839f061a01540aa81a301b303c46f540d7809e002401f85a30086105c29085df0baa0c9428f80d721ca0efa06bc5df0876002c02780b9085600fc021851f018e036c05b86430baa149400485a3082e0adc32f8237139e0b1c19b80f10a42177c19286131bc634446f38383086a23da063c04f017202dc01f80430a42168c00485df0baa0c9429180b305720226345864307ae177c0fb86030fa2031a021c04f016e02e4059803f0b46105c00485df03e212b425484af01be037402180d9078202243e8823f0bbe07dc301868b018f08f418088ed11ae23a42af867704110226027803f0b46105c0f880b701b2037c79e84ff009e00fc2d1841703e20dec35c855501120e7c0d485df018312bc4fb4089801607bc109829d0319013e059803f0b46105c2ef81f70016013c044812b0a4a07c406080d70232010c283868b0da60dec35c90ab01c204bc063849d026a0c4c08d823a826b00fc29280090bbe01940ae8153074e0e7c0cb825f0c4904be004812f038e0e9c032815c81c3002c25080e0823300fc044812b0269035e060803f0b46105c044852503e204ac02785df0016180c13284a10caa071c0638134818300fc2d180890a4a04ac0278009050a035c06083ed0232077c59a83970d7a12cc87e810c823300fc044812b009e149406b8009062e019404b86ab046a084c84940c1a1ba030206bc5a306f6035c3408506818300fc2d186b9166a1ada044c08901820c7406080890692105c85581b081af168c20b81f10ba6010c79e850503c5030608c90ab0112046406b837b01820d4402780b3007e168c05e81850012018c0e481f70cb6196414c81ee828b089c2584119811203041a890fc81df13fc79e40c18112013c0fc80a5007e07e406084b30d6a1aec1bd833e8183105c0d640a58012018c01f841703ee042c0d7889d07420e7c35b823909360e02044c03f082e002407780c107ce0b1c4de808909661aea044c03f0b46105c00480ef01820b1c4de851f03e2013c031817d0112177c1f6834b0c120b0c1cc81e103e6051408c832f19b6029412b8cc683e7002c250865101c3038406340c1809e02cc01f8009020a03040f9829101e2002403185df03ee08fc30181d3053308f418c423f8bbe07dc04b8523047d0a460048105009e00fc2d184170bbe147c0f882eb09ad08fe1de86aa83e70024082804f007e168c20b85df03e6147c0f884a70782135a0f9c089001204140788382818303bc01f85a3082e002c1cd81e101820a9406384a10c9a07c2060c0ef007e168c1cd81df074e0224128804f0012041401f85df0c3e03040048105007e03c418181d38012018c2ef81f707fe18240cfc79505210226077804f007e168c04483f503a60e6c15581e1047e1934076c009020a105c0f8849d0536067c091408981da03bc02780b3007e168c479800900c60224468817d03e5022642b88f50932146c17a8089007e105c004829906620b1c07589bd1fb6051c28f80910e7a) (ReplayFast.packedGroup 6 0x47a06dc3491fc9033e02d8ff70016010c065803f082e033c06f80e707ae046a067c00b0086032c02d808f02c20c8c07282ef012e03b40678fe501c6036a08fc00b0196038a06dc00b0086032c0988d7f008e23bc45a89111212036c48d88770b261b8c089863704aa357a076c00b0086032c0478d7f01ca025c047805b0016010c065804701c623bc45a89111212036c48d87690666164c37183130c6e21da067c00b0086032c0238907124e22dc49088f11262033c0f3835f0b260a2c371913b0eb21d4c3c987a10676095449982710d5e18bc49a40e5811e016c00580430196011c53e8213055a029a067c1f701da3612053cd7f01c61da4483408f80b63fdc00580430196011c01f841700a2047c071811b116a24441eb835f01ce168405180df068a036c06780e514fa084c05382b105e2174404740e58016010c0658051074e3fca067c8ef0666033c1ad80a681b7011c477828905260a5c10988d31232104c11b90fe819f23bc028800b019600242ef8333014e27147f28aed13f1023e02188b50b26079c01f84171456247c2d08a570d5e1acc34080e7123a245c48d890d0dc2157424685190f55016e00580430196016c0478fd300a1023e00580430196011c6bf80e31b2623bc12b8d0480b7016c00580430196023c067800b0086032c02385df1b42038c6b780db116a05ac48b86ad0c3d036e4ab890b0c5a2542047c05b01be010c01f84170bbe0144073808f01b6025c291849b0d560df430382ad03dd036e0478417007e016c06f804300a2039c00580cb008e177c06d82ad01ca188206dc5df0c06014400580cb01de036c0538fe5058e271482089f8811f105c01f805b01be010c02880e707ae002c06583a1011e039625480e4811f002c04740e78a4212b40f840df807e165c85640db83ee036c0ea82631d8d036e3b48e6e80b7010c02385df00b6036c31040d98016032c06c40db8016032c1a98fd301b301440488d0480b7016c01f80d90b42028c30887d081b3016c06c8043007e105c00485df01be07c429080da81bf12a425284a70fa20dbc0c083270ae2037c1d0839f1471036600582be80b7002c15f805b07ae002c02180cb0235029e4838927014e22da047c42b0235016e023804300b60e841a28343011e048a02dc03f0a42002c02180cb008e105c1938399073629f402d80d901ce0ad42ba82e10b6e046a073c043008e105c0d8812281b3105c00490ca80b7148400580cb082e06bc09184a51ef6368402880e700b60362091c00b01963fcc02880911a19047e45c893d014e242208dd15101c6244208cc1f71bae37c41348dde822b42ac0d740ef865e157a076cd7d04d235ea071c14d0259038603f83d481af00f41c840cf8fa23682063c0c508f629a2044c1f70016031414080cf01ae094c0638c8d0442323a02ac6b502fe1ada023c043082e07dc00580470c2a186c051808900aa03840f8829b018a18fc52f816c81c30154023861b011e185405bc009007e1494031852302ed015615481a9016e047c1a380548113011c30d808f007e002404480e10f1a1d9405b40e18112011c30d808f0146010c01f84170012177c00580e3093a036c21286b50d760dbc36e847301860382044c0470c3613047b980890d75038e0fb800b0086031414080470c36023c30a803f0bbe181c49480b2811f00fc290808e8167037c05940e1893a121427781f081bf002403290e70016030c06b80df11a6239c31688de81b70c942244089807e011c30d80a30112036c08f839b0dba1a1c0c08043069a06a4005829f01863dfc0b082a7051218543dd8557056a4414059800900ca439c00580c307ae05cc14681870c5a234c06fc32f018d036e023861b0d6a1eec35b40a3807e165c3c44089807e015405180470c36023c00480b701b6019412d86150086105c0fb800b03e2111c14d80c50502037c1a0839b1fb2062435981990111037e01f80090d761adc259810d02be05641cc81a481b7011c30d8615007e177c0fb831309820a9c52a86b704be08ec1cb81810c0502de023861b082e0aa42548341016d028e023861b00aa023c20b80090146018c03384a9098202de52a81f08147011c30d808f0c2a177c3c68177012e0d8a047c03f082e129415a878903e101560238615007e00242ef81f70baa147c29185250a42043430180f100aa46b411e819e80ab00241798063073e06a2023c043007e105c00580470c260aac1f78341023e0e5c1cf834714aa1adc0478055095e3f4c0f880cb0c6613ac36e40a19baa291c6ee408f8c6a11ca02ac6b70d762954021800b018600fc20b800903ee12cc086849b00aa0b9436e86510c9e07c451c85250a422bb41c040558012043420b84eb09fe07c47f784ab00c603c41ff83751945011e021803f0bbe002c30e8979016e030c023859f0b4218fc3e88da100a3061c460886501422442023c5df0c3a0d3c12f83a7016e00fc20b8009008e07c405e85230a4a1484091804f939e06ca023c5df0c3a0d3c12f89c5054e0e9c144839b008625e400580b70186094401f8417091217540238fd90362013c0288055011e028c06d885310b221a442d81e706b2075437280de81b7010c0c3803f082e07b406d83590142225c483891912220cd417c81f50c3217bc48640db808600fc20b88c9116e230437281f501da)) (q (ReplayFast.packedGroup 6 0x165c05b40a580b600fc05d81ef0b3e1684048c0df011f0dac321408980a6016c021803f001204c40488089139e147c05d859f0b42037c059869f0c8502260448053012207bc01f8043016604c405d80a106a2177c0048067011e011c85580a51fea189205dc05b007e105c2e981f10a0e1ea436991368167028c1a280de814f0d4402a4091812e0c62047c05b007e105c00485df0a3e135c2e983c109660a0c50b85070b42175a044c05b007e105c00485df0db2023c044851f09ae0f0425986110d69023e00480670c7608fc87380ef0c7a02ec1ba8ce68113016c36c839900a6022416c91368113016c36c8399072e010c313803f082e412408a808880a7016c3138043007e105c00482c500a60e5c1cc86d906e20da435b863d0c86037c35e84a101220b7c800808921564702029c03f0012029c047851500a6042a047c00903ee019c821914c80a700fc28f80a700b6011c021841703ee002c059805305ca0ba427c81f10182023c31f80c31e1612a4062408f808e00fc162825b0182016c04785df0c12010c20b81f7001612bc1ba80c70f323c2c0288c97191a323c64d8c95193a0f7c34940c3808e1f9a060c4a3093a033a029c00b057e016c023803f082e177c34384f703e2194431d80530c4102ce2ef8028814f00fc162805b082e00242ef81f72002019c053851f09ae0f042598283142e0ba427c81f10952129c0bb40a7801200fc800806700b6023c2ef82c50c120b3426c81f70786029c46a88e910e623841d280f30cda15b46ed8df7204237ca053c03f2002105c0fb879501e242ac1d481af00aa0e7c1da408f83ee174c27784f105d1022600485df0786019c30481f701e21e542b688d511b622c4476882511c2224c1d184b707d6144c0f3859516921594421405b807e105c00485df03ee016c162809322c2023c1cc83a7060e0c2404480a70146015435a82b703e2041416f85090a4203c430487950cbe09da053c089011e0e9c1cc805b06120c1c05381f704fe010c01f800b016605ea05bc27301bd02ce20b800903ea0c42053c08f082e02241d381f7073209fc02d8307007e024c02380430166184405381f50b3e02dc0f840a78016030c05340b38086023c1d381f7073209fc00580c300b60c1c044803f01260b1402384170bbe188432f860903ea029e02880a68113023c1d381f7073209fc02d8309060e00fc16280470086177c3cf82650272032c06080b30c42128404480e311a502ce30884a5093a02ca065c043011e0e6401f805b073e4584005805501b5023e01f805b22c207dc047839b09a60682047c05b019607bc1b486bd011e024c01f841700124332048c1f1017a14944e7408f8196016c0f783690d6e1af406f8093007e011c04785550ae5023e80082c50012177c0fb84b301e2024415a86110786180c11d82f3011d0246800841703ee03c404881f109da13ac17440918bbe030404840cb80b600fc0fb839709a607fa049c03f03ee271418289d705ba0b0c343834b0d6d016e20b803f00b607d40fb809301962714074827f20fa2752065c03f008e016c06580d50126046400484170bbe167c07681048233453c004841703ea177c1e0859f058e024453f80f101db149407681f081230244688409381aa105c01f805b03ea032c2cf80470236047c0f8851f0a4614940ab82c701e2344400485df0782048c08c8125080204a41d9809311e904a61638925071225ca092c407113d048e47788970126243a08fc5df01d9046e06a80cb007e016c2cf8417008e046c08f80a103e2128c25082b2823f167c20b81f50bbe1f9c250919903e2148c304411b81aa032c01f805b0b3e105c0fa8047008600242ef81f70016049411e80910186046c4d48239012e0c34301810509420b6c0788d108237032c02385df055e188206dc1db0d6d03560658417007e016c0fa80470086177c0fb800b01aa036c092823d0236030c08f83ff01ee188208fc03f0b3e105c0fa85df073e025c0d88603202a1284241411b83ee0a8411c839904fd036e06a80cb00b6011c01f84170012177c06d80ed8942188206dc59f03ea07c428f852500c60ab48a780db14720e7c072c30d02aa06ca06dc237139e404c31240d5807e016c2cf841703ea002406a8065056e128c38940d5807e016c2cf841703ea177c06d80d50a461aac0f884a10c0d03560048417007e016c06d80e5019607d402385df0c1203a406a83510c490356065803f00b6167c20b81f5008e010c0d8901501a903a6065805b008e177c88f862081cb167c25181f101d2147c29283a1009d036e065803f00b6167c20b81f5008e010c0fb8399074e0e7c13f81b1202a455406ac00b0186120c067c4a10289032e01f841700b607d424e80090bbe278400582bf0891028628f85250012041c16380f109d602365c48dec80b7011c021803f082e00242ef81f70016016c140831f018a0e5c1cc839b06d60de416180df0d7a03040f882df0a4a273c2aa81af0119023e3ca856d01de12dc46a408d882e07c429280f101ce0f5c00480e91bd60adc10d81f71bca34441c180a080b7011c021800b0196016c0b0808f019e039447788b51222242442c81e706be164c2488295039a1d643a9870301aa023444b80ed01b6241c19982f117be1e82076c909116a04c443b8d7f0226095c6af40e58086) (ReplayFast.packedGroup 6 0x12402d8627008600fc0fb81950012030c05685810b3e165c05180890c860abc1b5827d0c9e184411d8053064d01461cb80a6801300fc29085250082012402d800903ee286411e80510c760bcc03187150c7901460fb8049007e016c20b8a19047a147c00582af01ca08ea020c00b0092016c021803f082e00242d086d90da601041d3839f06260c3402a81f10a3e042c08a4041807e016c36981950092198c36c85a10016011c02180090bbe013c28f85250a42273c1ff82c7014a010417981ef0c060ca41a88635012601646f680510afa19a4498405991f6230c49f888312260d7c14580be809f105c0fb81f100be013c32b823d07420a8431f81f508ca0bcc28381490365002e01f808d00161acc05c80a08017010c046800b00b20e64062405980b600fc0218049011a016405d808f015a148429180a503ee031e50c823a818b0e7c0ed40ad882e002c0f880c5015a02de0fb80b6818b11a421680c681770164046804900b6010c01f841703ee002c2928313014244e4063808f0e2218f405bc36b0bed023e01f859f0166023c05b4059809202341ad803f001202ec08280590143012402d8047008600fc20b85a10db21b4c05081f080b3002c00480490626016420b804300b600fc05d80c7018a032c259805b0086002c35a8189068a3d9c17d91fd226d032e00584170086016c004803f017601241898059018e03140b484b30d6a06241a2832705f60e6c8fe8a38818b0024083810d061e29f205dc51f1371023601f8009011a030c29280bb0a3e041a05dc03f011a030c35e8047096602ea061c0df0183105c06181f08177148c05d82c7070624041c488f081770e0c47d408d807e037c20b8043008e016c02486d90da602840f8851f0a4a0024083808c815735643308d56814b0e9c15682af03a502862ef80550cae0a84048c0c10c7d01562ea8707082e07dc005804f062604c405085d30a0d013e0fb805f0475012602d8047008600fc20b8009009e0b1c0488049058629f41a4834b0d761adc02a852503e2177c067861e81271b84371899c80ab12cc4e74049809e024416380eb0126271402d8043007e105c00481f700160e641778097061e0adc02a80a120fa012405288d7051e21ec3a58ce6814b079c023835f014a236c46888e910e61464371811302861cfc055839506760cb447586af11b102ae14b828b11ce18d446940a583ee1f1c3bb4049809222c2050c1f50a42039c0f880c509562d1a024c30f10e241f445e80490eed0156004804f0122105c01f830f056e010c049813100b6025c17782c701d6189c02a85ad014222c446588cf117221c433b859106c21b2c460884703ea1cec50e88bc81430c3c20b85930b2a2604476894b111e07d4089907d0fc10156004804f0122105c01f830f056e010c049813100b6025c3ae82ef07320b1c07589c50c4e011c2ef81f701760294055809d04fa18f4321841303ea12844f0837520fa07c428f80a100aa184485a8161202a107c23f83e506e6105411588d7127224fc1d98a2c8157016c313804f01260b1c07582ef012e0c3c05d80a50012024420b803f056e010c098839f0732011c0558161064e030c0f881bb0a12148406588ed1296223c08987e08197079c1b38b49039e211c39d80cb02261d2c0a340cb90e621d443e8293065a28aa05dc04f061e010c049805b05de0b1c3138047116622c446788b910e20a4c1b081eb14560cec1968339119a22ec44886b1020612ea055c0a5039a45ec1af894a814b1d5c3ad873b10962d244cf894b111e044c28e814281232714163805b0c4e010c01f81f70b02167c2cb85a10146037c05980890c860fb43508fe506d609f4308833f00a702740b0804d809a22fc4ba88191691013e02d8627008e010c01f841703ee013c0fa80530b02165c2d080a301be02cc044864306d60a9434c861103de0c9c13e819b05de058404e804d01222492026c04d014a07343ac875b0fc6212c3678981096a2652026c8c1118e156c25a841b009a1f7a052c1e7070e0d9c1af8981133e26544a5848b01f60c2428e888e812322fc47b897511ba079c199836714cd014e01f804f0a42105c02385df03e2129407a40518cde15f2027c05b00a2194c0298051074e0e8402d803f082e022402781f08113167c2d0863a809f00fc20b80090a3e149402780a080a701441d3839b00a6016c02185df0b8e17543d480a50cae02ec2e986ab0262057c01480aa80a3016c01f8417011214942e98091072e0e7c05981f10f520bfc052815f00a2032a055c0ef0155032e2ef8029019501460448091073e00fc292805b072e105c05981f1014a057c02987a905fe02ec0878047008607dc00584af094e1284063827d0c86014406a84b30d5a1ee406982531921034e46b88db116223a446f88eb10aa0d7428c86e301a6207206ac4bb01fa0362067c633019d032e07780a50f5202ae1688ce6814b002403280ff01ba02aa048c03f0112149402d8417014a07bc36c80cb03e2167c04840cb80b61b6406140ad8c7a128432140a580a60224052805b007e14942e98417012e053c0a584f903e202b406540cf895e129c31a80d8819700242ef83c30c120bda061c05b008e177c328863b0183127431040a580b600fc29285d3014a0e6404b875d0a0e028c05b91bb0b7502de021803f0016)))) (q (q (q (ReplayFast.packedGroup 6 0x1646a781031a2904de0218221040e05840718a0f035204dc0d78db51d8204f46a441afa1ca44cc50785511632203436d86d304ba02f42318642826f19846d98137035b081c07a41a99b62351c02c8ebc826f01643308ebe80b3006c12b8058808706a477e855101c604dc6d7913321ca00d428f84bf1a8a2c940218df50357133c05f8089821a183404441a9840e011c3758dbd0aa2270c71b9133036e47ec26c8ec71e0e098c4fa41a5889e036a0d1c4d109723d6426c85351e5503b60b980ec834306e43d98785089e428c0018aa2824f40ac1e684bf0f7a12ec3c29052807f113c80d906b007d03b60b48e45024e38ec08f8e4902be27b47238e4b01da00ec6fd40ed9c8e0f7c72180ed01b2345a0cfc4350e8d066e2a184ce823b304c607811c833308cc7e6419783e20fe40aa402b802a08940158f1e824f049c71e41958eda3c54369803d1e820e3c16682611ec22c7432141918b362cda093c173024d063e37c8750825b08841348f3f0f061e043b6875f090e431a004c009025906260048a4e830f00242e741858012284a0c0c0090f8505fe0048fe082f70024822417980123ea2006c0090019049e0938e4482c700243698a1301be1364275844b01ae05f413089b4824f05a408f8e3b024e0024071817b0da6284c27584ff01be05f44da826102c6392c0bc90c682fb182c25082290d69037e00480de82f739247258e4d0442391c01e83df089e03b404587671e6105e601187730f7e1ed44e48e4682c700e401e8dfc824f27b40b4406782c6019a08cc24709a2465c093883f09ea15bc08c406793fe3f242d1806682ef3d0c79f417380123d920b6c2211a3d05560aa83d882d339443308e4e82cb115c13780d682c7291482182ad060e08ea0afc009037a17820adc3e12051056625f8fbe82af00d47944155828a0f5a0a9c4fd1f59053e0f8847507f60f5a0a6c6d3222614a459b414b837e018a058c3df0161051e5c18dc4828b13a41644133816a04ca0a1cf1d162104f612b8a48827301fc1274135930a12f208dc4ab03e102fe2138463017d024e266809303e2046c25e4131824612e426484cd07b20fc40f8846b07b504be3308db8825b009c7d44123824613a42308a0b012612ea091d05909ea13a40918093084d020e041809303e241b421440c9836a0322095c4a3134504a601383f71fd5049e1f8919d093a4162092c123099a293418583c082070b5c0814123888210f208fc0091ee1046e2cb859f084d046649781f0822f111c20280271ffd04562668476822707c411484f90979004600c801b0022327a049c54701250436222843f03e1042e16b8d74808f11b40238a4c820f01dc03d8d6c808f11b47e890e507ae13d4023400b84ce002a082c25700e23d1437f8ad6808b146c0f58499008a2b92081c1b704ce049a07fcd2101bb03744f680fb9a82198469f40f1806603c206ecd3f01ba03ce3308d4081db1efc3da80ef079d037607980f5037a008c07680dd1a6e344c1ef803b20521ec43db8f15142a136425e85550aa2345c3a68d3881db12fc01184b909b219c485590e501da34e468b80dd0dda34da07acd271a6e037407a8ac50ee61efc3da80f30046272207ac0dd01ea349a07bc4d9226503d607982cd01ea00f469b40f58046088469f8d3707be03d43b087b1040640a4336911b139103d63b6820d04c21fe478a83df0e720f342fa85f309b2112c348910f0c8a18b4346863f1a9d03ce2f38d3481e301e437d40ef89b2426481440b1806e01e40bc40678292291403382ad016208ec1cc830d03560412076cd4109fe344a075c1b713e903a604282be81cb132c03040e38012178206fca130da6463427588050ca208a206ec5e31a75036e37e87d5084641ac80d40d98ece1e1c29c8a5900a9035621a80730dfa41bc069c7d5097e12ec29a8420819f01fc21a88370a71032e03b82670f59031e1f984e907b103160db8075027a281483140c38cc23b8a060c117042902fe23881f081772de46d140b980ea00cc85f40b7802a006c64340b3a23207742d383da815b0c4c8ac40a784321b1c561839b05cd029612b8b328147006c68340a1859a2bea04ec31b0a6a2c6204bc9bb0219024e2a081f081230f8c11187f90481023e0388584811b00ac7ea405f80ee2d5a02dc07313b9016601a83ac80ab01cc125405380ee415a028c031206d013e2f2839c809b01fc211404988f20f5a023c5270ae9010e00c872a8083005c54a403f80fe3ce2005c02f16810026023803f082e177c02d80490016002402185a1008207c4157809080870024005804900b6010c01f80c30c86167c05640098016012402d80430542002402080c3011e02b2020c00b0092016c021803f082e168436c86d300a1002602482a100160024075805b008600fc20b8041035e013c02685a10db2014602a81f0809b00fc02482a1082e00240758041035e013c0ca81610016016c3138043018602b45308213016e16042cf80a301120274308804c809f002c024805b0da6030c1098097060e1d72020c00b0092016c01f839f01660144369804e801700fc292800901d60b1c28f80f1082e42ac0d640098092016c01f81f70012002c29184f30eba068418380c68017002c02080c080170024020804900b600fc2cf80890a06190c07b88010eb90026005804100a2) (ReplayFast.packedGroup 6 0x56a013c00b010a009c01180291b3102160058091004f002c013804b007a004c08f8d9d00fa069437880851b4206541108d9e804f002c0b08013004e02ac01180b51922066c2658113040e019c2028d98816b284405a40ab804e012c0058161023e02ac03e819b0996044c2e3803d040e32440a48067029e04ca05ac0bf1925009e00580270123007c6a940278016004c025803d023e367403e81a5012202ec0b9816d1b51008601385e7022e045401084c902250246005804b007a01f437d87670efa188c6cf404b8016004c02580151b36024408f89c31b3a01f405a8d991382021205ac07d002a021427d84b9097e005401786fd0f6e07046cf40ab8026002c6ce40919b3a01f4027cd53005e005437d8767043e43046d1404b8016012c00d8c81003e008c005804f012204646cc404f80363422025c00b1922002c0b0804b023e366c0bf80b500d627b4042404b8016013c025811f1b3601f404f81090109012e027800b023e012a048c1090155012e03e81611b36042402580859b4a367c6b0822100721be4790404f8016004c6d6800b00260424026c12f1b75012e78884fd0a86152425c815109ad002e005804d016d00ae00f8015194500a62f38028801701d401a86fd0f8200ac026801300160f1c025804f104e0e4c26c826d07d20f1c3bc404b80ea00d4378876d0e161bf43e08a11010a012c0858ed0810b01d401a810b19c9002e03a80350de21db408f809101d605dc10f89c3010a03140058f27038a0b345b640c5827a13ec0c24085806a04c2015c075006a02140858075006a1bc43b6811f0122087c0d781b31e4e0b340da8b6d138601d401a86f10eda3c9c015814703ca13640628a32838b3adc7908e18836b01d417e802a83671bec3b38de921823bba0d7c07501d6087c01a86fb0ece37ac8608ef2812301d401a86f10eda047c0268ce319ce08844e1820f19560b5c4f68cec810b004c02681ae809f01d401a86f1009e3394772808501223baa0d7c075006a1bec3b38ce5043e080c6f382bb1dd1059685e81650ee613643e984bd0a6a27c20bdc6611dad019e012806682db13fc88081c5222504fe75b80af8cc23ad2045c22108a20f7c04583150725013600980af009a058405f404d827e008c00f8ddd1bc6379c133804d08a214d425e84d90b6a035c21882211f8e37a209fc075006a042c03a8eaf04ce04fc110816b823e3b920a7c3dd0b61042e22880da815f042c0b08013001e02ba08ec83f0239048e21a878a8217047c0858075006a048c37886fb0eda1d9c08489c3027a088486080cb1d6904f67588e251f4a3bc2098d027218e3bb2084d1fb09f62d2c08484b8824701d401a81610de21db409180b50262099c8638e251f4a27b4778413180ea00d4378876d1d6238641108f2113da3ada091c03502f6377205acf1109fa052409185490169048e27e83aa823b079427a814e8217047c0bb40df81be038a061c0c31dc1038622a803500ea099c0e3864102d63ce205fc08702fd0136228826701c201340fd87cf0eda082a057c0870019019e033817e810b3b9477382210329013e01e80750de21c6c22b826f15c22dac09e901b015e38d416689ee8087023438691468027283c00982bf010a010c71d4013808602fc0da8013017e013c01e8043035e15440e684bc817f010c7348043017e040e00e8d20817f013c02181af036639a2027c04f017e15447888043097a47ec26c8d7f1c06040c73a40bf808639aa009c0131a41013e7318043941e03a40e58043039215440278d7119fe12f425d81b5099a110c038851f1aa235e405f82bb0215013e2a88267023a346425e84bb057e110c26c81230a3e001c68d8a4d0126112c027816d01ad047603b803504ae047472281b5026237245658e52839b13642218acf1499072e07480430392072c01e8023039a33fc03881ac839b00f401180770359072e2a88e4723f605a20e4c0431c85047600d803d00e21bec3c3877304ae099c06590510492087408e8b1e838f01dc01a82670e3906fe011801b1a69042e0858d76837b01dc32541b99b02007468041af80de01d4680401380323732008c0111906004c687417b84ce431c6f44167a1823ad2021ca0f008600f40bd81af1a0a364c0b3801b0df61d9c5888d9e835f05ec0d78173037106ee64382591a2106e67558d3500b23b4a0dac5511eb105ee0d781b502f636620dac17b035e34d402181b504ce00f404741b5835e05ec75541b3807a06b2025c023007a087c55783e1009506c601e91a70de2202412041af808600f40b38023035b44cc87284d9097e406c837844b086229320d4c44b1499054627881510265059e037807b00ea340a04dc167013505de76e8d9b1d5a088401a80ca827b01d40ab4137a26613d4274810c81d7087c5208f348087047c07580428217006c12b8177040903ae2a880e3141e44cc15f84d900d6042c4e191fb024604dc09e8d9304de2dac075413d8046006c69640eb9c3603ac764413784d203fc12b8f3f025a1e0c3b681371ace41746df4137806a023a085c0e3057e01ac507810b1b2a3aec697801b16d5042e0858daf1a12095c096410b835a016476e4043823e010c09b86eb008e08842a889c3226647ec26c810b1b8635a46868d9700720b5c00d82571e11042e09e8ecb1a62387400d810a827b)) (q (ReplayFast.packedGroup 6 0x41e38087009642ac2aa84e9002e00ae04584d6802f42ac25f80010056047c00b8e77198a010474040179386029c1308033002e1bc438580330bb203fc0478eb91d86023466e402b89ea13a40cd81f113860fec1eb84a3045e018c032807d045a028200bcb311a86006c73b400b80163a5a000c9ed008a003c00089c3002e00440cd89bf09a23d6425c8097137a13a48d9839f02b9005e4e18045001e04641fb81290992052c09584c904522832008c02b00210006022800115b2000457180448003011400080170046040a00bce6900163a4a000c045013e005c0bf80990336003c20c81e51386136427484f503e20fec1eb844b094628dc032822f027608b403e80a101da000405980231ce2380c0518e628167387c76a8eab014706dc1358121225e02e2050d0ab0aaa084c07e818a80fb078c89383970281005e022801702f601f200bc04500fa005c4fd409f8372008c051407d9db2005c676406989fa01f2022c045000635fc03c8045006a027c0018419016613ec03489c301da02d470491ab08aa09bc0ab880f014102d620c806901da01e401a8003036e1bcc7b18e7100f200d422a8ba68167011404f80b30006106470184fd212e03b473180e11ce102ce02280031cea011404f82d700f2000c0ab8e70813f011408f809f0157000c3fe409f89f6029203ed1a5026a3eaa022c9ed013e047c05580bb02e6270c022807d0166198403c80330dfa1f5476c8ef513b23502059c07900661bf43ea8ed71de6276469f4045938601f403c80330de63d8c37b87350dfa1edc078876701c607948ad84d9083202cc3308ed918d639d405a908501da10cc0db8d7502420b3417a82170432086c130820321823cdc054866708a601141dc40b381e2201c01980e303ca136403c89c308323b5c77b80b501da02cc0db8d75059a19ec339821704322d3c10d8639218a17d2037d08103ca01bc12140b5a15612fc7d880fe8157047c69140a5829a12e204fc9ed16f902660cd811c812b132409240938992024a021c01d0085023600e808c804f009c351406f8992282a033c03113a5018603c8a4a809f13a405f4049849a095c07f40298a96151450640278d4e41ec1188216804b119c82c4003800600e408f800b00260094011801b002a34ec69a82211a5600a469a8c8700ce00240764025804e018401240278006009c0528027004a000c01c811f00263b940388eef034a036c04786611dda112c13080991de10096027802501ba038a012c049004a029400140498092013e011801b003e34d469b8d11023202da024cd2b004f000c01c80131d5e05cc06a8eaa804b000c08f800b00263b940128de9033634ec0398eb104ae006c76e8039011e2a5c1308eed00923eb423c863f107e13d408d4025823e004c77280030072007c758807f000a1d7c69d8af7164a038a001c11f004a38940018e19004e344a012c003004a013c030406780f6344400f819d1e3d01861e3820701ad013e0138d2b0016004c027806700c2134475a9101172101860308eaa80cf088401e8ddd034e1d9c0b3406180de00f40558435165d0096001811f1d6234ec0058013004a013e0768555005f42ac06280b4804b095c009811f1dca002c01e802f1bd200940148ed2804b0f1c10383b1086a461467380251566019a017c257003601ec0c980050de6036c047870f0e86112c1308f19012a106c06680c902e1009e01e80ca8007002c01780031386389c7d684fb00f9000e001802f1dbe3ab469b807f023e3b74110801b1622095c3b38763049a1f4c789831b00aa098401380c2805f000c08f8013005e03b42aa909700c201fc027812d04ae34dc0348f1100fb091471540619d5a3c4470c402f800601f40178061025a095c69b89c31a25018670c89c31d5901460bd8ed8805f000c08f8eb11dba389478885351a7609a4028808f1da600bc04f8ce68007002c00980031c463b6c0a98ee680070184009800301da012e711804b1db5000e0758eaf000604b412b8d3881d703cc0758eae81e7006c69c40eb80f6063a030c01302d500960a4802500c2410c2e685210a4e08444de40d781ea038a052c0710149032e00d8071028503160bc8101030102fe27a8196816b06042bc81868157004c7574091834a3aca045c577010b1ad452b86ba80b31bf43ea843508424274837405184ae108479689da809713f484b400b801606fc00a801f003606ea013c6d3105e2c62005c11f0026002c07680271b3e425c1108d930096368c3308da509f6038c0b18d9a809713641108da104d202ec27d8d9b22a2035a013c027023e004c00580ed00a200d4042805902e6012c13390c70ede3c4c09c831b0aaa2c62025c0690095016609f805901f502160288221006a081c1409027218e1dac3b7875f1e26202c101808b012204e418d80850cce19940349151050e2d445b2818316cd0246759806902ca3ab2045c035204e431c3b7880b1e2604fc02c8139063603cc042cef30aaa11543184051a12e136469180690bf23b72027cedd09fa3892025ceab01163ab2013c11f002636747728221006a032c757400b8026002c0258027023e367403e8085009e005401e81a50dfa1f0404884d1097213640288d9e812300f400a86f1043e369c6d483e3036206546d5408580fa00f41f080150dfa20c43db84d92132) (ReplayFast.packedGroup 6 0x7a010c6db0b8a165c0c8401d8f6a1f4c00e400d80e6003200ec01d086a271c2e14019807a00e47d9400580e6001200ac0150011003e6bf8e630002003c0038e6a801f00240008e6b0ffa038c01b81850da6037c26c84eb089605f41e8863d0f7a0984789800f0e5e027409c400ba3520062004c0090042040c00580091afe0094736845100f2008401b802d07be049a012c00b001235fc01080370aa212f487284d9097e34840b7802c8043002400fc1731cd100663db87c100310026004801b1a0a00240df8009003e006c0058d1109a23d6425c853509b215443978d38801300240128d99004200ac6ce8d9300523412015c0e90aa235bc6c9807b226629745808d04804302ec004c025001600240748037023e425c85584d9097e008407180ff02de3ac40238ee4804334d47558ed1104e1efc06c40098016047c010800900da00dc015810b1dc900ae01b86fd0f6e0f7c077883080130024005803100550086012800b1c8a00fc0108ed0807f002c00480251c8a01d4015c0370aa2038c25e84bb09b2147c80d808903510026004800b078e00ac036915101da047c01b86f10e361bf43ea87c1007e04441ef8eed00823b92015c031005500260128ed5004a391403a800b006e2b1c37887d50e36002476880411d550026005802500123912020c26b00c206f201fceb308b63ac2018c07700ea390a015c0370359008659d906b0bf1002603a80f70011002e01f811f0002009476780211dba00ac7708edb1b3634dc12b800b086a011c6718385097e379485580870a7900ae00080251b3600842a880e91c8e34dc01580e321ca44cc25f851f035600c2015c2571dba3b3c0118edf00a61e0c3c0870b0ebe02347988ce30436017c710802701ca00aa018cde505fa183a012c5e70bb100860008eac802b005450780250042057c6958e1900763abc003801b00e60242012c0150042001c0188173004900c65078d39002a283c0af8e230076008400380710036023c37d80448053011c08280d2804b00540af81bf005200ec01880251a7900c6014803b037e01fc01280591da900a67138e1f1a26113c025402184f6038c4da86d30c860614275817c802b005400080c2802b04fc00a804d083201fc010827b1f46038c898821b008203b43fe8173037e012407f825701b21c5c3e98051086a026c2104021802a01340038c7901f6113c010811f0052198476c80431de100a6010811f1dae10d40d08eee804303ec00d8c7900fe113c01480211c5600ec01240298cc2008480e8e28802b04fc0268001002a09ec7d180e304361ff40b9811f15860abc31f844b01fe14e43b08f150096338401883e907990056003804d00fe00a43308ef5002a33b2014cd3f04ae33ac779844f023e019c7774015889e0054014404387be016a020cfa304f602040bc8041008640b2026ca0f1775012e08284350a75011e01181050245010e13d8042808b1d9c13080c0808707440eb40419f4609ec0408ac3014e0ab480c403f800239aa00cc3df1405001e7388e63000e006403f8d21003a10d485187cd0f5e3f5c016c11f1cdd00ae25e84bb010a15dc53f40298062036a00cce6d000e040c50780e9020e44cc26c80091afd004625e84bb09b20562003c0071cd1002601b8ad2800f39c47318007001227cc73680111cae00f400c40119ce600a401d80111c0500a673689f3003100460af8b808013001c736807f002200246bf80370033068c00c8dcc804f13fc25e40199a4200640124011804e01fc65f8031034600440d24027800e39b2012c07f007d001e22185e72222439404980070b8e025200bc03d15bd003e73680131cad002e21a80428003270c4f680010015003600e8058801702ac5be4005803a05d2000c00100de0032000c001001e001423c8f7c800b003c002878f00163acc7738ed500fe009c00b8e2719d200b421b80051dce421421a8d3c802f178c0cc400f80020174006c00b18f100163c7800108de3eec00284f50105002e0058001001a031c012802902d10036313800b023e04fc0068e511de239d484b84e92156155400b8eeb1db2000401585d9031203fc6768225019d00360b4909709d200040bc90ab0aaa02043138017005617640c4810101fe029c0c6807104c20c6c127866117521e1c76b819f1ce5002e00586eb0001002e0b9800b00a2003403d800f0bb203fc0208e75076e3baa020ce8b15d63c12007c07b0bb203fc5d48aeb0ff5003602880af1d9a399c7628de101f234ca005c1610002066c0f2814502aa13a427a804f01ce07c452183fb000e002c05389e704ea09e4504910a801702b40ae400182e60002002c46120ed00060008005008e27b47758047175100160068007000a000415f8d9c800b00140068007057d0016002800100d2388a002c00d000e000400282bf1dcd00160068007057e0004736800b000239b4768800d000a03b408789ed000e425c2aa90ab09d213d44e581010055001662f8c6313da3bac019800f00ea06dc5a186f1000a1edc38d87310ebe079426c8d750386048416682d505a6112c22c844d042e08641eb821b04c20f7402b8f1f040202a486d83b919ca0ccc06885610a2e1eaa006c00d002f15444f6913321ca13d404280bd026e1184213400d8002003473680010015003600089ed009a00340f289ed00d6))) (q (q (ReplayFast.packedGroup 3 0x8e5078e968043000401980291a6d006601080191b11008601a8024802f007c706400d9d3a19843c38e9f023e038c36980a501be03fc01084ff09d6112c0be89b5005a3a5c0118017001900b62a890e508c600c2011c2611d2e015402d83df1d21004608f8001006e05cc00f8e951d26395c74c83df0aaa03a40118011007600b40178e0c806f03a40b98015000242ac25f8e6b1d5a3b3c76d80471a6d00ce000801f1d29002e01d800a800f001c72d4031817a2032016ce991d2e3a540588d8880573a6474b8e951d261bb47064025806e00cc707401f8002004e0018e6b0006007c690803d00260034736401f8006) (ReplayFast.packedGroup 2 0x38fc1e58e408017006c00540058036000407680050a6a009425e40059d2e006c0008005097e12e4012c4d9005500560108003002e002400a9101004e103425f8535000a3a5a010c00900063a4a00bc0ff01c50056001800916f9002e74c80170066002c74640098002002450780151db63b3c75680211cd5)) (q (ReplayFast.packedGroup 1 0x396c72a8023003a0032001c00900062df400a8021002e006c00180090022000408f8005141e154489990e500321b6c26c84eb097e0434213844b0016) (ReplayFast.packedGroup 0 0xb980010012000c00280131cb1001600f80170006003c0048001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28643 : (runProg 6 (evenMask 217) (s28643,get4 s28643 0) p28643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h57 h67 h70 h73 h82 h85 h89 h105 h115 h118 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s28643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z4904,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1854,(R Z6237 u82 82),Z1854,Z1854⟩,⟨Z2674,(R (R Z7308 u82 82) u85 85),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1197 u85 85),Z5063,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2026,(R Z6713 u70 70),Z2026,Z2026⟩,⟨Z3031,(R Z7540 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z503,Z4358,Z503,Z503⟩,⟨(R u32 Z1431 32),Z5211,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,(R (R Z6887 u70 70) u82 82),Z2232,Z2232⟩,⟨Z3333,Z7792,Z3333,Z3333⟩⟩,⟨⟨Z658,Z4646,Z658,Z658⟩,⟨(R u32 Z1628 32),Z5875,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2401,(R Z7085 u82 82),Z2401,Z2401⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4924,Z993,Z993⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6349 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7344 u25 25) u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z308,Z4154,Z308,Z308⟩,⟨(R u96 Z1232 96),Z5089,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z6751,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3098,Z7595,Z3098,Z3098⟩⟩,⟨⟨(R Z534 u9 9),Z4422,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5249,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2273 112),(R (R (R (R Z6948 u25 25) u70 70) u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3392⟩,⟨⟨Z697,Z4730,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5994,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R (R Z7124 u25 25) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1040,Z4946,Z1040,Z1040⟩,⟨Z1955,Z6414,Z1955,Z1955⟩,⟨(R Z2838 u115 115),Z7417,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z346,Z4222,Z346,Z346⟩,⟨(R (R Z1354 u82 82) u89 89),Z5114,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2154,(R Z6796 u82 82),Z2154,Z2154⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7658 u85 85),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z586,Z4490,Z586,Z586⟩,⟨(R u96 Z1547 96),Z5287,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u105 Z2326 105),(R (R (R Z6990 u25 25) u70 70) u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3439⟩,⟨⟨Z740,Z4754,Z740,Z740⟩,⟨(R Z1761 u97 97),(R (R (R Z6058 u25 25) u70 70) u89 89),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2471 48),(R Z7167 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4010,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z2004,(R (R Z6502 u25 25) u89 89),Z2004,Z2004⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7499 u82 82),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z398,Z4286,Z398,Z398⟩,⟨Z1406,Z5160,Z1406,Z1406⟩,⟨(R Z2211 u41 41),(R (R Z6829 u25 25) u89 89),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7702 u25 25) u89 89) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z618,Z4566,Z618,Z618⟩,⟨(R u32 Z1579 32),Z5464,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R (R Z7057 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z774,Z4774,Z774,Z774⟩,⟨Z1822,Z6129,Z1822,Z1822⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),(R Z7236 u85 85),(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4908,Z941,Z941⟩,⟨Z1860,(R Z6293 u82 82),Z1860,Z1860⟩,⟨(R Z2678 u115 115),(R Z7316 u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z250,Z4106,Z250,Z250⟩,⟨Z1201,Z5068,Z1201,Z1201⟩,⟨Z2030,(R Z6725 u70 70),Z2030,Z2030⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7562 u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R Z508 u73 73),Z4374,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1445 96),Z5215,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z6892 u70 70),Z2242,Z2242⟩,Z3340⟩,⟨⟨(R Z666 u73 73),Z4674,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1632 32),(R Z5943 u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R (R Z7096 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1014,Z4929,Z1014,Z1014⟩,⟨(R Z1919 u97 97),(R (R (R Z6358 u25 25) u82 82) u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2795,(R (R (R Z7350 u25 25) u89 89) u122 122),Z2795,Z2795⟩⟩,⟨⟨Z321,Z4170,Z321,Z321⟩,⟨(R u96 Z1241 96),Z5094,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z6766,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3103,Z7628,Z3103,Z3103⟩⟩,⟨⟨Z544,Z4442,Z544,Z544⟩,⟨Z1519,Z5259,Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R Z6969 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3399⟩,⟨⟨Z716,Z4736,Z716,Z716⟩,⟨(R u96 Z1653 96),(R Z6018 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z7133,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3618⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨(R Z1063 u17 17),Z4958,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R Z1972 u70 70),(R (R (R Z6449 u25 25) u85 85) u89 89),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R Z2864 u54 54),(R (R Z7436 u25 25) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z351 u67 67),Z4238,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5138,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u105 Z2164 105),(R Z6802 u82 82),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3232 u61 61),(R Z7676 u85 85),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z593,Z4506,Z593,Z593⟩,⟨(R u96 Z1557 96),Z5304,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R Z7007 u70 70),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,Z3451⟩,⟨⟨Z746,Z4760,Z746,Z746⟩,⟨Z1770,(R Z6070 u70 70),Z1770,Z1770⟩,⟨(R u112 Z2475 112),Z7193,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3658⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4034,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1161,Z5003,Z1161,Z1161⟩,⟨Z2013,(R (R Z6525 u25 25) u89 89),Z2013,Z2013⟩,⟨Z2958,(R (R (R Z7512 u25 25) u82 82) u89 89),Z2958,Z2958⟩⟩,⟨⟨(R Z405 u70 70),Z4302,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1410 u89 89),Z5183,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2217 105),(R (R Z6835 u25 25) u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7709 u25 25) u89 89) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z633,Z4586,Z633,Z633⟩,⟨(R u96 Z1599 96),Z5592,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z7064,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3496⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4780,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨Z2628,(R (R Z7242 u25 25) u89 89),Z2628,Z2628⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4913,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1867,(R (R Z6306 u25 25) u89 89),Z1867,Z1867⟩,⟨(R u118 Z2774 118),Z7324,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z263,Z4122,Z263,Z263⟩,⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R (R Z6737 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7572 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z517,Z4390,Z517,Z517⟩,⟨(R u96 Z1452 96),Z5224,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R (R (R Z6906 u25 25) u70 70) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3373⟩,⟨⟨Z671,Z4690,Z671,Z671⟩,⟨(R u32 Z1637 32),Z5966,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2409 48),Z7103,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1024,Z4933,Z1024,Z1024⟩,⟨Z1924,(R Z6369 u82 82),Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),Z7360,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z328,Z4190,Z328,Z328⟩,⟨(R u96 Z1247 96),Z5098,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,Z6771,Z2079,Z2079⟩,⟨(R u125 Z3141 125),(R (R (R Z7637 u25 25) u85 85) u89 89),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4458,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z5263,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R (R Z6978 u70 70) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3424⟩,⟨⟨(R Z721 u70 70),Z4742,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1712,(R Z6034 u70 70),Z1712,Z1712⟩,⟨(R u48 Z2460 48),Z7141,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3633⟩⟩,⟨⟨⟨Z180,Z3978,Z180,Z180⟩,⟨Z1095,Z4963,Z1095,Z1095⟩,⟨Z1990,(R Z6458 u85 85),Z1990,Z1990⟩,⟨(R u118 Z2869 118),(R (R Z7442 u25 25) u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z359,Z4254,Z359,Z359⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨(R u105 Z2171 105),Z6809,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3236,(R (R Z7689 u25 25) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z600,Z4522,Z600,Z600⟩,⟨(R u96 Z1561 96),Z5332,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u125 (R u105 Z2338 105) 125),Z7038,(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,Z3456⟩,⟨⟨Z761,Z4764,Z761,Z761⟩,⟨(R (R Z1791 u33 33) u51 51),Z6102,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7209 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4054,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1172,Z5007,Z1172,Z1172⟩,⟨Z2017,Z6570,Z2017,Z2017⟩,⟨Z2999,(R (R (R Z7518 u25 25) u82 82) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z472,Z4318,Z472,Z472⟩,⟨(R u32 Z1414 32),Z5193,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,(R Z6845 u122 122),Z2224,Z2224⟩,⟨Z3319,(R (R Z7721 u25 25) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z640 u9 9),Z4606,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1603 96),Z5712,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z7072,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3503⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4794,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,(R Z6178 u82 82),Z1845,Z1845⟩,⟨Z2648,Z7253,Z2648,Z2648⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4919,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1871,Z6314,Z1871,Z1871⟩,⟨(R u118 Z2778 118),(R (R (R Z7332 u25 25) u85 85) u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z270,Z4138,Z270,Z270⟩,⟨(R u32 Z1218 32),Z5080,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z6744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,(R (R Z7582 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z522,Z4406,Z522,Z522⟩,⟨Z1463,Z5230,Z1463,Z1463⟩,⟨(R u48 Z2259 48),(R Z6936 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3380⟩,⟨⟨Z679,Z4714,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5977,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R (R Z7118 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1036 u82 82),Z4939,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1948 u54 54),(R Z6402 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2833,Z7386,Z2833,Z2833⟩⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨Z1324,Z5107,Z1324,Z1324⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z6782 u25 25) u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7644 u85 85),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4474,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5267,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R (R (R Z6984 u25 25) u70 70) u89 89),Z2310,Z2310⟩,Z3433⟩,⟨⟨Z736,Z4749,Z736,Z736⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6046 u70 70) u82 82),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z7149 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3642⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,⟨Z1107,Z4971,Z1107,Z1107⟩,⟨Z1997,(R (R Z6494 u25 25) u89 89),Z1997,Z1997⟩,⟨(R u118 Z2878 118),(R Z7491 u82 82),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z379,Z4270,Z379,Z379⟩,⟨(R Z1383 u25 25),Z5146,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2189,Z6816,Z2189,Z2189⟩,⟨(R u125 Z3252 125),(R (R Z7695 u25 25) u89 89),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z613,Z4542,Z613,Z613⟩,⟨(R u32 Z1575 32),Z5379,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z7051,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3464⟩,⟨⟨Z765,Z4769,Z765,Z765⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6118,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2484 112),Z7221,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4070,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,Z5059,Z1191,Z1191⟩,⟨Z2022,Z6606,Z2022,Z2022⟩,⟨Z3009,(R Z7525 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z484 u9 9),Z4338,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1424 32),Z5202,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2228 105),Z6857,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3325,(R Z7745 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z648,Z4630,Z648,Z648⟩,⟨(R u96 Z1607 96),Z5743,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z7079 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3510⟩,⟨⟨Z894,Z4805,Z894,Z894⟩,⟨Z1850,Z6197,Z1850,Z1850⟩,⟨Z2670,(R Z7280 u122 122),Z2670,Z2670⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4905,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1856,(R (R Z6250 u25 25) u89 89),Z1856,Z1856⟩,⟨(R Z2675 u115 115),(R (R (R Z7309 u25 25) u82 82) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z4094,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u85 85),Z5064,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2027,(R (R Z6717 u70 70) u82 82),Z2027,Z2027⟩,⟨Z3032,(R Z7542 u82 82),Z3032,Z3032⟩⟩,⟨⟨Z504,Z4362,Z504,Z504⟩,⟨(R u32 Z1432 32),Z5212,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,(R (R Z6889 u70 70) u85 85),Z2234,Z2234⟩,⟨Z3335,Z7813,Z3335,Z3335⟩⟩,⟨⟨Z659,Z4650,Z659,Z659⟩,⟨(R u32 Z1629 32),(R Z5879 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z7089 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z4926,Z999,Z999⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6350 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7345 u25 25) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z309,Z4158,Z309,Z309⟩,⟨(R u96 Z1235 96),Z5091,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z6753 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3099 u122 122),Z7603,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z535 u9 9),Z4430,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u125 Z1502 125),Z5250,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2274 112),(R (R Z6951 u70 70) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3394⟩,⟨⟨Z703,Z4733,Z703,Z703⟩,⟨(R u96 Z1650 96),Z6005,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7125 u25 25) u89 89) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3615⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R Z1041 u82 82),Z4953,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u118 Z1956 118),Z6425,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7423 u25 25) u85 85) u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4226,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5116,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2156,(R Z6797 u82 82),Z2156,Z2156⟩,⟨(R Z3184 u54 54),(R Z7661 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z588,Z4494,Z588,Z588⟩,⟨(R u96 Z1548 96),Z5293,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6993 u70 70),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,Z3445⟩,⟨⟨Z741,Z4757,Z741,Z741⟩,⟨(R Z1762 u97 97),(R Z6061 u70 70),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2472 112),Z7168,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3653⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4014,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1149,Z4993,Z1149,Z1149⟩,⟨Z2006,(R (R Z6503 u25 25) u89 89),Z2006,Z2006⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z401 u70 70),Z4290,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1407 u89 89),Z5167,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2212 u41 41),(R (R Z6830 u25 25) u89 89),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7703 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z621,Z4574,Z621,Z621⟩,⟨(R u32 Z1580 32),Z5537,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),Z7059,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z775,Z4775,Z775,Z775⟩,⟨Z1828,Z6133,Z1828,Z1828⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7238 u25 25) u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z4910,Z942,Z942⟩,⟨Z1863,(R Z6294 u82 82),Z1863,Z1863⟩,⟨(R u118 Z2771 118),(R Z7318 u82 82),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z257,Z4110,Z257,Z257⟩,⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z6732,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7564 u82 82) u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z509 u73 73),Z4378,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1446 96),Z5216,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6895 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3352⟩,⟨⟨(R Z667 u73 73),Z4678,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1633 32),(R Z5954 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z7098,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1015,Z4930,Z1015,Z1015⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6361 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2796,(R (R Z7351 u25 25) u89 89),Z2796,Z2796⟩⟩,⟨⟨Z322,Z4178,Z322,Z322⟩,⟨(R u96 Z1242 96),Z5095,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R Z6768 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3104 u122 122),(R (R (R Z7633 u25 25) u85 85) u89 89),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨(R u32 Z1520 32),Z5260,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R (R (R (R Z6971 u25 25) u70 70) u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3412⟩,⟨⟨(R Z718 u70 70),Z4737,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1655 96),(R Z6029 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),Z7135,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨(R (R Z1065 u17 17) u53 53),Z4959,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1977,(R (R (R Z6450 u25 25) u85 85) u89 89),Z1977,Z1977⟩,⟨Z2865,(R (R Z7438 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨(R Z352 u67 67),Z4242,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1359 u82 82) u122 122),Z5139,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u105 Z2166 105),(R Z6804 u82 82),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R Z3233 u61 61),(R Z7683 u85 85),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z594,Z4510,Z594,Z594⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2334 105),(R Z7014 u70 70),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3452⟩,⟨⟨Z747,Z4761,Z747,Z747⟩,⟨(R Z1787 u33 33),(R Z6077 u70 70),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2476 112),(R Z7202 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3660⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,⟨Z1164,Z5004,Z1164,Z1164⟩,⟨Z2014,(R (R Z6527 u25 25) u89 89),Z2014,Z2014⟩,⟨Z2959,(R (R (R Z7513 u25 25) u82 82) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1411,Z5184,Z1411,Z1411⟩,⟨(R u105 Z2218 105),(R (R (R Z6836 u25 25) u89 89) u122 122),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7710 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z634,Z4590,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5603,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z7066,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3498⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4782,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1837,Z6153,Z1837,Z1837⟩,⟨Z2645,(R (R Z7244 u25 25) u89 89),Z2645,Z2645⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,Z4915,Z967,Z967⟩,⟨Z1868,(R (R Z6307 u25 25) u89 89),Z1868,Z1868⟩,⟨(R u118 Z2775 118),Z7326,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z267,Z4126,Z267,Z267⟩,⟨(R u32 Z1212 32),Z5074,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z6738,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,(R (R Z7578 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z518,Z4394,Z518,Z518⟩,⟨(R u96 Z1456 96),Z5225,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z6921 u25 25) u70 70) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3375⟩,⟨⟨Z676,Z4694,Z676,Z676⟩,⟨(R u32 Z1639 32),Z5970,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z4934,Z1025,Z1025⟩,⟨Z1929,(R Z6370 u82 82),Z1929,Z1929⟩,⟨Z2821,Z7364,Z2821,Z2821⟩⟩,⟨⟨Z329,Z4194,Z329,Z329⟩,⟨Z1250,Z5100,Z1250,Z1250⟩,⟨(R u105 Z2110 105),Z6773,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u125 Z3147 125),(R (R (R Z7639 u25 25) u85 85) u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4462,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),Z5264,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2292,(R (R Z6980 u70 70) u85 85),Z2292,Z2292⟩,Z3425⟩,⟨⟨(R Z723 u70 70),Z4743,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1723,(R Z6037 u70 70),Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R Z7142 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3635⟩⟩,⟨⟨⟨Z181,Z3982,Z181,Z181⟩,⟨Z1096,Z4968,Z1096,Z1096⟩,⟨Z1992,(R Z6462 u85 85),Z1992,Z1992⟩,⟨(R u118 Z2870 118),(R Z7458 u122 122),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z374,Z4258,Z374,Z374⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2177,Z6810,Z2177,Z2177⟩,⟨(R u125 Z3248 125),(R (R Z7691 u25 25) u89 89),(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z601,Z4530,Z601,Z601⟩,⟨Z1572,Z5345,Z1572,Z1572⟩,⟨(R u105 Z2339 105),(R (R Z7042 u25 25) u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3460⟩,⟨⟨Z762,Z4765,Z762,Z762⟩,⟨Z1796,Z6110,Z1796,Z1796⟩,⟨(R u112 Z2480 112),(R (R Z7212 u82 82) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4058,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1173,Z5030,Z1173,Z1173⟩,⟨Z2019,Z6577,Z2019,Z2019⟩,⟨(R u57 Z3003 57),(R (R (R (R Z7519 u25 25) u82 82) u89 89) u122 122),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z475,Z4322,Z475,Z475⟩,⟨(R u32 Z1418 32),Z5195,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,Z6846,Z2225,Z2225⟩,⟨Z3321,(R (R (R Z7727 u25 25) u89 89) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R Z644 u9 9),Z4610,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1604 96),Z5720,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z7073,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3505⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4799,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1846,(R Z6186 u85 85),Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7254 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨Z1873,Z6317,Z1873,Z1873⟩,⟨(R u118 Z2780 118),(R Z7337 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z272,Z4142,Z272,Z272⟩,⟨(R u32 Z1219 32),Z5082,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R Z6745 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R (R Z7584 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z529,Z4410,Z529,Z529⟩,⟨Z1466,Z5235,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R Z6937 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3384⟩,⟨⟨Z680,Z4718,Z680,Z680⟩,⟨(R u96 Z1645 96),Z5978,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z7119 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1037 u82 82),Z4940,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1950 u54 54),(R Z6404 u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7400 u25 25) u82 82) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z336,Z4210,Z336,Z336⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z6793 u82 82),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),(R Z7654 u85 85),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩⟩,⟨⟨Z565,Z4478,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5272,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2316 u41 41) u61 61),(R (R (R Z6986 u25 25) u70 70) u89 89),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,Z3434⟩,⟨⟨Z737,Z4751,Z737,Z737⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6048 u70 70) u82 82),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z7150,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3644⟩⟩,⟨⟨⟨Z185,Z3998,Z185,Z185⟩,⟨(R Z1119 u54 54),Z4972,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1999,(R (R Z6497 u25 25) u89 89),Z1999,Z1999⟩,⟨(R u118 Z2882 118),(R Z7492 u82 82),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z385,Z4274,Z385,Z385⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2198,(R (R (R Z6818 u25 25) u85 85) u89 89),Z2198,Z2198⟩,⟨Z3254,(R (R Z7697 u25 25) u89 89),Z3254,Z3254⟩⟩,⟨⟨Z614,Z4546,Z614,Z614⟩,⟨(R u32 Z1576 32),Z5416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R Z7054 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨Z771,Z4770,Z771,Z771⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6122 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R Z7224 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨Z2023,Z6614,Z2023,Z2023⟩,⟨(R u57 Z3012 57),(R Z7527 u82 82),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z497,Z4342,Z497,Z497⟩,⟨(R u32 Z1425 32),Z5203,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2229 105),Z6870,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3326,Z7764,Z3326,Z3326⟩⟩,⟨⟨Z652,Z4634,Z652,Z652⟩,⟨(R u96 Z1608 96),Z5744,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z7082 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3512⟩,⟨⟨Z895,Z4816,Z895,Z895⟩,⟨Z1851,Z6198,Z1851,Z1851⟩,⟨Z2671,(R (R Z7296 u25 25) u89 89),Z2671,Z2671⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3794,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z908 u17 17) u50 50),Z4906,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1857,Z6253,Z1857,Z1857⟩,⟨(R Z2676 u115 115),(R Z7311 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z4098,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,Z5065,Z1199,Z1199⟩,⟨Z2028,(R Z6718 u70 70),Z2028,Z2028⟩,⟨Z3035,(R Z7553 u82 82),Z3035,Z3035⟩⟩,⟨⟨(R Z506 u73 73),Z4366,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1440 96),Z5213,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,(R (R (R Z6890 u25 25) u70 70) u89 89),Z2235,Z2235⟩,⟨Z3337,(R Z7815 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z660,Z4666,Z660,Z660⟩,⟨(R u32 Z1630 32),Z5895,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2403 48),(R Z7091 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z4927,Z1005,Z1005⟩,⟨Z1899,(R (R Z6354 u82 82) u85 85),Z1899,Z1899⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7347 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z310,Z4162,Z310,Z310⟩,⟨(R u96 Z1236 96),Z5092,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6758,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3100 u122 122),Z7619,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z537,Z4434,Z537,Z537⟩,⟨(R u125 Z1508 125),Z5253,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2275 112),(R (R Z6955 u70 70) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3395⟩,⟨⟨Z704,Z4734,Z704,Z704⟩,⟨(R u96 Z1651 96),Z6006,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R (R Z7126 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3616⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨Z1044,Z4956,Z1044,Z1044⟩,⟨(R u118 Z1958 118),Z6426,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2840,(R (R Z7434 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u67 67),Z4230,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5127,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R Z2159 u41 41),(R Z6798 u82 82),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u125 (R u118 Z3193 118) 125),(R Z7665 u85 85),(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨Z590,Z4498,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5298,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2328 105),(R Z7003 u70 70),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3446⟩,⟨⟨Z742,Z4758,Z742,Z742⟩,⟨(R Z1763 u97 97),(R Z6065 u70 70),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z7177 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3654⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4018,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1155,Z4994,Z1155,Z1155⟩,⟨Z2009,(R (R Z6510 u25 25) u89 89),Z2009,Z2009⟩,⟨(R u57 Z2950 57),(R (R Z7506 u82 82) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z403 u70 70),Z4294,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R Z1408 u89 89),Z5173,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2213 u41 41),(R (R Z6831 u25 25) u89 89),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7706 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z622,Z4578,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5559,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),Z7060,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨Z777,Z4777,Z777,Z777⟩,⟨Z1831,Z6134,Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R (R Z7239 u25 25) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3823,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R (R Z959 u17 17) u51 51),Z4911,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1865,(R Z6302 u85 85),Z1865,Z1865⟩,⟨(R u118 Z2772 118),(R (R Z7321 u25 25) u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z261,Z4114,Z261,Z261⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),(R Z6734 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7567 u25 25) u85 85) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z510 u73 73),Z4382,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1450 96),Z5217,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6897 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3359⟩,⟨⟨(R Z669 u73 73),Z4682,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1634 32),Z5958,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z7099,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1021,Z4931,Z1021,Z1021⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6365 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2797,Z7353,Z2797,Z2797⟩⟩,⟨⟨Z323,Z4182,Z323,Z323⟩,⟨(R u96 Z1244 96),Z5096,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z6769,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u125 Z3134 125),(R (R (R Z7634 u25 25) u85 85) u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z548,Z4450,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5261,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R (R Z6972 u70 70) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3417⟩,⟨⟨(R Z719 u70 70),Z4738,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1656 96),(R Z6030 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z7137,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3620⟩⟩,⟨⟨⟨Z178,Z3886,Z178,Z178⟩,⟨(R (R Z1067 u17 17) u53 53),Z4960,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1987,(R (R (R Z6451 u25 25) u85 85) u89 89),Z1987,Z1987⟩,⟨(R Z2866 u54 54),(R (R Z7440 u25 25) u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨Z1360,Z5140,Z1360,Z1360⟩,⟨(R u105 Z2167 105),(R (R Z6807 u25 25) u89 89),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3234 u61 61),(R (R Z7685 u85 85) u122 122),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z595,Z4514,Z595,Z595⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 Z2335 125),(R Z7025 u70 70),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3454⟩,⟨⟨Z748,Z4762,Z748,Z748⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6078 u70 70),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z7204 u25 25) u82 82) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4046,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,Z5005,Z1165,Z1165⟩,⟨Z2015,Z6538,Z2015,Z2015⟩,⟨Z2962,(R (R (R Z7514 u25 25) u82 82) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z470,Z4310,Z470,Z470⟩,⟨(R Z1412 u89 89),Z5185,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u105 Z2219 105),(R (R Z6837 u25 25) u89 89),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7719 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z638,Z4594,Z638,Z638⟩,⟨(R u96 Z1601 96),Z5658,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z7068 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4784,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,(R Z6158 u122 122),Z1843,Z1843⟩,⟨Z2646,(R (R (R Z7245 u25 25) u89 89) u122 122),Z2646,Z2646⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4916,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1869,Z6309,Z1869,Z1869⟩,⟨(R u118 Z2776 118),Z7328,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z268,Z4130,Z268,Z268⟩,⟨(R u32 Z1215 32),Z5075,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z6739,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3075,(R (R Z7579 u25 25) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z519,Z4398,Z519,Z519⟩,⟨(R u96 Z1457 96),Z5226,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6928 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3376⟩,⟨⟨Z677,Z4706,Z677,Z677⟩,⟨(R u32 Z1642 32),(R Z5973 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z7109 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,Z4935,Z1034,Z1034⟩,⟨Z1931,(R Z6378 u82 82),Z1931,Z1931⟩,⟨Z2822,Z7371,Z2822,Z2822⟩⟩,⟨⟨Z330,Z4198,Z330,Z330⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6775,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),(R (R (R (R Z7640 u25 25) u85 85) u89 89) u122 122),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4466,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5265,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R (R (R Z6982 u25 25) u70 70) u89 89),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z724,Z4745,Z724,Z724⟩,⟨Z1725,(R Z6041 u70 70),Z1725,Z1725⟩,⟨(R u48 Z2462 48),Z7143,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3639⟩⟩,⟨⟨⟨Z182,Z3986,Z182,Z182⟩,⟨Z1100,Z4969,Z1100,Z1100⟩,⟨Z1993,(R (R Z6482 u85 85) u122 122),Z1993,Z1993⟩,⟨Z2872,(R (R Z7489 u82 82) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z377,Z4262,Z377,Z377⟩,⟨Z1379,Z5144,Z1379,Z1379⟩,⟨Z2180,Z6812,Z2180,Z2180⟩,⟨(R u125 Z3249 125),(R (R Z7693 u25 25) u89 89),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z605,Z4534,Z605,Z605⟩,⟨(R u32 Z1573 32),Z5357,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 (R u105 Z2340 105) 125),Z7049,(R u125 (R u105 Z2340 105) 125),(R u125 (R u105 Z2340 105) 125)⟩,Z3462⟩,⟨⟨Z763,Z4767,Z763,Z763⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6113 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7216 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨Z2020,Z6585,Z2020,Z2020⟩,⟨Z3005,(R (R (R Z7520 u25 25) u82 82) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z478,Z4330,Z478,Z478⟩,⟨(R u32 Z1419 32),Z5196,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2226 105),Z6850,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3322,(R (R Z7728 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z646,Z4618,Z646,Z646⟩,⟨(R u96 Z1605 96),Z5727,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z7074,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4803,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1847,(R Z6188 u85 85),Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),Z7259,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z4922,Z990,Z990⟩,⟨Z1880,Z6318,Z1880,Z1880⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7339 u85 85),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5083,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z6746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3087,(R (R (R Z7585 u25 25) u89 89) u122 122),Z3087,Z3087⟩⟩,⟨⟨Z531,Z4414,Z531,Z531⟩,⟨Z1480,Z5241,Z1480,Z1480⟩,⟨(R u48 Z2261 48),(R Z6938 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385⟩,⟨⟨Z694,Z4722,Z694,Z694⟩,⟨(R u96 Z1646 96),(R Z5982 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R (R Z7120 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1038 u82 82),Z4941,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1951,Z6409,Z1951,Z1951⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7412 u25 25) u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z340,Z4214,Z340,Z340⟩,⟨(R Z1330 u25 25),Z5110,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z6794 u82 82) u85 85),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7656 u85 85),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨Z567,Z4482,Z567,Z567⟩,⟨(R u32 Z1535 32),Z5280,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R (R Z6988 u25 25) u70 70) u89 89),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3436⟩,⟨⟨Z738,Z4752,Z738,Z738⟩,⟨Z1749,(R Z6050 u70 70),Z1749,Z1749⟩,⟨(R u48 Z2468 48),Z7159,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3645⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,⟨(R Z1121 u54 54),Z4979,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2001,(R (R Z6498 u25 25) u89 89),Z2001,Z2001⟩,⟨Z2885,(R Z7495 u82 82),Z2885,Z2885⟩⟩,⟨⟨Z386,Z4278,Z386,Z386⟩,⟨Z1395,Z5148,Z1395,Z1395⟩,⟨Z2207,(R Z6821 u85 85),Z2207,Z2207⟩,⟨Z3262,(R (R Z7699 u25 25) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z616,Z4550,Z616,Z616⟩,⟨(R u32 Z1577 32),Z5455,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),Z7055,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨Z772,Z4771,Z772,Z772⟩,⟨Z1818,(R (R Z6126 u25 25) u89 89),Z1818,Z1818⟩,⟨(R u112 Z2487 112),(R (R (R Z7227 u25 25) u85 85) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4078,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1195 u85 85),Z5061,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2024,(R Z6617 u122 122),Z2024,Z2024⟩,⟨(R u57 Z3015 57),(R Z7529 u82 82),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z498,Z4346,Z498,Z498⟩,⟨(R u32 Z1426 32),Z5208,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2230 105),Z6872,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3327,Z7783,Z3327,Z3327⟩⟩,⟨⟨Z653,Z4638,Z653,Z653⟩,⟨Z1624,Z5745,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R (R Z7083 u82 82) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3514⟩,⟨⟨Z897,Z4854,Z897,Z897⟩,⟨Z1852,Z6202,Z1852,Z1852⟩,⟨Z2672,Z7298,Z2672,Z2672⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4907,Z936,Z936⟩,⟨Z1859,Z6261,Z1859,Z1859⟩,⟨(R Z2677 u115 115),(R Z7314 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4102,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1200 u85 85),Z5067,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2029,(R (R (R Z6720 u25 25) u70 70) u89 89),Z2029,Z2029⟩,⟨Z3044,(R Z7555 u82 82),Z3044,Z3044⟩⟩,⟨⟨(R Z507 u73 73),Z4370,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1444 96),Z5214,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,(R Z6891 u70 70),Z2240,Z2240⟩,⟨Z3339,Z7838,Z3339,Z3339⟩⟩,⟨⟨(R Z665 u73 73),Z4670,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1631 32),(R Z5907 u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),(R Z7093 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1010,Z4928,Z1010,Z1010⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z6357 u25 25) u82 82) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2787,(R (R Z7349 u25 25) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z320,Z4166,Z320,Z320⟩,⟨(R u96 Z1238 96),Z5093,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R Z6765 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3101 u122 122),Z7621,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z538 u9 9),Z4438,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5258,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z6960 u25 25) u70 70) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3397⟩,⟨⟨Z707,Z4735,Z707,Z707⟩,⟨(R u96 Z1652 96),Z6014,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7131,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3617⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨Z1050,Z4957,Z1050,Z1050⟩,⟨(R u118 Z1962 118),Z6433,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2862 u54 54),(R (R Z7435 u25 25) u89 89),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R Z349 u67 67),Z4234,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5133,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2162,(R Z6800 u82 82),Z2162,Z2162⟩,⟨Z3211,(R Z7674 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z591,Z4502,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2332 105),(R Z7005 u70 70),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3449⟩,⟨⟨Z745,Z4759,Z745,Z745⟩,⟨Z1765,(R Z6066 u70 70),Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R Z7185 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3656⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4026,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1160,Z5002,Z1160,Z1160⟩,⟨Z2010,(R (R (R Z6522 u25 25) u89 89) u122 122),Z2010,Z2010⟩,⟨(R u57 Z2956 57),(R (R Z7510 u82 82) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z404,Z4298,Z404,Z404⟩,⟨(R Z1409 u89 89),Z5178,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2214,(R (R Z6833 u25 25) u89 89),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7708 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z628,Z4582,Z628,Z628⟩,⟨(R u32 Z1582 32),Z5563,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z7062,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4779,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7240 u25 25) u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R (R Z960 u17 17) u51 51),Z4912,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1866,(R (R Z6305 u25 25) u89 89),Z1866,Z1866⟩,⟨(R u118 Z2773 118),Z7323,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z262,Z4118,Z262,Z262⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6735,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7569 u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z512,Z4386,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5218,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R (R Z6903 u70 70) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3372⟩,⟨⟨(R Z670 u73 73),Z4686,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),Z5962,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z7101,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6366 u82 82),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2807,Z7356,Z2807,Z2807⟩⟩,⟨⟨Z326,Z4186,Z326,Z326⟩,⟨(R u96 Z1245 96),Z5097,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z6770,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u125 Z3135 125),(R (R (R Z7635 u25 25) u85 85) u89 89),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z557,Z4454,Z557,Z557⟩,⟨(R u32 Z1522 32),Z5262,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R (R Z6973 u70 70) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3420⟩,⟨⟨Z720,Z4740,Z720,Z720⟩,⟨(R u96 Z1658 96),(R Z6033 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z7139,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,⟨(R (R Z1068 u17 17) u53 53),Z4961,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1989,(R (R (R Z6452 u25 25) u85 85) u89 89),Z1989,Z1989⟩,⟨(R u118 Z2867 118),(R (R (R Z7441 u25 25) u89 89) u122 122),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨Z1368,Z5141,Z1368,Z1368⟩,⟨(R u105 Z2169 105),Z6808,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R Z3235 u61 61),(R (R Z7688 u25 25) u89 89),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R u96 Z1560 96),Z5311,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u125 Z2337 125),(R Z7032 u70 70),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3455⟩,⟨⟨Z749,Z4763,Z749,Z749⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6090 u70 70) u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z7205 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4050,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨Z2016,Z6569,Z2016,Z2016⟩,⟨Z2965,(R (R (R Z7516 u25 25) u82 82) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2223,Z6842,Z2223,Z2223⟩,⟨Z3317,(R (R (R Z7720 u25 25) u89 89) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R Z639 u9 9),Z4598,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1602 96),Z5681,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3501⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4785,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,Z6174,Z1844,Z1844⟩,⟨Z2647,(R (R Z7246 u25 25) u89 89),Z2647,Z2647⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4917,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1870,Z6313,Z1870,Z1870⟩,⟨(R u118 Z2777 118),Z7330,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z269,Z4134,Z269,Z269⟩,⟨(R u32 Z1216 32),Z5077,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z6742,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,(R (R Z7580 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z520,Z4402,Z520,Z520⟩,⟨(R u96 Z1458 96),Z5228,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6935 u25 25) u70 70) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3378⟩,⟨⟨Z678,Z4710,Z678,Z678⟩,⟨(R u96 Z1643 96),(R Z5974 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z7114 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1035,Z4936,Z1035,Z1035⟩,⟨Z1933,(R Z6386 u82 82),Z1933,Z1933⟩,⟨Z2823,Z7384,Z2823,Z2823⟩⟩,⟨⟨Z334,Z4202,Z334,Z334⟩,⟨Z1321,Z5105,Z1321,Z1321⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6777,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z563 u67 67),Z4470,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z5266,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2304,(R (R (R Z6983 u25 25) u70 70) u89 89),Z2304,Z2304⟩,Z3432⟩,⟨⟨Z735,Z4746,Z735,Z735⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6042 u70 70),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2464 48),Z7148,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3641⟩⟩,⟨⟨⟨Z183,Z3990,Z183,Z183⟩,⟨Z1101,Z4970,Z1101,Z1101⟩,⟨Z1996,(R Z6486 u85 85),Z1996,Z1996⟩,⟨Z2876,(R (R (R Z7490 u25 25) u82 82) u89 89),Z2876,Z2876⟩⟩,⟨⟨Z378,Z4266,Z378,Z378⟩,⟨Z1380,Z5145,Z1380,Z1380⟩,⟨(R Z2188 u122 122),Z6814,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u125 Z3250 125),(R (R (R Z7694 u25 25) u89 89) u122 122),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z606,Z4538,Z606,Z606⟩,⟨(R u32 Z1574 32),Z5368,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 Z2341 125),(R Z7050 u122 122),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3463⟩,⟨⟨Z764,Z4768,Z764,Z764⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6114 u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2483 112),Z7217,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4066,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨Z3006,(R Z7523 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R Z481 u9 9),Z4334,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1420 32),Z5197,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2227 105),Z6852,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3323,(R (R (R Z7730 u25 25) u89 89) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z647,Z4626,Z647,Z647⟩,⟨(R u96 Z1606 96),Z5733,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z7078,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3509⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4804,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,(R (R Z6190 u25 25) u89 89),Z1848,Z1848⟩,⟨Z2669,(R Z7262 u122 122),Z2669,Z2669⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z4923,Z992,Z992⟩,⟨(R (R Z1894 u33 33) u53 53),Z6326,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7343 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z305,Z4150,Z305,Z305⟩,⟨(R u96 Z1229 96),Z5088,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R Z6750 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3088,(R (R Z7586 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z533 u9 9),Z4418,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R (R Z1488 u25 25) u61 61),Z5247,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨(R u112 Z2269 112),(R Z6940 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3386⟩,⟨⟨Z695,Z4726,Z695,Z695⟩,⟨(R u96 Z1648 96),(R (R Z5986 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R (R Z7122 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩⟩,⟨⟨⟨Z113,Z3879,Z113,Z113⟩,⟨(R Z1039 u82 82),Z4945,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u118 Z1953 118),Z6413,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7414,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z341,Z4218,Z341,Z341⟩,⟨Z1333,Z5111,Z1333,Z1333⟩,⟨Z2136,(R (R (R Z6795 u25 25) u82 82) u89 89),Z2136,Z2136⟩,⟨(R (R Z3180 u54 54) u61 61),(R (R Z7657 u85 85) u122 122),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z579,Z4486,Z579,Z579⟩,⟨(R u96 Z1546 96),Z5286,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2319 u61 61),(R (R (R (R Z6989 u25 25) u70 70) u89 89) u122 122),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3437⟩,⟨⟨Z739,Z4753,Z739,Z739⟩,⟨(R Z1760 u97 97),(R (R Z6054 u70 70) u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2469 48),Z7161,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3649⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4980,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2002,(R (R Z6501 u25 25) u89 89),Z2002,Z2002⟩,⟨Z2891,(R Z7497 u82 82),Z2891,Z2891⟩⟩,⟨⟨Z389,Z4282,Z389,Z389⟩,⟨Z1396,Z5152,Z1396,Z1396⟩,⟨Z2209,(R Z6823 u85 85),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7701 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z617,Z4558,Z617,Z617⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z7056 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3488⟩,⟨⟨Z773,Z4773,Z773,Z773⟩,⟨Z1821,(R (R Z6127 u25 25) u89 89),Z1821,Z1821⟩,⟨(R u113 Z2510 113),(R Z7228 u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4082,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1196 u85 85),Z5062,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2025,(R Z6618 u122 122),Z2025,Z2025⟩,⟨Z3018,(R Z7537 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z501,Z4354,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5209,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2231 105),(R Z6886 u70 70),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3328,Z7785,Z3328,Z3328⟩⟩,⟨⟨Z654,Z4642,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5746,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7084 u25 25) u82 82) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3515⟩,⟨⟨Z900,Z4859,Z900,Z900⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨Z2673,(R Z7307 u82 82),Z2673,Z2673⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28643 ok28643)
