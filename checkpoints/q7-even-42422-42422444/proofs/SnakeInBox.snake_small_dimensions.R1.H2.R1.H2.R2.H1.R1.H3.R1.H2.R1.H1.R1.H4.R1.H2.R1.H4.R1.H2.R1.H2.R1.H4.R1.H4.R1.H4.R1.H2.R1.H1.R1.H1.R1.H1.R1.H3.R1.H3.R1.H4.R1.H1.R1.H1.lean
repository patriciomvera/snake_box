import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39944 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3277079) (lf 108856349179924) (lf 1138823)) (node (lf 59926672416811) (lf 9371702677753190219800) (lf 909835984567877702) (lf 59926672416811)) (node (lf 128107132035271) (lf 9371783759039157452854) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114587351) (lf 10805526578) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911367) (lf 3506497) (lf 8560054944608236683286) (lf 96217938911367)) (node (lf 64325524299827) (lf 9150666008041444212760) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858300559) (lf 9372026963314640552008) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925291) (lf 111055640625160) (lf 1925291) (lf 1925291))) (node (node (lf 972878685320454294) (lf 3441009) (lf 882790197547794458) (lf 972878685320454294)) (node (lf 34638576050203) (lf 6862945487022662680606) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771155) (lf 17247387656) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641320629) (lf 1107993268392067080) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7010483411371519295630) (lf 9297843639466133225488) (lf 7748524317148222898218) (lf 7010483411371519295630)) (node (lf 1056831) (lf 7896107275837910876200) (lf 1056831) (lf 1056831)) (node (lf 67626206978075) (lf 1044923634303172630) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 7748515294555805351950) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 909835981346619412) (lf 13356032135)) (node (lf 1941677) (lf 9371729699350954491928) (lf 1941677) (lf 1941677)) (node (lf 1486246157188956235) (lf 9150566945342316298294) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1827033) (lf 1157560357452955718) (lf 1827033) (lf 1827033))) (node (node (lf 10035389090458612408334) (lf 3244363) (lf 8560172038198548529174) (lf 10035389090458612408334)) (node (lf 30239992635415) (lf 8043492070646436053020) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091597) (lf 747682203089190920) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120407060603027) (lf 3449251) (lf 1107970178916728858) (lf 120407060603027)) (node (lf 104466155389082) (lf 9150404802561591132190) (lf 104466155389082) (lf 104466155389082)) (node (lf 65426781003799) (lf 1157507577135939598) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 129750560243720) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12081004712) (lf 9297996761853464100880) (lf 9076861027243566923818) (lf 12081004712)) (node (lf 1515697) (lf 9372080988917983051816) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 891801247240732698) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204125884) (lf 1062927585573175310) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1663115) (lf 3195179) (lf 1062977062656868372) (lf 1663115)) (node (lf 11745452175) (lf 9297978751853001097240) (lf 11745452175) (lf 11745452175)) (node (lf 51132458688581) (lf 9371864826031473524794) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925315) (lf 1157554862176436328) (lf 1925315) (lf 1925315))) (node (node (lf 5704491029) (lf 3391829) (lf 9002956946363166375958) (lf 5704491029)) (node (lf 1107989974287310998) (lf 9371756723147742019612) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14027399313) (lf 9150666044325327929434) (lf 14027399313) (lf 14027399313)) (node (lf 15772278959) (lf 909818389160312840) (lf 15772278959) (lf 15772278959))) (node (node (lf 1286173) (lf 3359103) (lf 91267652796454) (lf 1286173)) (node (lf 12685058221) (lf 9371864810638310735902) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068487) (lf 91270269943828) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 6272568603073497448462) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100066833784966) (lf 7600761203478323494936) (lf 108859839004722) (lf 100066833784966)) (node (lf 1459212463857270853) (lf 9298140892434703007788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820749) (lf 141298384650278) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 84665750994964) (lf 1056889) (lf 1056889)))) (node (node (node (lf 94568470151306) (lf 3309875) (lf 9076491721079005593622) (lf 94568470151306)) (node (lf 11879702697) (lf 9150485864056349065240) (lf 11879702697) (lf 11879702697)) (node (lf 15906513101) (lf 9298276008120105762874) (lf 15906513101) (lf 15906513101)) (node (lf 136355549880520) (lf 747675606019325960) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 118209782145171) (lf 3162467) (lf 7748398207562563272730) (lf 118209782145171)) (node (lf 12416639129) (lf 9371864809538799108124) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 17247977505) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175145169) (lf 93466675986440) (lf 16175145169) (lf 16175145169))) (node (node (lf 52228882915351) (lf 878304192388087836) (lf 891806189405749290) (lf 52228882915351)) (node (lf 8523341871) (lf 8855220874082240544808) (lf 8523341871) (lf 8523341871)) (node (lf 5973286937) (lf 129753177489428) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 747675611656667150) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32438747504683) (lf 9297870665461944008728) (lf 891820486546735172) (lf 32438747504683)) (node (lf 963883583378350274) (lf 8855401021365870575662) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826911) (lf 1157552658992398378) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1044926379994693652) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 129749620244500) (lf 1597579)) (node (lf 1351139265865949226) (lf 7895981166252251250712) (lf 945866980610162762) (lf 1351139265865949226)) (node (lf 8560262142083443769540) (lf 9298077847537477845046) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114587295) (lf 1157540566109143108) (lf 17114587295) (lf 17114587295))) (node (node (lf 6420178585566483398790) (lf 3293509) (lf 765694408212693014) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 9372080980121890029592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893198023) (lf 8855401037858544992332) (lf 13893198023) (lf 13893198023)) (node (lf 68726792478765) (lf 135247849226248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 32437673631771) (lf 3539313) (lf 9002902905366661087258) (lf 32437673631771)) (node (lf 67623924949035) (lf 6862963501421172195358) (lf 67623924949035) (lf 67623924949035)) (node (lf 134704738771141) (lf 141300398063624) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 1062958370958917640) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843072142) (lf 6862900443329807499280) (lf 7748542331546732412970) (lf 8191210140627843072142)) (node (lf 466993) (lf 9371864816135868874792) (lf 466993) (lf 466993)) (node (lf 67626341195851) (lf 1098966829831716886) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732019293) (lf 7453376396575170412558) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4899086345) (lf 3522847) (lf 1107994367903711252) (lf 4899086345)) (node (lf 25841409253391) (lf 7600869289869380583448) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813212455051) (lf 9372026953419035902006) (lf 113813212455051) (lf 113813212455051)) (node (lf 1810649) (lf 1157552661139882058) (lf 1810649) (lf 1810649))) (node (node (lf 14026940559) (lf 3375437) (lf 882787998524538902) (lf 14026940559)) (node (lf 65425170161687) (lf 9371657643955939688476) (lf 65425170161687) (lf 65425170161687)) (node (lf 5436448785) (lf 9298140914424935563348) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063399416012) (lf 891797393312530440) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 102815008776339) (lf 3187075) (lf 7453250308979743342630) (lf 102815008776339)) (node (lf 4094124061) (lf 7527109338470707314718) (lf 4094124061) (lf 4094124061)) (node (lf 103367511432038939215151126) (lf 1157536164438687758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672243) (lf 693632409685622798) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368103) (lf 9298077826646756917264) (lf 909834881834975282) (lf 1368103)) (node (lf 2105521) (lf 7896026213243641315372) (lf 2105521) (lf 2105521)) (node (lf 120410684874907) (lf 945844442769276954) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 82466727706644) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11476885643) (lf 3326251) (lf 1108015258624950292) (lf 11476885643)) (node (lf 12819226767) (lf 7600896311467144855576) (lf 12819226767) (lf 12819226767)) (node (lf 12249124504285802504266) (lf 8855392020763685584954) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528037642313) (lf 141302814425192) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238650343447) (lf 3539287) (lf 1062931983619686422) (lf 30238650343447)) (node (lf 1515577) (lf 7379535384781250838556) (lf 1515577) (lf 1515577)) (node (lf 1522266157846528083) (lf 9372063002007264231514) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 131957100495022) (lf 1098969576328445960) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 10478020867438799962132) (lf 3473791) (lf 9002893904764476096550) (lf 10478020867438799962132)) (node (lf 16980091053) (lf 8043744273325080887326) (lf 16980091053) (lf 16980091053)) (node (lf 8191327264458147414166) (lf 141298653020180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440295513) (lf 7453160223793056235534) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727649128457) (lf 6420178589958019465240) (lf 1107996566926999602) (lf 57727649128457)) (node (lf 116561924366530) (lf 9372062976718496792620) (lf 116561924366530) (lf 116561924366530)) (node (lf 6241755165) (lf 1157540564095877158) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 945840589646282772) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112161730035856) (lf 3424565) (lf 7231871356900223533078) (lf 112161730035856)) (node (lf 11879686289) (lf 8043699234030272217112) (lf 11879686289) (lf 11879686289)) (node (lf 15906611405) (lf 8855355999663247949896) (lf 15906611405) (lf 15906611405)) (node (lf 1117024664621220008) (lf 909805195020582920) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7896026205551489900690) (lf 3309923) (lf 882790193923768346) (lf 7896026205551489900690)) (node (lf 16711622837) (lf 8855401011470265925660) (lf 16711622837) (lf 16711622837)) (node (lf 1744981) (lf 10804690952) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 115454224252936) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696838159) (lf 1144021519950659638) (lf 1062942977795964970) (lf 34636696838159)) (node (lf 12819325087) (lf 7379517376979811090472) (lf 12819325087) (lf 12819325087)) (node (lf 14564384969) (lf 141303753916436) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002907) (lf 7453250295785603809294) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10994736881380318609451) (lf 6641584554839210524696) (lf 909834885056249924) (lf 10994736881380318609451)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 1157559256062263338) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 91267652698132) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 565257) (lf 3522841) (lf 891820483057057812) (lf 565257)) (node (lf 1417387) (lf 7379481339386699038744) (lf 1098989367941038154) (lf 1417387)) (node (lf 1044953874766045382) (lf 9150512902146787754038) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 778321) (lf 1157560357318737988) (lf 778321) (lf 778321))) (node (node (lf 7600842271574581174406) (lf 3260743) (lf 945838390623223830) (lf 7600842271574581174406)) (node (lf 16443220149) (lf 6641539521041959993372) (lf 16443220149) (lf 16443220149)) (node (lf 13893197967) (lf 9371927886321861476428) (lf 13893197967) (lf 13893197967)) (node (lf 68726792233005) (lf 82466727706632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1270046982769180699) (lf 3342709) (lf 8707809043382299934746) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 7379481342685233922078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098999269854716114) (lf 141302814277640) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 1062960569982205960) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 270361) (lf 7895963147455695224848) (lf 9076707904856236048426) (lf 270361)) (node (lf 1564857) (lf 8855401018067335692328) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 141297311498262) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 8560199055398266290190) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 1062960569982205972) (lf 22541666230281)) (node (lf 11879702699) (lf 6863008534118911098904) (lf 11879702699) (lf 11879702699)) (node (lf 120410416439435) (lf 7527172404258653405242) (lf 120410416439435) (lf 120410416439435)) (node (lf 1777873) (lf 111061479931978) (lf 1777873) (lf 1777873))) (node (node (lf 14161240211) (lf 3359055) (lf 891795197779296278) (lf 14161240211)) (node (lf 101717107859607) (lf 6862963500321660567580) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 8855419057754612645974) (lf 14027448525) (lf 14027448525)) (node (lf 1135039063399170220) (lf 1062934181702746120) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 120409073901723) (lf 3342715) (lf 9002776811174164250662) (lf 120409073901723)) (node (lf 8389107765) (lf 8043618172535514284062) (lf 8389107765) (lf 8389107765)) (node (lf 119311441649815) (lf 1157559254183215118) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 882783596853755918) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 161631833489447) (lf 9372080975723843518480) (lf 1098986069003108402) (lf 161631833489447)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 999920078253801626) (lf 1157554856941944858) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 14093889002893577273406) (lf 945838390622994452) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13758505099) (lf 3457325) (lf 6125012669280108625942) (lf 13758505099)) (node (lf 3288719377) (lf 9297996766251510611992) (lf 3288719377) (lf 3288719377)) (node (lf 14027432139) (lf 9371909862027747311674) (lf 14027432139) (lf 14027432139)) (node (lf 1621361844068098120) (lf 129753177604204) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1252030385236410391) (lf 3318163) (lf 747682203894595610) (lf 1252030385236410391)) (node (lf 3825639465) (lf 7896044218846057807900) (lf 3825639465) (lf 3825639465)) (node (lf 120410953392339) (lf 9372081028500401651824) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 882798990016725000) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478164998020239958036) (lf 878294296514854936) (lf 891803993872318502) (lf 10478164998020239958036)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 5973401685) (lf 107762944606228) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 6272586617472006963214) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11879653543) (lf 7379409281792660979736) (lf 1099005860212703282) (lf 11879653543)) (node (lf 1468220762757857351) (lf 9297996778346138517550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353243) (lf 1157560355305472038) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1107970178647539732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43433863553039) (lf 3506487) (lf 9002758787979561713686) (lf 43433863553039)) (node (lf 16174686353) (lf 8043708241229526974488) (lf 16174686353) (lf 16174686353)) (node (lf 44535523139599) (lf 8855365006862502707272) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315742763) (lf 78073512968200) (lf 7315742763) (lf 7315742763))) (node (node (lf 13745439023113) (lf 3342697) (lf 1062934181702942746) (lf 13745439023113)) (node (lf 1531963) (lf 9371927859933582409756) (lf 1531963) (lf 1531963)) (node (lf 46734814781461) (lf 88521021014024) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 135247849472008) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614550798358) (lf 1135039060579942512) (lf 7305793452179133595690) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 9150404808059149271080) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 1157516373765963798) (lf 16711885013) (lf 16711885013)) (node (lf 69827243630651) (lf 891790796242960398) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 102816082665643) (lf 7527028270378879615000) (lf 9003074065242245660740) (lf 102816082665643)) (node (lf 57729259986953) (lf 8043618184630142189620) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523604047) (lf 141300398063666) (lf 8523604047) (lf 8523604047)) (node (lf 3408145) (lf 909820588183601172) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 11208351879) (lf 3293467) (lf 1062957271447273492) (lf 11208351879)) (node (lf 1450157) (lf 7895990173451506008088) (lf 1062977063596425320) (lf 1450157)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 1056857) (lf 1157552660871446598) (lf 1056857) (lf 1056857))) (node (node (lf 44531361898505) (lf 3457353) (lf 1107967979624480790) (lf 44531361898505)) (node (lf 31339772796951) (lf 7526983236581629083676) (lf 31339772796951) (lf 31339772796951)) (node (lf 14966972559) (lf 9372062994310682837068) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845393964) (lf 1044917583901540360) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 87421711769739) (lf 3309943) (lf 9076843004048964386842) (lf 87421711769739)) (node (lf 104466222637226) (lf 8043591150937750011934) (lf 104466222637226) (lf 104466222637226)) (node (lf 48934106488855) (lf 141303753916424) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1044950569250865160) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 9371765723749927010320) (lf 9002956957358282653738) (lf 1319065)) (node (lf 1548473) (lf 9298239969427482083368) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357961242) (lf 88521021210650) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 8560235084195285319694) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152083657228297) (lf 3457321) (lf 1044950569250865172) (lf 9740205152083657228297)) (node (lf 105015105904807) (lf 7822239225953552613400) (lf 105015105904807) (lf 105015105904807)) (node (lf 8634058123378647646346) (lf 8043699252721969889338) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1712289) (lf 1157559258746617938) (lf 1712289) (lf 1712289))) (node (node (lf 46731190542357) (lf 3227987) (lf 9002920917566147346454) (lf 46731190542357)) (node (lf 135802505322647) (lf 6862972507520915324956) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027432137) (lf 9298239994716249522262) (lf 14027432137) (lf 14027432137)) (node (lf 17114734767) (lf 765703198936973320) (lf 17114734767) (lf 17114734767))) (node (node (lf 8043618172539944263826) (lf 3441021) (lf 891803990382493734) (lf 8043618172539944263826)) (node (lf 12685107381) (lf 9371783745845017919518) (lf 12685107381) (lf 12685107381)) (node (lf 122609976631447) (lf 141297310679060) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310192311) (lf 1044913185855012878) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100616656707719) (lf 6641530511643681980440) (lf 945864778902454322) (lf 100616656707719)) (node (lf 46734412161093) (lf 9150548925446248644652) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 88521021800474) (lf 6241869909) (lf 6241869909)) (node (lf 1153061708849987774) (lf 1107967979624251412) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11611119761) (lf 3162419) (lf 7305604289999667413014) (lf 11611119761)) (node (lf 3288670225) (lf 7822320290746845429784) (lf 3288670225) (lf 3288670225)) (node (lf 130306960629963) (lf 9371927876426256826426) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803273) (lf 141303753949302) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1252047979033116695) (lf 3473761) (lf 747682208726433818) (lf 1252047979033116695)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 133605361377491) (lf 141300398063649) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279994892218925104) (lf 1044928579017981960) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990895282853224602) (lf 900827138058944536) (lf 9076743931454231822374) (lf 990895282853224602)) (node (lf 4228309039) (lf 9298275992726942973982) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 111061479538708) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 747675606824828942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15637815465) (lf 7895918115857467949080) (lf 1108019656671526962) (lf 15637815465)) (node (lf 118211393167559) (lf 9150485876150976970798) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 1157532867782803498) (lf 14832803997) (lf 14832803997)) (node (lf 3391749) (lf 882796790993436692) (lf 3391749) (lf 3391749)))) (node (node (node (lf 96216999387271) (lf 3375425) (lf 7231889371298733047830) (lf 96216999387271)) (node (lf 168229171789875) (lf 7896161310237346398232) (lf 168229171789875) (lf 168229171789875)) (node (lf 12322848423588720623686) (lf 9298122893429356281928) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1941739) (lf 93461307097096) (lf 1941739) (lf 1941739))) (node (node (lf 84628054252200188107210760) (lf 3342701) (lf 7748515301152875118618) (lf 84628054252200188107210760)) (node (lf 67624059232283) (lf 9372062967922403770396) (lf 67624059232283) (lf 67624059232283)) (node (lf 102762089264516544363790356) (lf 93469293232136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675407239156768852) (lf 945863679390810120) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 105014032031887) (lf 5829855753602429288464) (lf 8707746001783609655338) (lf 105014032031887)) (node (lf 9371806279240076607646) (lf 9371783751342576058408) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16711884953) (lf 1157532866440626198) (lf 16711884953) (lf 16711884953)) (node (lf 13946306041455445884986) (lf 1062927584633176078) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1053937981860438154) (lf 8043537104443686584344) (lf 8560199086184591867974) (lf 1053937981860438154)) (node (lf 99135754527527676485861384) (lf 9372026952319524274228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967070927) (lf 141302814277682) (lf 14967070927) (lf 14967070927)) (node (lf 3522833) (lf 1098971775351734292) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1204359) (lf 3293463) (lf 111055640870932) (lf 1204359)) (node (lf 59927477723179) (lf 6420241640352802766872) (lf 1062958371898753094) (lf 59927477723179)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967038111) (lf 17247977522) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124955783) (lf 3522881) (lf 8707628897198181531670) (lf 113810124955783)) (node (lf 64324987412501) (lf 9298239960631389061144) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448519) (lf 9298276015816687157320) (lf 14027448519) (lf 14027448519)) (node (lf 15772246187) (lf 115454224007176) (lf 15772246187) (lf 15772246187))) (node (node (lf 972878685320454294) (lf 3457393) (lf 7453376403172240179226) (lf 972878685320454294)) (node (lf 67624193450027) (lf 7379454321087469649950) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510330785989) (lf 107756703195144) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 107760327360520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191075032088930599054) (lf 5829873768000938803216) (lf 8560181056392919564330) (lf 8191075032088930599054)) (node (lf 499769) (lf 9150485872852442087464) (lf 499769) (lf 499769)) (node (lf 52232909905995) (lf 1157552657650221078) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084845) (lf 9002893891570336563214) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 891803995751956615) (lf 3490077) (lf 945864778902454292) (lf 891803995751956615)) (node (lf 1433647) (lf 6715425574329711493144) (lf 1433647) (lf 1433647)) (node (lf 1486246157188972619) (lf 9298140897932261146678) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1827025) (lf 141300532723782) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3260747) (lf 8707745990788493377558) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 8855148809891132719132) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436465169) (lf 9372026966613175435342) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091565) (lf 765696601867108360) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102814874558603) (lf 3473785) (lf 765703199473877030) (lf 102814874558603)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 65427317907479) (lf 725164211931660302) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684415537923154006) (lf 134148606820360) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1409192) (lf 9371783738148436525072) (lf 1062942978735964202) (lf 1409192)) (node (lf 1515681) (lf 8855220876281263800364) (lf 1515681) (lf 1515681)) (node (lf 122610245066955) (lf 1157533966220705818) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060608667254972) (lf 693636807732150292) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 10403045515) (lf 3244331) (lf 1108013059601661972) (lf 10403045515)) (node (lf 105015105872015) (lf 9371765728147973521432) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 7896134307331279798330) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990851) (lf 1157559260223012968) (lf 1990851) (lf 1990851))) (node (node (lf 46732801187861) (lf 3424597) (lf 945838393307840534) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 6863008536317934354460) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16174948497) (lf 9298239996915272777818) (lf 16174948497) (lf 16174948497)) (node (lf 17114456239) (lf 945847186716147720) (lf 17114456239) (lf 17114456239))) (node (node (lf 33537051025429) (lf 3383707) (lf 7305793449980110340134) (lf 33537051025429)) (node (lf 12685058205) (lf 8043708244528061857822) (lf 12685058205) (lf 12685058205)) (node (lf 122609976533143) (lf 141298384551956) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280234678) (lf 675618012786769934) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100067236438150) (lf 8043483061248158040088) (lf 945866977925742642) (lf 100067236438150)) (node (lf 117111747322053) (lf 9150666019036560490540) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369941) (lf 1157532867514368038) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 882790193923571732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112160656195722) (lf 3326259) (lf 693636814174634006) (lf 112160656195722)) (node (lf 11879702673) (lf 9298059816646293913624) (lf 11879702673) (lf 11879702673)) (node (lf 130306960629957) (lf 9372062984415078187066) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355549880488) (lf 765690004797243400) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 118209782210711) (lf 3195235) (lf 8707628899397204787226) (lf 118209782210711)) (node (lf 16711622839) (lf 8043708243428550230044) (lf 16711622839) (lf 16711622839)) (node (lf 8929188018558074372242) (lf 10805583994) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175145137) (lf 107756703334408) (lf 16175145137) (lf 16175145137))) (node (node (lf 34636696870927) (lf 981891931620196380) (lf 909820588183666730) (lf 34636696870927)) (node (lf 8523341855) (lf 9150368779262130241576) (lf 8523341855) (lf 8523341855)) (node (lf 8120901657) (lf 141303082745876) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979499) (lf 765690005334343694) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 58827831877675) (lf 9371657641756916432920) (lf 8560199085085080240196) (lf 58827831877675)) (node (lf 927851487757353094) (lf 9150548926545760272430) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 6376087639) (lf 1062942981353209898) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1062940778772611092) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 134148203626516) (lf 1597587)) (node (lf 1351139265865973805) (lf 6641611576436974796824) (lf 9076843030437243453514) (lf 1351139265865973805)) (node (lf 972891882211819716) (lf 9371864823832450269238) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9371950412022486253726) (lf 1157552660737228868) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7600770206283894702214) (lf 3162439) (lf 882787994900512790) (lf 7600770206283894702214)) (node (lf 11363716799950764785684) (lf 6198817663272125448220) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 113813078204559) (lf 9298122895628379537484) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930637) (lf 8187445256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 50029859676187) (lf 3178869) (lf 9076689881661633511450) (lf 50029859676187)) (node (lf 67623924949019) (lf 7895981169550786134046) (lf 67623924949019) (lf 67623924949019)) (node (lf 134705007206597) (lf 141300532297736) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 108859839004680) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1318945) (lf 7895918111459421437968) (lf 8560199070791429079082) (lf 1318945)) (node (lf 1056825) (lf 7896134297435675148328) (lf 1056825) (lf 1056825)) (node (lf 52232909840411) (lf 1157559254720086038) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732019261) (lf 8707754993589701623822) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2751668233) (lf 3162407) (lf 108859839004692) (lf 2751668233)) (node (lf 34637770711055) (lf 7896017195049270280216) (lf 34637770711055) (lf 34637770711055)) (node (lf 129207314784459) (lf 9298276005921082507318) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810641) (lf 1157554860163170378) (lf 1810641) (lf 1810641))) (node (node (lf 936845490254913678) (lf 3391821) (lf 7453376400973216923670) (lf 936845490254913678)) (node (lf 65424633159703) (lf 6862945485923151052828) (lf 65424633159703) (lf 65424633159703)) (node (lf 7583965257) (lf 9150666041026793046100) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399415980) (lf 909811792090447880) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 120407194820755) (lf 3219847) (lf 7748398214159633039398) (lf 120407194820755)) (node (lf 8389107771) (lf 7600896314765679738910) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 1157552657113350158) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538359) (lf 747675606019375118) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1324087980348211239) (lf 9371864802941729341456) (lf 945863679390810162) (lf 1324087980348211239)) (node (lf 2105505) (lf 9150404810258172526636) (lf 2105505) (lf 2105505)) (node (lf 999920078253867210) (lf 1157540563290570778) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 69827243728959) (lf 882787994900283412) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13624369291) (lf 3375405) (lf 129750560243732) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 7896044216647034552344) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802504260) (lf 8043744288718243676218) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 66528037642281) (lf 1099008062255956076) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836387863) (lf 3211609) (lf 9076897045045469675542) (lf 47830836387863)) (node (lf 3825655861) (lf 7527109337371195686940) (lf 3825655861) (lf 3825655861)) (node (lf 185823237144659) (lf 9372081016405773746266) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654084542638) (lf 1107976775717404680) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10478164982626875818004) (lf 3506559) (lf 9076680881059448520742) (lf 10478164982626875818004)) (node (lf 16980091037) (lf 8855419026968287068190) (lf 16980091037) (lf 16980091037)) (node (lf 9076798002144061571222) (lf 10804936724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 7748308128972945932302) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920724719606218145800) (lf 6641539518842936737816) (lf 111058862293042) (lf 10920724719606218145800)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 1157552658723962918) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 1044919782924828692) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1171471) (lf 3506485) (lf 7453232285785140805654) (lf 1171471)) (node (lf 16174686381) (lf 9371864807339775852568) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 945833992576417800) (lf 1925227) (lf 1925227))) (node (node (lf 7896026202252887867526) (lf 3342691) (lf 891797393312727066) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 8855419025868775440412) (lf 12416524441) (lf 12416524441)) (node (lf 48933972369477) (lf 8657207304) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 127550328553480) (lf 16577880275) (lf 16577880275))) (node (node (lf 52228882882575) (lf 981891933633462330) (lf 1098971775351799850) (lf 52228882882575)) (node (lf 17114325179) (lf 7600878305864728363048) (lf 17114325179) (lf 17114325179)) (node (lf 16711885015) (lf 10805526548) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002875) (lf 8560054940210190172174) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1342130966160048171) (lf 6715371531134182948888) (lf 9002956971651933814852) (lf 1342130966160048171)) (node (lf 57729259987013) (lf 9372062977818008420398) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054863) (lf 1157560355573907498) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 93461844148244) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 565269) (lf 3195163) (lf 909834881834975252) (lf 565269)) (node (lf 15906218155) (lf 7527055291976643887128) (lf 1107996567195795530) (lf 15906218155)) (node (lf 1044953874766045380) (lf 9371873831031705026614) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 761945) (lf 141300398506052) (lf 761945) (lf 761945))) (node (node (lf 7600842271574514024582) (lf 3293511) (lf 1044917583901769750) (lf 7600842271574514024582)) (node (lf 134153036562613) (lf 6715326497336932417564) (lf 134153036562613) (lf 134153036562613)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314408012) (lf 882787994900283400) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1270064576834273307) (lf 3211639) (lf 9002956948562189631514) (lf 1270064576834273307)) (node (lf 103916399583387) (lf 8043564129339985739806) (lf 103916399583387) (lf 103916399583387)) (node (lf 1098999269854716100) (lf 141303082745864) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1117027414004367540) (lf 1098989367538040840) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 270353) (lf 7895981161854204739600) (lf 909820591405088810) (lf 270353)) (node (lf 1564849) (lf 9150548923247225389096) (lf 1564849) (lf 1564849)) (node (lf 67626072694811) (lf 747686059164614682) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 8707773007988211138574) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 1098989367538040852) (lf 40133852274697)) (node (lf 97318524477583) (lf 7379517368183718068248) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478226456770) (lf 8043681238323460374586) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105561) (lf 141300801159242) (lf 2105561) (lf 2105561))) (node (node (lf 115459056910483) (lf 3408207) (lf 7748542320551616135190) (lf 115459056910483)) (node (lf 135802102669479) (lf 8043555121041219354652) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448521) (lf 9298140915524447191126) (lf 14027448521) (lf 14027448521)) (node (lf 17114734827) (lf 1098962979258581000) (lf 17114734827) (lf 17114734827))) (node (node (lf 120409073868947) (lf 3375485) (lf 9076563787469136674854) (lf 120409073868947)) (node (lf 4094009373) (lf 8855274911780210950174) (lf 4094009373) (lf 4094009373)) (node (lf 135804250415255) (lf 1157560353694859278) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 891790796242714638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 161631833538599) (lf 5829873772398985314328) (lf 1107993268392067122) (lf 161631833538599)) (node (lf 1663171) (lf 7527172396562072010796) (lf 1663171) (lf 1663171)) (node (lf 990912328639266970) (lf 1098966830100152346) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 14093889002893308837950) (lf 1044917583901540372) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 11611119755) (lf 3506477) (lf 6272586621870053474326) (lf 11611119755)) (node (lf 7583703087) (lf 9371783742546483036184) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 8855419042361449857082) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361844068098088) (lf 141303082860652) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1252047977422454807) (lf 3375457) (lf 7231871359099246788634) (lf 1252047977422454807)) (node (lf 3825639449) (lf 8043618171436002656284) (lf 3825639449) (lf 3825639449)) (node (lf 118211795902611) (lf 9372081032898448162936) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695729) (lf 891806189405683720) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684861595) (lf 878297595049787416) (lf 9076707902657212792870) (lf 12684861595)) (node (lf 4228341807) (lf 9150666011339979096094) (lf 4228341807) (lf 4228341807)) (node (lf 5973401673) (lf 141300398063636) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955257345633878072) (lf 693632411296284686) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12416524455) (lf 7526983234382605828120) (lf 1108013059601662002) (lf 12416524455)) (node (lf 179225630408775) (lf 9371783754641110941742) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832853149) (lf 141298385240102) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 84670582833172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43433863667727) (lf 3359035) (lf 9076545764274534137878) (lf 43433863667727)) (node (lf 32439284441139) (lf 9150512885654113337368) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534087) (lf 9150512912042392404040) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 82464848642056) (lf 8255266891) (lf 8255266891))) (node (node (lf 48929945346069) (lf 3178861) (lf 1098962979258777626) (lf 48929945346069)) (node (lf 33539064487979) (lf 9150666010240467468316) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327135158293) (lf 91270269943816) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 8187691016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550798350) (lf 1144046259834699888) (lf 7453367404769078444074) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 9371765736944066543656) (lf 12819226783) (lf 12819226783)) (node (lf 14564368537) (lf 765700457405693974) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 909805195020877838) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 129205167038635) (lf 7600815246673852039192) (lf 1062957272387125316) (lf 129205167038635)) (node (lf 57730333745221) (lf 7527172400960118521908) (lf 57730333745221) (lf 57730333745221)) (node (lf 6375989279) (lf 141300532297778) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 945849385739436052) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 13355835527) (lf 3375389) (lf 1098986069003108372) (lf 13355835527)) (node (lf 15906250925) (lf 8043564126041450856472) (lf 1108015258893467756) (lf 15906250925)) (node (lf 12175328519692063703115) (lf 9298122883533751631926) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1056849) (lf 1062958374515998790) (lf 1056849) (lf 1056849))) (node (node (lf 44533509398537) (lf 3539273) (lf 82471559774230) (lf 44533509398537)) (node (lf 31339772698647) (lf 7600770212876601507868) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191291231262545068174) (lf 9372081008709192351820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1098960780235292680) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 102815008792731) (lf 3375481) (lf 1044919784133427226) (lf 102815008792731)) (node (lf 104466222637210) (lf 6863008537417445982238) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232641470487) (lf 10805526536) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511255) (lf 1108000964973576200) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319057) (lf 7527109330774125920272) (lf 945849388424118314) (lf 1319057)) (node (lf 1548465) (lf 9372026945722454507560) (lf 1548465) (lf 1548465)) (node (lf 104576584825608357357895706) (lf 141297579343898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 9076743918260092289038) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1171595) (lf 3506473) (lf 1062964968028782612) (lf 1171595)) (node (lf 96218744414351) (lf 7896026202248525037592) (lf 96218744414351) (lf 96218744414351)) (node (lf 8634058124478159274122) (lf 8855355991966666555450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9445732885817342951584) (lf 1157560358258262098) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 3556974613) (lf 3277139) (lf 9076707893861119770646) (lf 3556974613)) (node (lf 135801968320663) (lf 8043564128240474112028) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948557) (lf 9372026971011221946454) (lf 16174948557) (lf 16174948557)) (node (lf 16174932143) (lf 91262820859912) (lf 16174932143) (lf 16174932143))) (node (node (lf 8043618172539944263818) (lf 3473789) (lf 909818389160411174) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 8043681222930297585694) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 88521021014036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371822294) (lf 1098956382188765198) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 100617059360903) (lf 6715317487938654404632) (lf 1044943972181000242) (lf 100617059360903)) (node (lf 5167980613) (lf 9298122878036193493036) (lf 5167980613) (lf 5167980613)) (node (lf 6241869901) (lf 141297579933722) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 82471559544852) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13758603409) (lf 3195187) (lf 8559982887014198624278) (lf 13758603409)) (node (lf 7583703081) (lf 7896107267041817853976) (lf 7583703081) (lf 7583703081)) (node (lf 14832738507) (lf 9150666026733141884986) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803241) (lf 78066667864072) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782161559) (lf 3490145) (lf 765696602404110362) (lf 118209782161559)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 133605092909203) (lf 141300800765985) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175177961) (lf 1062942977795899400) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302559) (lf 927848735823216664) (lf 945847189400862758) (lf 1302559)) (node (lf 4228309023) (lf 9372080983420424912926) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 141300800765972) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 7453232281387094294542) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15637881001) (lf 8043492068447412797464) (lf 135248118464562) (lf 15637881001)) (node (lf 113812943986823) (lf 9298059828740921819182) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353229) (lf 1157533967294447658) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 891803990382395412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113809185431687) (lf 3408193) (lf 7305676347593705472022) (lf 113809185431687)) (node (lf 168229171806259) (lf 8043744270026546003992) (lf 168229171806259) (lf 168229171806259)) (node (lf 12322848423588720590862) (lf 9298140907827865796680) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15906726091) (lf 3355607048) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 8560172040397571784730) (lf 84628054252200188107194376)) (node (lf 34638576115755) (lf 9372080982320913285148) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726246480931749908) (lf 141298653020168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1675407239156768820) (lf 1044942872669356040) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 122608365592731) (lf 6198790635077291409424) (lf 9076680883258471776298) (lf 122608365592731)) (node (lf 516157) (lf 7527172394363048755240) (lf 516157) (lf 516157)) (node (lf 1794139) (lf 1157533965952270358) (lf 1794139) (lf 1794139)) (node (lf 13946306041455445753914) (lf 1107963581577969678) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 1053944578930204810) (lf 8855193843688383250456) (lf 8707773038774536716358) (lf 1053944578930204810)) (node (lf 114912455614661) (lf 9372080995515052818484) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587355) (lf 141303082745906) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 1107978974740693012) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 1597575) (lf 3326231) (lf 115454224252948) (lf 1597575)) (node (lf 1351112876781576234) (lf 7379472332187444281368) (lf 8707809069770579001418) (lf 1351112876781576234)) (node (lf 128107132035269) (lf 9150485880549023481910) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587343) (lf 1157533969039278148) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198697607) (lf 3547567) (lf 9002776802378071228438) (lf 113811198697607)) (node (lf 11363464596172608782356) (lf 9372026936926361485336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912858267791) (lf 9372062992111659581512) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 129749619998728) (lf 1941613) (lf 1941613))) (node (node (lf 118759605141657) (lf 3482023) (lf 7748524308352129875994) (lf 118759605141657)) (node (lf 67624193450011) (lf 7895963155152276619294) (lf 67624193450011) (lf 67624193450011)) (node (lf 134705007206611) (lf 107762944606216) (lf 134705007206611) (lf 134705007206611)) (node (lf 134706483601589) (lf 909835981346619400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191210140627843104918) (lf 6862891436130552741904) (lf 8707755008982864412714) (lf 8191210140627843104918)) (node (lf 499761) (lf 9298059825442386935848) (lf 499761) (lf 499761)) (node (lf 67626341195859) (lf 1062938032812687382) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732084829) (lf 9076680867865308987406) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1677860873) (lf 3359007) (lf 1062958370958917652) (lf 1677860873)) (node (lf 26941189349415) (lf 7379508360984463310872) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410416455883) (lf 9150666024534118629430) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 1157540566511796298) (lf 2105567) (lf 2105567))) (node (node (lf 10035389090458612408328) (lf 3293515) (lf 9002893895968383074326) (lf 10035389090458612408328)) (node (lf 65424633258007) (lf 9150296715071022415900) (lf 65424633258007) (lf 65424633258007)) (node (lf 5436448841) (lf 9372062995410194464846) (lf 5436448841) (lf 5436448841)) (node (lf 132507057627309) (lf 84665750994952) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120407060603019) (lf 3506553) (lf 7231889380094826070054) (lf 120407060603019)) (node (lf 4094124085) (lf 9371765731446508404766) (lf 4094124085) (lf 4094124085)) (node (lf 65426780905495) (lf 1157516373229092878) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684412239320891446) (lf 135248118464520) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1474728) (lf 9150485859658302554128) (lf 1107978975009751082) (lf 1474728)) (node (lf 2105529) (lf 9297942734051098345516) (lf 2105529) (lf 2105529)) (node (lf 122610245066907) (lf 909815645750247450) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872510601273245884) (lf 747680004065902612) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11476787339) (lf 3260715) (lf 127551536955412) (lf 11476787339)) (node (lf 12819226791) (lf 7379535382582227583000) (lf 12819226791) (lf 12819226791)) (node (lf 59929625469003) (lf 8043708259921224646714) (lf 59929625469003) (lf 59929625469003)) (node (lf 16242262210) (lf 1157560359734657128) (lf 16242262210) (lf 16242262210))) (node (node (lf 5704687637) (lf 3359063) (lf 9076843001849941131286) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 8043600157037493141532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 9372026973210245202010) (lf 1728595) (lf 1728595)) (node (lf 139654084772046) (lf 1044926379994693640) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 51129237069845) (lf 3408255) (lf 7748515307749944885286) (lf 51129237069845)) (node (lf 16980091061) (lf 9298086841542593069086) (lf 16980091061) (lf 16980091061)) (node (lf 135804116066455) (lf 93461307203604) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7231799294908138962958) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 6198817661073102192664) (lf 1044946171204288562) (lf 1384489)) (node (lf 112163609419970) (lf 9372026947921477763116) (lf 112163609419970) (lf 112163609419970)) (node (lf 6241820701) (lf 1157533967026012198) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 891797393312530452) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112161729937546) (lf 3375413) (lf 6272640665065582018582) (lf 112161729937546)) (node (lf 16174686383) (lf 9371846792941266337816) (lf 16174686383) (lf 16174686383)) (node (lf 14832738501) (lf 9372080998813587701818) (lf 14832738501) (lf 14832738501)) (node (lf 131957033337000) (lf 78068681129992) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 6715326495144419672198) (lf 3228003) (lf 9076563780872066908186) (lf 6715326495144419672198)) (node (lf 12416622761) (lf 8043735265026314502172) (lf 12416622761) (lf 12416622761)) (node (lf 8929206032956583854226) (lf 141296773742600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445818463007429755056) (lf 108856349179912) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52228882915343) (lf 878304192522305566) (lf 945849385739501610) (lf 52228882915343)) (node (lf 12819325111) (lf 9371729708147047514152) (lf 12819325111) (lf 12819325111)) (node (lf 103972048106303450790821912) (lf 134151224066068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827377979483) (lf 7231889366900686536718) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 58827831894059) (lf 6346436649659320827928) (lf 8707773037675025088580) (lf 58827831894059)) (node (lf 963880284776317062) (lf 9150666020136072118318) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6376087631) (lf 1157554858015686698) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 1098969576328445972) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 106662426919046) (lf 3473689) (lf 135247849472020) (lf 106662426919046)) (node (lf 11879686315) (lf 6715398552731947221016) (lf 9076861044835752968266) (lf 11879686315)) (node (lf 1044949476249747652) (lf 7896134305132256542774) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 778333) (lf 1157554859760517188) (lf 778333) (lf 778333))) (node (node (lf 7600842263877932630150) (lf 3211591) (lf 891795194289471510) (lf 7600842263877932630150)) (node (lf 11363716799950966136852) (lf 6346391615862070296604) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14966972619) (lf 8855419052257054507084) (lf 14966972619) (lf 14966972619)) (node (lf 68727060930605) (lf 747680004065902600) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50031738724379) (lf 3277173) (lf 891797396802551834) (lf 50031738724379)) (node (lf 67623924883483) (lf 8043555122140730982430) (lf 67623924883483) (lf 67623924883483)) (node (lf 9003002018649834406084) (lf 141300800765960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 945866977925742600) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270367) (lf 8043492064049366286352) (lf 8707773023381373927466) (lf 270367)) (node (lf 96718788214909369626001440) (lf 8855364989270316662824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195803) (lf 1157560354231730198) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731888189) (lf 891790799732785166) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 4899151881) (lf 3211559) (lf 945866977925742612) (lf 4899151881)) (node (lf 11142112670088899674126) (lf 8043591147639215128600) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 120410282221707) (lf 9372062982216054931510) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105565) (lf 1157559258209747018) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 3457357) (lf 7748524306153106620438) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 7379454319987958022172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 9372026969911710318676) (lf 5436416017) (lf 5436416017)) (node (lf 1080994218401956012) (lf 945840589646282760) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 102815008776331) (lf 3244411) (lf 8560054953404329705510) (lf 102815008776331)) (node (lf 4094074925) (lf 7822257243650597011486) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415315) (lf 1157554856136638478) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 765690004797292558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1324087980348211239) (lf 9298086833846011674640) (lf 1044942872669356082) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 9371765739143089799212) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8191345281055680184474) (lf 1157552657918656538) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893577470014) (lf 891795194289242132) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13624500363) (lf 3391789) (lf 134148606820372) (lf 13624500363)) (node (lf 3288719405) (lf 8043618169236979400728) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 8855401027962940342330) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 1157559260491448428) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47832447000599) (lf 3359067) (lf 1107967979893473302) (lf 47832447000599)) (node (lf 3825655833) (lf 7600896313666168111132) (lf 3825655833) (lf 3825655833)) (node (lf 185823505580115) (lf 9298276037806919712880) (lf 185823505580115) (lf 185823505580115)) (node (lf 139653681889454) (lf 91267652698120) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 882796794617561126) (lf 85837127663781805736280084)) (node (lf 9298010295745849426076) (lf 9150566932148176764958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076798002144061472918) (lf 8657453076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 9076473702282449567758) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 89464347826477860678582280) (lf 6715326495137909162008) (lf 1098993765584617522) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 7379535394676855488558) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853205) (lf 1157554857747251238) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1062934181702746132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 25840603766799) (lf 3359031) (lf 8560036930209727168534) (lf 25840603766799)) (node (lf 11879653521) (lf 7822347312344609701912) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 9298077857433082495048) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 1098956382188716040) (lf 8255283307) (lf 8255283307))) (node (node (lf 7896026205551489900678) (lf 3178857) (lf 909811792090644506) (lf 7896026205551489900678)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 51132995625029) (lf 17247141896) (lf 51132995625029) (lf 51132995625029)) (node (lf 135256306770130) (lf 129749620244488) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 52231030431767) (lf 1144026468625399884) (lf 1107978974740758570) (lf 52231030431767)) (node (lf 12819292335) (lf 7896026211044618059816) (lf 12819292335) (lf 12819292335)) (node (lf 14564384921) (lf 17247977492) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 765690010166181902) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1342130966965354539) (lf 6862945483724127797272) (lf 945863682075279428) (lf 1342130966965354539)) (node (lf 40136939708425) (lf 9372080992216517935150) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 93469293887530) (lf 8523604055) (lf 8523604055)) (node (lf 3293455) (lf 882798990016725012) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 142941075177480) (lf 3244315) (lf 945863679390810132) (lf 142941075177480)) (node (lf 12684992683) (lf 7600842268271616311320) (lf 1062964968968519762) (lf 12684992683)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 761937) (lf 1157536168196784198) (lf 761937) (lf 761937))) (node (node (lf 1187857) (lf 3342663) (lf 1062931982679687190) (lf 1187857)) (node (lf 1499191) (lf 6862900449926877265948) (lf 1499191) (lf 1499191)) (node (lf 122609439662223) (lf 9372026965513663807564) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429788193594314407980) (lf 909809593067159560) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1270064576834289691) (lf 3252619) (lf 945840592331096090) (lf 1270064576834289691)) (node (lf 105015911211163) (lf 9297942726354516951070) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761367) (lf 134151224066056) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 1107996566926999560) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1319071) (lf 7896026197850478526480) (lf 8560235099588448108586) (lf 1319071)) (node (lf 1564833) (lf 9298140890235679752232) (lf 1564833) (lf 1564833)) (node (lf 67626072629275) (lf 765700457674129434) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 9076707889463073259534) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 1107996566926999572) (lf 40134926016521)) (node (lf 11879702695) (lf 7527091320773662916632) (lf 11879702695) (lf 11879702695)) (node (lf 8043708269824413548682) (lf 9298059835337991585850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1777825) (lf 1157552661676752978) (lf 1777825) (lf 1777825))) (node (node (lf 1946361877) (lf 3162451) (lf 8560199059796312801302) (lf 1946361877)) (node (lf 105015642742935) (lf 9297933718055750565916) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948559) (lf 9371927891819419615318) (lf 16174948559) (lf 16174948559)) (node (lf 16175161519) (lf 1107970178647539720) (lf 16175161519) (lf 16175161519))) (node (node (lf 6862900449933387776138) (lf 3391869) (lf 765703204305715238) (lf 6862900449933387776138)) (node (lf 8389107757) (lf 9150422816960100646942) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631495) (lf 88520216494094) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 909805195020632078) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059377319) (lf 6198808653873847435288) (lf 107760327360562) (lf 100617059377319)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 999919527894007962) (lf 1157559254988521498) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114783935) (lf 1062931982679457812) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13758603403) (lf 3522861) (lf 693636809342795798) (lf 13758603403)) (node (lf 3288702993) (lf 7527172385566955733016) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 9150566947541339553850) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621357445551554600) (lf 1157560360539963508) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10256777044239291973655) (lf 3408225) (lf 7305658335394219212826) (lf 10256777044239291973655)) (node (lf 8120639541) (lf 8855274910680699322396) (lf 8120639541) (lf 8120639541)) (node (lf 133605361361107) (lf 88520216551438) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132188794928) (lf 909820588183601160) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14832345243) (lf 878300893584719896) (lf 909818392381833254) (lf 14832345243)) (node (lf 4228341791) (lf 9298239963929923944478) (lf 4228341791) (lf 4228341791)) (node (lf 8120901719) (lf 108862456250388) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 7231817309306648477710) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637749927) (lf 7600770210677578252312) (lf 1108015258624950322) (lf 15637749927)) (node (lf 179226167279687) (lf 7527172397661583638574) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832804045) (lf 93467145814058) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 765703198936973332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1216014783430656015) (lf 3506491) (lf 747680009703178262) (lf 1216014783430656015)) (node (lf 1378133375436881971) (lf 9298086838244058185752) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 43435743043599) (lf 8855401035659521736776) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266859) (lf 84664140333064) (lf 8255266859) (lf 8255266859))) (node (node (lf 48929945346057) (lf 3244397) (lf 1107970178647736346) (lf 48929945346057)) (node (lf 33539064487963) (lf 9298239962830412316700) (lf 33539064487963) (lf 33539064487963)) (node (lf 64327403610133) (lf 141298384551944) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305913909) (lf 891820483057057800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550765582) (lf 1135043458626453624) (lf 7748515309948968140842) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 8043618178033072422952) (lf 17114325167) (lf 17114325167)) (node (lf 16711885001) (lf 1157518572789252118) (lf 16711885001) (lf 16711885001)) (node (lf 67627146502203) (lf 945833992576712718) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 837765199746654346) (lf 7822176175558769311768) (lf 1107993268660912196) (lf 837765199746654346)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523603999) (lf 141300800766002) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 1044928579017981972) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11208417415) (lf 3391773) (lf 1107993268392067092) (lf 11208417415)) (node (lf 1548461) (lf 9150368770466037219352) (lf 1548461) (lf 1548461)) (node (lf 1486237360290627659) (lf 9371909859828724056118) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 106390194915959185433296928) (lf 1157554859894734918) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 10035244966473436872712) (lf 3162443) (lf 7305793441184017317910) (lf 10035244966473436872712)) (node (lf 65424767508503) (lf 7822131141761518780444) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639757) (lf 1107967979624251400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 120407194837147) (lf 3408249) (lf 1062934182642941978) (lf 120407194837147)) (node (lf 855787295844155546) (lf 7896026205547059920926) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 65426781003847) (lf 17247977480) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 115456908869640) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12148121769) (lf 7896044212248988041232) (lf 8707908131370195288106) (lf 12148121769)) (node (lf 1548449) (lf 9298275998224501112872) (lf 1548449) (lf 1548449)) (node (lf 121510733439179) (lf 882794047985975322) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 9076842997451894620174) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1269899) (lf 3522857) (lf 1108000964973576212) (lf 1269899)) (node (lf 11745452199) (lf 8043600154838469885976) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 9150503897146556252218) (lf 1679437) (lf 1679437)) (node (lf 2900074) (lf 115459526443090) (lf 2900074) (lf 2900074))) (node (node (lf 5704458261) (lf 3293523) (lf 909809596288811030) (lf 5704458261)) (node (lf 855785096552431766) (lf 6862999529118679597084) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027432081) (lf 9298276023513268551766) (lf 14027432081) (lf 14027432081)) (node (lf 17114685647) (lf 882796790993436680) (lf 17114685647) (lf 17114685647))) (node (node (lf 8043618171440365453450) (lf 3506557) (lf 945847186716246054) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 9150485867354883948574) (lf 12685107357) (lf 12685107357)) (node (lf 118211661586583) (lf 84671052595220) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371822262) (lf 1107963581577723918) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100067236446375) (lf 6862891440528599253016) (lf 1098987168514752562) (lf 100067236446375)) (node (lf 5704851525) (lf 9371909854331165917228) (lf 5704851525) (lf 5704851525)) (node (lf 8389369947) (lf 765703206922960934) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 747682203089190932) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13758734481) (lf 3227955) (lf 8707556839604143472662) (lf 13758734481)) (node (lf 7583703057) (lf 8043681219631762702360) (lf 7583703057) (lf 7583703057)) (node (lf 15906480331) (lf 9298239979323086733370) (lf 15906480331) (lf 15906480331)) (node (lf 132506789159081) (lf 675618010907656200) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615985488019) (lf 3514795) (lf 7231889373497756303386) (lf 100615985488019)) (node (lf 12416639157) (lf 8043681221830785957916) (lf 12416639157) (lf 12416639157)) (node (lf 133605361344659) (lf 141303082745889) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175177937) (lf 1098971775351734280) (lf 16175177937) (lf 16175177937))) (node (node (lf 17044242358287) (lf 963877532842246168) (lf 1107976775986495526) (lf 17044242358287)) (node (lf 8523341879) (lf 7379481348182792060968) (lf 8523341879) (lf 8523341879)) (node (lf 5973385241) (lf 141301337702420) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 8707610878401625505806) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1044936280432255142) (lf 8855148807692109463576) (lf 7453376426261984362564) (lf 1044936280432255142)) (node (lf 118210990497927) (lf 9298077843139431333934) (lf 118210990497927) (lf 118210990497927)) (node (lf 14832738461) (lf 1157536166317735978) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 909818389160312852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 96217938927759) (lf 3440961) (lf 7453250300183650320406) (lf 96217938927759)) (node (lf 1482805) (lf 9150548914451132366872) (lf 1482805) (lf 1482805)) (node (lf 114912858300615) (lf 9371927884122838220872) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 107756703088648) (lf 15906726059) (lf 15906726059))) (node (node (lf 101165808427158) (lf 3375473) (lf 9002893898167406329882) (lf 101165808427158)) (node (lf 34638576115739) (lf 6641584558137745408030) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400518164) (lf 3355713544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675405039931916340) (lf 1062957271447273480) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 105014031999119) (lf 6420151563962208682000) (lf 882798993640816682) (lf 105014031999119)) (node (lf 516153) (lf 7600959370658021179432) (lf 516153) (lf 516153)) (node (lf 51133398278219) (lf 1157536164975558678) (lf 51133398278219) (lf 51133398278219)) (node (lf 13946297033705294348346) (lf 78073513263118) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1053944579064422538) (lf 9150341748868272947224) (lf 9002920943954426413126) (lf 1053944579064422538)) (node (lf 119310502125765) (lf 8043618185729653817398) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070879) (lf 141303619682354) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 93466675986452) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 1204363) (lf 3375385) (lf 127550328553492) (lf 1204363)) (node (lf 11068532865974057410602) (lf 7600833261072361553944) (lf 9076743951245441122378) (lf 11068532865974057410602)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 14966972575) (lf 1157536168062566468) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198828687) (lf 3178821) (lf 9076563778673043652630) (lf 113811198828687)) (node (lf 11363716799950966136882) (lf 9372062965723380514840) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609439695047) (lf 9372081006510169096264) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930667) (lf 134148203380744) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269787) (lf 3506545) (lf 8560181047596826542106) (lf 1269787)) (node (lf 32439015923739) (lf 8043537107742221467678) (lf 32439015923739) (lf 32439015923739)) (node (lf 134704470319301) (lf 107760797122568) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 945864778902454280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140627843104910) (lf 8043483056850111528976) (lf 891806192895574058) (lf 8191210140627843104910)) (node (lf 1056829) (lf 9371846801737359360040) (lf 1056829) (lf 1056829)) (node (lf 52232909905947) (lf 1157554856673509398) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732084797) (lf 882783600478027790) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2751602697) (lf 3490079) (lf 1098987168514752532) (lf 2751602697)) (node (lf 34637770743847) (lf 7527082313574408159256) (lf 34637770743847) (lf 34637770743847)) (node (lf 129206509478091) (lf 9298239977124063477814) (lf 129206509478091) (lf 129206509478091)) (node (lf 1826977) (lf 1044946175029739594) (lf 1826977) (lf 1826977))) (node (node (lf 11879456911) (lf 3342667) (lf 9076680872263355498518) (lf 11879456911)) (node (lf 34638307581975) (lf 9297870667660967264284) (lf 34638307581975) (lf 34638307581975)) (node (lf 7583965261) (lf 9372081009808703979598) (lf 7583965261) (lf 7583965261)) (node (lf 139104127393965) (lf 882790193923571720) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 120409073885339) (lf 3539321) (lf 7305676356389798494246) (lf 120409073885339)) (node (lf 4094124077) (lf 7379535385880762466334) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038939215151174) (lf 1157518572252381198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684415537855774774) (lf 675618010907705358) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1474732) (lf 8043699229632225706000) (lf 891820483057057842) (lf 1474732)) (node (lf 1450145) (lf 9371729710346070769708) (lf 1450145) (lf 1450145)) (node (lf 122610245001371) (lf 1157536165243994138) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 765694402843820052) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624270987) (lf 3309867) (lf 1099008059235991572) (lf 13624270987)) (node (lf 11745419407) (lf 7527109335172172431384) (lf 11745419407) (lf 11745419407)) (node (lf 12249052440094493458500) (lf 8043735281518988918842) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1908841) (lf 127554154348648) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3424599) (lf 9076861016248450646038) (lf 1237015)) (node (lf 1107989974220062870) (lf 9371765730346996776988) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033618231379) (lf 9298276025712291807322) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654084772014) (lf 1062940778772611080) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 51131384569883) (lf 3441023) (lf 8707745999584586399782) (lf 51131384569883)) (node (lf 12684992669) (lf 8043735266125826129950) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 93469293232148) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 7305586271203111387150) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241161) (lf 6346391613663047041048) (lf 1062960569982206002) (lf 57727112241161)) (node (lf 116561655931074) (lf 9298276000423524368428) (lf 116561655931074) (lf 116561655931074)) (node (lf 8389369933) (lf 1157536166049300518) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 909811792090447892) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112161730035850) (lf 3391797) (lf 747680004871340054) (lf 112161730035850)) (node (lf 11879686313) (lf 7600977376260437671960) (lf 11879686313) (lf 11879686313)) (node (lf 15906480325) (lf 7822338331533634011208) (lf 15906480325) (lf 15906480325)) (node (lf 136355079848104) (lf 882783596853706760) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7895918115861830975622) (lf 3260771) (lf 765696607235948570) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 8043744272225569259548) (lf 12416622745) (lf 12416622745)) (node (lf 8929206034056095482002) (lf 2214756360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 111055640870920) (lf 16577896691) (lf 16577896691))) (node (node (lf 52231030431771) (lf 981891931754414110) (lf 1044928579018047530) (lf 52231030431771)) (node (lf 12819325103) (lf 7379508369780556333096) (lf 12819325103) (lf 12819325103)) (node (lf 14564384981) (lf 141303619682324) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 7305676343195658960910) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1342104577880981547) (lf 6420223625954293252120) (lf 9076707919149887209540) (lf 1342104577880981547)) (node (lf 963883583311200390) (lf 9298239972726016966702) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523604059) (lf 1098971778372239402) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 1107976775717404692) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 172041) (lf 3490073) (lf 8187691028) (lf 172041)) (node (lf 11879686315) (lf 6862972505321892069400) (lf 1062960570922008650) (lf 11879686315)) (node (lf 1044953874296258756) (lf 8855364996966898057270) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 778329) (lf 1157559257807093828) (lf 778329) (lf 778329))) (node (node (lf 7600842271574581174410) (lf 3227975) (lf 909809593067388950) (lf 7600842271574581174410)) (node (lf 16443187381) (lf 6420178592157042720796) (lf 16443187381) (lf 16443187381)) (node (lf 122609439694991) (lf 9298140910026889052236) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722466349) (lf 765694402843820040) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738740763) (lf 3309941) (lf 9076707896060143026202) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 6862972508620426952734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990910679573217476) (lf 141301337702408) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1135043461982863572) (lf 1044946171204288520) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 270365) (lf 9297870661063897497616) (lf 9002920928561263624234) (lf 270365)) (node (lf 1564861) (lf 9150512894450206359592) (lf 1564861) (lf 1564861)) (node (lf 67626072694859) (lf 88520753365014) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 7748542316153569624078) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4899282953) (lf 3227943) (lf 1044946171204288532) (lf 4899282953)) (node (lf 11142112670088899641358) (lf 9150395792063801491480) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 129207314800843) (lf 9372080996614564446262) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810593) (lf 1157560357721391178) (lf 1810593) (lf 1810593))) (node (node (lf 14161207443) (lf 3490125) (lf 9076689879462610255894) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8043537106642709839900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965201) (lf 9372081013107238862932) (lf 7583965201) (lf 7583965201)) (node (lf 1135037413930401964) (lf 1044919782924828680) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407194820747) (lf 3277179) (lf 8707628905994274553894) (lf 120407194820747)) (node (lf 4094074909) (lf 7896044219945569435678) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 1098966829294845966) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 78068681179150) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 161631296618535) (lf 9372026932528314974224) (lf 1062957271447273522) (lf 161631296618535)) (node (lf 1614019) (lf 7527109346167288709164) (lf 1614019) (lf 1614019)) (node (lf 999920078253867162) (lf 1062938033081122842) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 115457138711704186634616894) (lf 909809593067159572) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11611021451) (lf 3440941) (lf 135248118464532) (lf 11611021451)) (node (lf 3288719401) (lf 9150422813661565763608) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 9298122885732774887482) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 1157560360003092588) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47832447049751) (lf 3391835) (lf 6272640667264605274138) (lf 47832447049751)) (node (lf 8120639543) (lf 7822257242551085383708) (lf 8120639543) (lf 8120639543)) (node (lf 185823505596499) (lf 9372063014101892137072) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974385) (lf 93461844148232) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020239958042) (lf 878288798956634136) (lf 9076689888258703278118) (lf 10478164998020239958042)) (node (lf 1564735) (lf 9298140884738121613342) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 17247387668) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 675618017618608142) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10920940896786848227336) (lf 6862900447727854010392) (lf 115456908869682) (lf 10920940896786848227336)) (node (lf 1468220762757857351) (lf 8043618181331607306286) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853197) (lf 1157559255793827878) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 1098962979258581012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43432789811215) (lf 3424567) (lf 8707610882799672016918) (lf 43432789811215)) (node (lf 16174686377) (lf 7896134288639582126104) (lf 16174686377) (lf 16174686377)) (node (lf 44535523139655) (lf 9371864833728054919240) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 1107963581577674760) (lf 7315742795) (lf 7315742795))) (node (node (lf 7896026205551422750854) (lf 3211625) (lf 945840589646479386) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 9298140883638609985564) (lf 16711622809) (lf 16711622809)) (node (lf 64327135158341) (lf 141297310679048) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 134148203626504) (lf 2007157) (lf 2007157))) (node (node (lf 86441664234464075638292494) (lf 1117024662070427760) (lf 93466676052010) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 8855256902879259574312) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 725164212468531222) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630683) (lf 882783596854001678) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1342130966965370923) (lf 7379454317788934766616) (lf 9003056050843736145988) (lf 1342130966965370923)) (node (lf 57730333745223) (lf 9371765743541136310324) (lf 57730333745223) (lf 57730333745223)) (node (lf 6376054815) (lf 141298653675562) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 891806189405683732) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 10134610055) (lf 3277083) (lf 1044942872669356052) (lf 10134610055)) (node (lf 15906218155) (lf 7822203197156533583896) (lf 1098993765987549266) (lf 15906218155)) (node (lf 50033081294923) (lf 8855401025763917086774) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056861) (lf 1157540566243360838) (lf 1056861) (lf 1056861))) (node (node (lf 26939175854089) (lf 3424585) (lf 1098960780235522070) (lf 26939175854089)) (node (lf 31339772796967) (lf 7379409283991684235292) (lf 31339772796967) (lf 31339772796967)) (node (lf 13893165199) (lf 9298276018015710412876) (lf 13893165199) (lf 13893165199)) (node (lf 13429734148749316948012) (lf 945838390622994440) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 87421711769747) (lf 3277175) (lf 9003056027753991962650) (lf 87421711769747)) (node (lf 855787295844155546) (lf 6862999530218191224862) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106587159) (lf 141303619682312) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982617780) (lf 111058862293000) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1319069) (lf 9150404794865009737744) (lf 8707809052178392956970) (lf 1319069)) (node (lf 2105535) (lf 9371927866530652176424) (lf 2105535) (lf 2105535)) (node (lf 104576584825608357357961290) (lf 1157518573057687578) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 909805198242299918) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 111058862293012) (lf 40134926082057)) (node (lf 11879702671) (lf 7600878297068635340824) (lf 11879702671) (lf 11879702671)) (node (lf 8634004080183119200394) (lf 9371846811632964010042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105553) (lf 1157554860700041298) (lf 2105553) (lf 2105553))) (node (node (lf 29139004497941) (lf 3195219) (lf 8707773012386257649686) (lf 29139004497941)) (node (lf 135802505322663) (lf 6715398554930970476572) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448465) (lf 9150666042126304673878) (lf 14027448465) (lf 14027448465)) (node (lf 17114734799) (lf 84670582833160) (lf 17114734799) (lf 17114734799))) (node (node (lf 8043492070650799079562) (lf 3416479) (lf 882796790993535014) (lf 8043492070650799079562)) (node (lf 8389107741) (lf 9297996769550045495326) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068499) (lf 141296774627342) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 945833992576466958) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96218610196615) (lf 6420169582758764707864) (lf 909835981346619442) (lf 96218610196615)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 1157560354500165658) (lf 1810525) (lf 1810525)) (node (lf 17114587327) (lf 1098960780235292692) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13758734475) (lf 3457327) (lf 7231817313704694988822) (lf 13758734475)) (node (lf 7583703085) (lf 7600959361861928157208) (lf 7583703085) (lf 7583703085)) (node (lf 13758980293) (lf 9298140900131284402234) (lf 13758980293) (lf 13758980293)) (node (lf 1621361843598065704) (lf 141303619731572) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1252047979033067543) (lf 3440993) (lf 9076545766473557393434) (lf 1252047979033067543)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 133604958691475) (lf 88521021857818) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161131920359472) (lf 945849385739436040) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14832607389) (lf 878301993096364056) (lf 9002956955159259398182) (lf 14832607389)) (node (lf 8523341883) (lf 9372026940224896368670) (lf 8523341883) (lf 8523341883)) (node (lf 5973401625) (lf 141300532297748) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 693632416128122894) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160359) (lf 7822131139562495524888) (lf 129750560243762) (lf 128105521160359)) (node (lf 179226167328839) (lf 8855337970971087274030) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980353237) (lf 141298653085738) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 91262820859924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1216014783430770703) (lf 3350935) (lf 765694403380854806) (lf 1216014783430770703)) (node (lf 168228903354419) (lf 9371873814539030609944) (lf 168228903354419) (lf 168228903354419)) (node (lf 52232104534031) (lf 9150548940839411433544) (lf 52232104534031) (lf 52232104534031)) (node (lf 7181262891) (lf 91262015406088) (lf 7181262891) (lf 7181262891))) (node (node (lf 84628054252200188107210772) (lf 3309933) (lf 84670583029786) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 9372026939125384740892) (lf 33539064422427) (lf 33539064422427)) (node (lf 64327135043605) (lf 93461307203592) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 909834881834975240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421577519247) (lf 1144052856904466556) (lf 8560172049193664806954) (lf 87421577519247)) (node (lf 17114325151) (lf 9297996775047603634216) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 141297310908438) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445885018) (lf 1044913185855258638) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1053944579064430763) (lf 7895963151853741735960) (lf 7748542346939895201862) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 9298140896832749518900) (lf 57729796874249) (lf 57729796874249)) (node (lf 14967070935) (lf 141301337702450) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 1062942977795899412) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13355901063) (lf 3440925) (lf 107760327360532) (lf 13355901063)) (node (lf 15906349229) (lf 9297942723055982067736) (lf 15906349229) (lf 15906349229)) (node (lf 1486246156383649867) (lf 8855419040162426601526) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1827037) (lf 1157559257941311558) (lf 1827037) (lf 1827037))) (node (node (lf 10035389081661512728584) (lf 3195211) (lf 7748515298953851863062) (lf 10035389081661512728584)) (node (lf 34638307680279) (lf 7895918118056491204636) (lf 34638307680279) (lf 34638307680279)) (node (lf 5436465225) (lf 9371909873022863589454) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 82471559544840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102814874558611) (lf 3424633) (lf 1098962979661971482) (lf 102814874558611)) (node (lf 103366643761306) (lf 8043600158137004769310) (lf 103366643761306) (lf 103366643761306)) (node (lf 47834326425623) (lf 141296773791758) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 127551536955400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12081004712) (lf 8043618164838932889616) (lf 9076843012845057409066) (lf 12081004712)) (node (lf 2105533) (lf 9372062974519473537064) (lf 2105533) (lf 2105533)) (node (lf 121510733439131) (lf 1157532866709061658) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204256988) (lf 1044913187063660558) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1400971) (lf 3162411) (lf 115456908869652) (lf 1400971)) (node (lf 12819226795) (lf 9150404799263056248856) (lf 12819226795) (lf 12819226795)) (node (lf 59928820162635) (lf 9298077849736501100602) (lf 59928820162635) (lf 59928820162635)) (node (lf 1990891) (lf 141301338030162) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3342675) (lf 8707809041183276679190) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 8043591149838238384156) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 17114685615) (lf 891803990382395400) (lf 17114685615) (lf 17114685615))) (node (node (lf 8043618172539877081226) (lf 3539325) (lf 1062940778772709414) (lf 8043618172539877081226)) (node (lf 16980091067) (lf 8043699237328807100446) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164759) (lf 141297579147284) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516011702) (lf 78073513017358) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 95668787273862) (lf 7379400274593406222360) (lf 1107994367903711282) (lf 95668787273862)) (node (lf 5704884293) (lf 8855419034664868462636) (lf 5704884293) (lf 5704884293)) (node (lf 6241869853) (lf 1157518573862993958) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 765696601867108372) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13758734493) (lf 3277107) (lf 9002704744784033169430) (lf 13758734493)) (node (lf 11879702701) (lf 8855337958876459368472) (lf 11879702701) (lf 11879702701)) (node (lf 14027432133) (lf 9372026955618059157562) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 693632409685573640) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118208171532435) (lf 3539297) (lf 7305676349792728727578) (lf 118208171532435)) (node (lf 12416639145) (lf 8043699236229295472668) (lf 12416639145) (lf 12416639145)) (node (lf 8929206034056162730178) (lf 134151224172660) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175177905) (lf 1107978974740693000) (lf 16175177905) (lf 16175177905))) (node (node (lf 34636696870935) (lf 878288799225069596) (lf 882798990016790570) (lf 34636696870935)) (node (lf 4228243487) (lf 7895990182247599030312) (lf 4228243487) (lf 4228243487)) (node (lf 8120901705) (lf 141302814277652) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 9076545759876487626766) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1400875) (lf 9150296712871999160344) (lf 9076689904751377694788) (lf 1400875)) (node (lf 118211393151111) (lf 9371864819434403758126) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980353181) (lf 1157540564364312618) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 945847186716147732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113811198713999) (lf 3473729) (lf 7748398205363540017174) (lf 113811198713999)) (node (lf 64325255864371) (lf 9371909843336049639448) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448523) (lf 9298239987019668127816) (lf 14027448523) (lf 14027448523)) (node (lf 1925323) (lf 108856348934152) (lf 1925323) (lf 1925323))) (node (node (lf 118757994471574) (lf 3408241) (lf 9076680874462378754074) (lf 118757994471574)) (node (lf 67624193450035) (lf 6715371534432717832222) (lf 67624193450035) (lf 67624193450035)) (node (lf 119311307530437) (lf 8657453064) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 1098986069003108360) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122606218043535) (lf 7600743184681767469072) (lf 7453376411968333201450) (lf 122606218043535)) (node (lf 516145) (lf 7822320299542938452008) (lf 516145) (lf 516145)) (node (lf 67626206978123) (lf 1157540563022135318) (lf 67626206978123) (lf 67626206978123)) (node (lf 13946306040904549089338) (lf 7305793436785970806798) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1417261) (lf 9297915701458217795608) (lf 9076707920249398837318) (lf 1417261)) (node (lf 128106595147973) (lf 9297996782744185028662) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967038159) (lf 141303753916466) (lf 14967038159) (lf 14967038159)) (node (lf 3227927) (lf 107756703334420) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p39944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10481b48b382820254031800f002222ca96fc3b125bb00840064b11962222744e452aba5561ff20f3c11503ce497640b925391f621126eac67703d5352633b866f1fed351e6a38d49075923ce33b81ec919f19dc20f88c5a4ba07b2459d03708ae407a458c67103d922760cc85770205222e0cc8102906301dc3f4c41f0fd224ac44f482b80460032400d2a711711fee19b830e8fa71a0432247cd87661a0c21d45178a36145c30e47b38cfe1912153c2ab054d185e20b844687c30ec41f044798f7a17c43d9441d8f7a1eca187c7bf0b960e340a8887b05ef24dc40e429b8f861b5c115c38d1206241443f414785ee05740128027012e10740a3822b00e20a6c15082a6853705040148025004e064c04a829b066e004404a8479061e19bc007861700c610f420f92e71139185e01f8fea8a4f045440b87d31146108a187c30f00c2018c108915f08ae458a187c03f0082458a14dc011028211e46ea829b054f034440087d3106206c214dc00f05560a6c43c887b0fca1f6c43988c5128220740a8860d0c2616fc2e285c90b961ecc15383d30a4e0c3c08a881325ba2052293c66d0c2e149c3fd4617899a1ddc2cbc8b90833245449642a7911622343e687cf11e6204c08a8617061d051e0ae82f7083a05040128027012a004493d82a11baa0a9c1948337028e494c08a841908f311e40348061007e457c233916888f3088410891688833009c012927b054206bc04a8dd5004a02640c98011105620bc41887cd0fa21f4c47987eb100201dc06985eb25be106433692e508f222c445987e50fb6234c467861d0a2e165a972c51f0a32165c30e88cd1286234a96fc51508da375497692df25ca018a977c3af07fe0f82976c5eb08ea146430e88d50fb622ac2238698a4a7009c9298812a5cb10f434c52df8002002401f83e722c137566ea9255807e084403042a7804e00940ae927b054e0a8417b841d0282025c0c9800f053621e443d87e50fb621cc40e81510b7e17242e59255035d4b763e787d10ffa22e496f80d28ff71a6406988f312521fea92ac095002220ac41687cd0f9e23cc409889f022a0c3c30b92ef24aa19cc2105255a5da458c01f80608c2f19b434c441d8282009401380970326025400781ff066601a40308205087a00fc020884d10a21f6c3ef887b1042054430b85bf0536034493d87fd00e21f3c42d889f083a458c95f827685370a6c153838c85ef009c11492e525ba0bdc92a52f3800200241f352f192862312975c943116120fe41f92e9925223ca96ed2dd25d604349728027004a0574114927b054e0a6c1508097001e064c9748151103a1f6c43d8d4d07194ba60a08095002217242e592e925de4bb433b81eb24ba1082977c04100c6115c22e91aea5db08848e352eba5ca009c1149255a4aa079a96ec141012a4b94013802502ba08a493d82a124a6003c42081eb0cee4b72974c67103d620fc973c7cd11e61a62972c027004a0574114927b054e0a6c15080970326003c19992e502a220743ed887b071a003c6a652e582ba0094013822924f60a6c15383330326025c30b838d10f61f6c426820b0ce24b8e94481aea5c3238c31e52df899a149a96ec0610082400a96dc86710d21f6c3ee887b103e0e3430b8150a4f706ac0688c6590622f7647d88008eeb1f1c5d18bdc8ed31f1c3e287690ed61dc43ba8cca8edf1bac93d47698f8e1f143b78c590ed231923b7c76f0ec6315a95cd2b907a54b664688892a5af08a40f752d588da2f9a95ac7cb0f924ad23ebc7d710914b4e33b92d1884649740f752cf88464b3692583d2a5971f5c41a52c9906a0f5c963c7d711294b1649587e8a58714f400f80eea55311d49545279a4f206ca960c279257f09f40d352bda53a06ba95dc7cb0f92198433183e9038a0f4c0d792b99126234441952b78f961f24326864f18494ad6326864f196d4ace057800ca5631f2c3e286c4a55f0f5c26792ad911a4aae49588b6a55319bc5f352a7922a2282952c51118294a8e2779292a5430ecc22b83c8a53f0e941cf8292a51f1f2c3e3928ea53b07140d1529b8a2a133a94cc2a30a3a4a1a94bc279250a133294ac8d111794a46948863ca52718f4266929191ce22ee47d88baa51f084c355528d87fe1982945c30724c94a2631e882d1256238a943c4cf04f64a1645e88d110c14a0e28a873aa5030a8c939527f9256216a93ec2a324cb18f4932827aa4f71f243e283a5072e1cec39e853f057949e641687cf10b609ea93bc0bf1acd49d613b885b0f9e20b40d8527385423632938c2a304f549be473863ca4db499431e526b8cde495a912d225114149a614192678c7a09e4932c8e724c723ec42f5261a45207b292fc43d24ad329638f8ca4a4a300ec9284be7a49e108a5d1c7cb0f8e2f9c5d1525d908e496e46888a4a4b3110c2105257a49e108292ac84124a71f3c41681aea4a3006c006524fa4622282926c3d7249748dc44f5249913a491e4948886a48b1f243e2853b0e752f9e3e587c70d1e1a445f35243838a06b25d1cba50d162e8a920c2ab036148fe00b800ca47b00ec006523b8c7a0f5c91cc8e3246f24ac44652358c7a489c0f75233922a210a918c7d1245f239431e522d8f9e20b40d9522b8a7a139a914c63d244f210c912c91511c9488e0d992219082487e495882ca43b1f2c3e2823d0d8d) (ReplayFast.packedGroup 6 0xcd4378855b0d1a13f410588c31242213a993c0110326026404b8027004a041c0ae81470ff606044e289b313964c9c99a9337868e069a99ac19702b20eb42ee85df04ce274c4f089c706624cc2999c54f0ad215d42b789d913be275c16a86f50b86148a998c5c70d224cbe105844b10a622be46e88aea65b0e3420e932b90f24ca64a18940a64f003c3dd87c50f8e1f244f189e113be0cc437982d5051a219c3ed887b071a0d5c1ae811101a2204c992c92b0ff94c8e3dd87c50f8e1f244f189e113be0d84990c33105aa4b9637992e48303009408381470ff6031c03581950302060c1b9838f0c3e181c0ac92eca63f28440388a56a63b1c743908a7c95fb0ebc985805507910a1619282cb04e60e3457e8284a63724dc4335319944201c453b5317941a01c451b530b875e003441592ff83ba0084208482b83aa0ebc1ff882aa5ef282c0388a28a5db26dc03889c0a5cb0a341c68afd90ce24dc43d45238f8213f446087db11aa247430e85230e9d051e0ae8107018e00940138097032601ac007814705920e441cc92e715fa271417282df13962734987831b11652bf61cc839105d62bf418d8b00902b15d43af428b822a22e40f3c9151029051e01280c725ca05740148011001e0264013828b0ff6051c04b92ed03ce02540c9815d018e4b943fd89c513a205040ce806900c2271c97b80010666275c2e2815110421f7c4288205061a4c2a0f3c02513960e5c1c78141020e0254007801124aa069c0f38fed061a4bfa0f3c1ff004a009c4e28221065e00a44e8894f020e064c007801103ce0f24950931708ca13142c985b313b5079e04a814124aa009401489d1004e271408380990326003c00892f700c6274c02085c902a220843ef88ad0896111c2ca89db0b9a16c42fd87a30b6617e44f189e10a0e27543b3878300e2079c7fc52f985aa0c3a976c02525ca00a40138141012e064c04a806b001e4bb44e28141033a495497c53118616457a976c025004e271404a800f24aa069c133821d020e351c18e830d139d4b6e26280b281fb031c07e4d4d8cbe1d823fdc0c726110a2e0a3814102ba041c0638029004a009c04b8193012a01ac00780110516001c03080631a9a0b241c88399074a4b9c98889c505ca0b7c4e589cd065e4c3c459831703e2085c4e483590ff64b6c4f0828d0dde4bb2987c32f261d353604a8141000e018c030819300d64b946a6839501fa27144e88397071e041c05984c5033a272c98bc32f04424bdc4eb85c502a2207c3ee88c309f61bbc37b92ed13c14bde25c856f07864bdc7ec4d4d8422353298ac199111618cc1d64d4da61235344e253138cbe1c3a434c151051a207c49088688517050404a925505154c461d192fd85d629a2972c10700d606540c0810725ca043498352f9a5f201a26a6c1071a9a099c10e92fc95fb0ca416482e705d60b8457e8aff261f09cc1a8930da5b60a12981c3411b7f099c1d64d4da5ce36fc19d8d4c8517051c0ae8107018e00a40128027012e0264035800f00220a2c986839107324b9c18b88b32606074c0cf82e713894c360a0809500c20004034815d020e031c0c9806b26124be41c78393072e4c2c194810d26064c1c4e289d103aa069c149930d1ffe0c1c7f6530d8dde12e423383c30dca275c4ee85c50f86054440f88230fba1f84461893d09fa1e5c2ad89e10e12277a985c393069e031c984815d020e064c97289c7138a27444e7833306ca0d9c4e681c3018e4c247eb81dd0532191c32e829b13b94be6984810725ce4be41949303138e27144e881d503a212e497e839f034e0d144f085cb02a220843ef885104161a1434686e513b94c260cc80fca5f34b9c97c839d01fa273c19c81a6a60f0e54035818306e618842fe86071116286c0388a70a5ef075420952e7832a0602972c39500d6060c1b483730c42181c44592df949201c45074dbf862e4bdc0c08d4d939e2274593428b828e057408380c700520094013806b001e0874145839107460c5c0c088b32606074c4e28a699606291e2bb80fe91672c0417589ce8517086410e815d020e031c012802700d60a2c0ce92e525ce03f44e2818306d217f44f6810d13f10a2e0d2800f044222cc6a48219043a051c0a0815d020e031c0148025012e064c04a806b0022291c194810d25fa0d3c1ca839701fa4c0c96f80630002002453485c902a2207440f87db0fba21ec4348ffd060e3ffc6a683c9078a0e342b78dbf13960b2c14582d5139a1bbc4ef82b70eb936fe1b78373038529a64e98dbf14d14b7e0ff843d00ae108496f88a50faa211c44f87cf111a4c1c18381eb200201c41e953079fde4c1623a83d2a6073f5c1838fd4a5fb351c1838d4b1a9e0eb2523c21d020e009404b819300d6003c97c834f072a03f497e8a47139e274c4e5836506d6172419789cd13c6054416587bd2603208c1c687e11101291e1ca818306d217f43038a47149a105c52452fd80d60094083821d25f20e5407e800f0022015c97d81d5203e041c014802500d60ebc22f800d00424bf497fc31f139d4bf61ca818306d218842088a44a5f7003c7f452f9862e4bdc0c080fd139d4bde0ca8199139d4bd66a08d4307594bb62ed87a4970b27fc44e8b84a5cf4b940c083ad138a18cc44552e5832a06644e24dbf8bfa060a6decdbd1b7e0eb2459c00f1166)) (q (ReplayFast.packedGroup 6 0x25403580110306046418885690aea15bc98e874110e610f402f901d149e07d41fe92a11ff640a481a81e303c211d44184311812a0c4425c88728c871d0439e86430dd600341ee854890e70674032431182aa18ea153c9b906ee0dcc1b78369072e0d3c27c8195022200a40128027012e064c00782a713de26d450089ed13d6279c3de832900e205244f9881b103a181c25987e50fb621cc43d838d059e0a644fe83110aea1dcc3b3863b13f217444ff42a7937213e40ca8111018e009404b806b001e0a9c43a860726be060a43ac37706e60dbc1b4834f018e064c98c92df25da4d7c3de8329260e0524529877310460c443f08874a6cb26fc5328a4514661ef41948149103620743f287db10e621ec1c682cf0532298418887730ece297453187090ba21e829b1c6e70e794d7e04a9359833a2942993ca7300e22872153c9b906ee0dcc1b78369072e0e4c27c8195018e00a4012809703260254035800f261e4d3c30384b3054e060c2b483d90a9218ec0589326a69f4d3c53242a7818e06540c1815b012a4d642ba8741007a4d7c00182a7084f109c03142a787fa070c153536187fa126a9afc4b3012a04f49ae935b09354d762128062a6b70ec41ed800ca6b312cc04a863b264e000c997865d0cbe070c3a082a707fe4d4624d93498cfe1b1a153c025004e003c0088fd9054e4072993c03d264d4cbe0e181dca64f04f42e78062a61f064c98b92df25da4bdc516c2cb261d26e627c8195018e00a40128027012e02640c9809500d6003c00892e70312188431186250bfa180c30386091372045c08c811b145a0d0c1d6932713de28044fc89f713e627b43de8773070e01c44fa89e704be01941e1901ea64f0d0c1d6826f04c21b2a980c00d25f30ec42084dbf85423f9a516c193145a25444f48a0113e627b400687bd00e20a144f389eb03760af2516cdbf0f7a28bc5168a649b7f064c6df931f269a4d126dfc193145a36fc13092f725be0a1498b82c1057a06e439d8643001936fe0a983ac945b197c6a684110ebe1b9c51649b9818e01ac0ca81890c12180c2fe86250c3e178427c8111004a009c04c8193001e00444dc8dbf136a28044fc89f70f7a16fc1c3814b13ea206c40e87e50fb6233446a861d0a2e15542cc89fd0ee61d9438589ed13fe0ce43d04dbf812a01ac06392e7032a062431289b926062942543c51f08ea29ba529c19326324bb498b814906ba0a649804a51807a0182380c65f1a9a1d7c3808742949f280c0388a06945b0ec49a5874300420af24dcc0c700d606540c486090c0617f42f084f9022200a40128027012e02640c9800f00224d4451789b913d226d44fe89f913ee0cbc9ac49b9804a13e4063806b032a06243048011001e026404b8027005204449a88a2f0c0617f431285e103264c9c9978003001628b44dc4a2f8f7a1f045434a2d818e01ac0ca81890c0e180c311862109f200a4012934d057a4d2498f49bb861209ea4dcc1a71b7e0c8c4dc8349145a0a145218a3f137629041ab92f8945b26f45278a3114a6294416a835d061d26e651689b9145628bc9acc5bf0292155440953578fc6237a997c06b018e4b9c0ca81890c4a4c9c2fe932ea6ab092c9a4c1d52691289e5168a29082e289a9a8c0c700d606540c486090c0617f4312861f0bc2064c9a889e9136a28044fc89f7065e05243de85bf103620741c387e50fb627d446688d50a2e16643b9876513da27fc19f93538e0e1e829a8c06b032a062430486070c0617f431286230c424b9c0c99327265e000c005934b263e29949a6934f8f7a4d129a6c1b505794d2e32f934987ce10429a2ca33144a0a14522532f807a04f2993c195034e099c19d83ac89f30654063806b09f20e440c4862101fd49fe93f87fca5fb1f7448f49dd8296204e30e881d126e235227cc19501f90e1e2dc84f883034c040a44147926e2132088c0c70052009401380970132064c035800f0022041c0ae814703020e441cc83a325ce0e1c4d989c505ca0b7c17689cb139a277c3e082850222204c3e787fd01a605642dbc5b70ba617644ed89d709f3178c27c48c387860192142c351050913ee0f881b704950e1e1d180c725f90aa63e0828d10ce1f6c43d891d071a0aa43a74181828e05740838029004a009c04b809900221fec0c089b3138a27440cb9327071e0e4c1cb838702b217642ee85df13ae274c4f0819d138e0cd42e0933b13ba12fc32e86e50d0a4cba213c4b90936115c213840d0cba1b1a1c3d327071e05740128011001e064c04c8097020e051c3fd81811366065c4e581590b6e174c2ec85dd0bbe276c4eb89d313c20e1c3df86f7268a1db43cb893912761f743ef88c3115a13ec2c8844689f31544263861d09f24d1e46a893711814d161a789cf02220d941b58813139a278c3e782cb0f7a1ff41c680d3110215442f688db8fc2236c30e533f86ce4cfc4e743878b824c9c1a7818103260264012815d028e1fec1c38325139e04441b2836b102627344f187cf0ffa034c2a885ed0e424d0e30e88d326831f944a0841ca67f0d3c1b68375139a278c99ec7bd05094c9e0ae80250022026404b8027020e051c3fd81811366065c4e29327068605642ee85df033a274c4f089c726630cd4998533b8b821a3c99753398c42126a99ac3db0045213e3e387c90f9627844ef89dd0b86) (q (ReplayFast.packedGroup 6 0x3f3421e84b908ae11943388fc70faa05242368a870926107c31086050822227c43a81d50f9e0a547de882d045206aa3eac025012e064c007822303d6211c3ea88a5083e01bc99f89ca82930d3c0c992ed25ee4b9c19781490aea207499387db05aa22a643d838c8c1718f491381ea89f30a74003809502f6044400784f8854f34ec69f82a6853b1fec08c81110052009404b8193001e0a741a7838f072e182c4e8806d14220dd41b3836d26ca4d3a305c29d072e0e540888029012a01ac00780110c163f0c0ce9255075e01840348041087a11941e184671f8e3524454846d150e107c2fc85ff113e13843e78fc9111a26e42498fc49373147c1e848a98222003c04a860b24aa3efc14e87fb023200a40128027012e22a4111836d1f8226e41228fbc93730a8493d806f146d22a60ce8d3d018e4bb452788a906660d941b58a531f811ff61d7882b001a06dc0ee460b853a0e4c1cb83950ff60444063809500d6003c0088fc324aa0ebc0d38fbf03fe088430584b30ffa0f24950846500ae2a1c310930a8ffb04440078fcd0ce200447e1839300521ff411181eb10821f3c44689b907fe289e12281dc937311b41e98fc48ffb01ac007811100223f0c2b780c709660e4c985800100821ff47e38397023200a401288751372187c281850b09363f247e78d4d07b20ffc7e581dd056e3f44290874714f926e62b784b3072e0e540358a870bfe124c208865d0cbe075436382c311e718fc39d487588da003c0088fc307260de499782f107fe23cc7e28849258e0f4a3fec4b3072618141ba837109360ffc997460b8222003c3fd829d0726069c0088fc3075e031c012806b0c160f2495084b908ca015c4dc930a8c17003c04b80250ff60a7443a8111012a49547df81a704423f3433881ff1a7a00447e180290ade0f0c031800100823f1c973822306ce0db40f588411086211c7e087cf0fa21f543fe888d11722294981860b07f64c147e2460b8222003c69e8397072a009404b81930c76182c28a85f701a6035c513806f050a2922305c00f022200447e183af023200949a5860b0e8215ec7e88423054a01bc4e6530386da13a4007811100223f0c08c8025012e064c2e68503144e3f2499f806f09964c060678a36a5cf0e5c1c9834f03264bb497b832f029220743ed887b071a0b2c16a9317264e197c3af82b703b921d61ba837106d64c3a14ec7fb023204440148025012e064c035800f10ea27444df806d02d205ac0378a1114ae0984973883104c20ccc0a4881b103a20843f287db0fbe250443d8851040a077c12581b50d8628cc53287bd083a0a741c652e79a7634fc1d68afd843a069a43ac7fb023204440148025004e0254035800f002213e443a846d1a7634fc7e1930324aa01840348fbf008210f423284671f8e352420f889f11421f3c3e8882d10ba2a1c31086050bfe2bf41d681d11f7a4b7e11481ae95fb34fc13e82911f82353413b8295054a1d047e84a8789664d8431d4a0d939a01b45064875812a13e4063806b1a7634fc7e1930324aa0ebc03480611f7e12e423283c308ae00047e389b90c7621d41d6833911523f049a6824b26aa07542fb84110a6a15047e48fd11fa60a942c78a3c90eb09840e88fbd045221d24dccfc7075e18842b483fd03c63f145438fc89153293c96f81e110eb2c440378a1489f334ec69f81a704ce0a9e10e83ac83c716c4270417b833a0182096c3af078d046608880c70052009401380970132064c035800f0022065427c817b05920e4497381890bc217f430186070c1204b408d81170232078c4f78a0113f227dc4f687bd06ae1dcc15382e305ba27f44f4871b064a16663d78517a6560e32153ca010f7a27dc1c389f50ee60d5c4f58721050a1ebc4f4894105d21f944fe8741203a234c2aa83c30c3a16ec4f841e38c460e941d08391032601ac17282df05da4d3c51781e30a2e0a9c00645178c4618841d783b108150a9e0db824b0d0207ec362865d04261b920f1c19325ee4c5c14292de825b031c03581950722062430486030bfa187c2f083a50732064c09689b5140227e44fb87bd0b7e0e1c0a589f5103620743f287db119a235430e85170aaa16644fe876526a627fa096c0c700d606541c881890c12181c30185fd0c46188497383a10592064c17282df05da28bc0f182a712b24d3c094812d034e13ec00642a785ca0e841c882a70006002c0d3821126a90a9e1d08391054e0004004804926a90a9e17283a1072204f40d384fb03e2092c0eb930083c7064c98c92ed25ee4c5c197835d14a64c320bdc4f9032a031c0148025004e01ac4dc836f06e60a9c0bd89ef12a2279c03889f30c0e060c08b811926b600340de802282f70a9c4dc837706e60dbc1b4839707260d3c27c8195018e00a401280970132064c035800f002205ec3038183022e046408e81e314ca2914519934f14ba1ef43b985e702aa21d431d88a914c21c7416787af12821f9443c838d064e20c2454c5710ad629641c38a5a90eb179c3de84b50962297c52a85bb0f6225043f288a908961a3c418c19d1409078e259935b09360ecc33f84390d8e19743728455081905ee15389b9071e06540f1861f02f60562188cafd21fd078e01284f913720dcc0078193012e0da496f836f262e0ddc98c87bd050a4bdc014931f054e0e5c0ca815b018e) (ReplayFast.packedGroup 6 0x27744dc875f0dce0dd41b687428b6f01b406381930292282c2db854f0ad215d42b78a19143a285c16a86f50a46170450989bf80be069a2dbc4b300da254c0b58169032601ac2db8a1d0f820b543ff8a19019e28344f289bf0f8e287c501c33125c926fe0cb89bf0c7527962e985d914360e1c50b49bf85aa1f042fc86051436288438d8599141e279413389bf1405166616a87c10b311ffe25985ff07b226e424d87c50f964d222dbc4b300da254c0b58169032e064c03587c90cbe35344dc875f08261bbc50c8719019e293c5068a1b0e5e28843de8387142e1c1c5818a1e88f300440078099012e00940148119027603f40638193139616dc1118261267e4d344e6847913ba277a23cc13b032e046401280970326003c3e082d5050a11e44e78077067a1fac1d687d10f8e1ffc4f080d306621bcc2aa82a888f30b543e08197050a273c19e83ad0f8a1f1c4f189e106ba1c74198851708f127760cb87c9266e0eb22dbc9cb032e031c0c9806b02922c442db854f0c5215a42ba856f266627644ef89d713c21f0416a86f5070e0d2c29189db02b217040908125053a274a2dbc9cb264612cc4a78197137227642db8b6713be1f044ee4b678966197c6a684130ebe1bbc38c872f149e278c4ed87bd0bce0d841c389d70e0e2784581c3310b7a1d94556c7af0f2e25044a189328b6f253c4dc89d91396273455689df0f820a144e785b710570cf4259819702b2047c091935b082220ac2054aad8966197c20883db265e099c0d34a4780be274a4eec9dd0b6e18ea4eec2d50f8217842fc860513b6278c38d836113ba27944e78599864a1dcc2cc49e5832e0cf41b283ac93bb0d8416a87c104ce271c4dfc32d265926e625981970bfe0f6431d840b0bb226de2ee83c881fb065c07e49b586da4d320f1c1e30b5904ee08c81110052009401380970326003c09d82c9136a26dc4f78b03155a0b9c177816916ce26e45c149b785920b9417582ed144a27444df89dd14c126d609d83a107220b2408c8111018e00940138097032601ac00789b7148e27144da806d02d201bc4f389f314a20604194832f066627b44f489e505ba0ba40f889eb0496033c36189f7038215a42ff83d90a9a0004001864294a31ef43618a00948f0e8c516c0c7148d26de09d82c9023204440128097001e0b9416f82eb05da26dc04a806b24aa28561d083911393074c12549b7832628344db806d06b226cc4e589b913bd26de4e489b7141628744eec16913730cbc3e08180829701c403789c88277046408880c70052009401380990326003c09d814b13de2c0c556888b02d6153c2b9857916fe2e0c2e287c113b9052e09d81190222031c0128027012e064c04a806b113a2714036816902d601bc0a589e6884f0d9c1d6414b8022003c063889d138a26d44f9814b096600f40318a2d13d2109c1ca839706ce0db409c89eb0bf2173c067863b0ad227da213ca510682097c01e80631372109c09c8a15026928b64da800f1a7a0d9c1b689ed145a27aa69eca5104be00f403189f3137204e409a85f9142b173c21287fb816216aa0a5c0c71a7634fc7e18d3d034a068c527825f068227e41d685bf06ea0d9c1b6814b140227b44f5881b0ee6033c3f289f7128215a42ff83d90a9a1c643d7417b8786102a09dc119018e00a40128097032602543fd817b027627440368a11001e294450a935910e928564df800f033a28549a68a25148a28b451944fb86ce13ea6a3c88d07a9294e2fc863a854f15bc2884149854e13e209dc14926be05ea09cc13b000e04e2527c3af096617e44528a870c7610942b783c8938317dc31d46e58f9612fc37247fd84c21ff2213c6250c4e0eb20a4c17b0ff60464012809703260254035800f0292001c0d38267084e294c1b3836d0276293c03789c100c6289e2fc84b3072e0e542e784250c76126c2018a2694a7109c3fd817b0292069c0038119018e4d340128097032602540078063142a04ec2bd8a4f00de2704212843d04ce088410e8a53075a356c9358d6294a735849358d58938327045148a49145a28da527c9b3139a273c51689ca942b0cec0f88318919f1f2c3724427812a031c08c817b0ff6052400380b1004a00a415384f900c6285404a8149000e018c03580c7023205ec3fd80030162004400781a7004a00a415384f9149e099c0ff82f1062a0d941b58a0d084e115c7ff82a103863f62213c063087a003c0088d47084e070c0ee8a5307fe233c8094d47801e17fc997865f03aa1d0452988cf206a0a948014a539faa0a847f54a4f84ce018c4dc8a158276173c2fc84250b5526e621e81ff001e0044178833b24aa351c46789b9075a356c22b8d529373354422b8d58854f01c40378b1082931fec0bd81190222009404b800f054e05241b3803d0269052601e809500d604dc09a836b029212cc9ad85f926ba126a0a4c1490f7a4c62153c17b023200f415348a58b9a173c1e442a7826a069c04a833b24aa0c6214ec4b926b617e40d5c425093505ee3fd8119022200a4012809703260254007829d000e06ac4e8806d142205ec13081a7054e21d61ba836706da4d3a0d5c29d000e02540bd81aa8fab1a0436344f993aa01b450a41ab89f20e5c1ca829d000e000c3fd8119022200a40128027012e0254035800f0022069c0ff8fc31a7a495411080631f7e)))) (q (q (ReplayFast.packedGroup 6 0x17fc4fb80cf13d60db41d6825f03450a7606389e9053a1eec3e387c9170a4c844fe429d93d227bc0cb80c714a20a744fa82cf0a9e15a42ba89f713fa033c16a86f513d6148c1b685c313fe0d2c1d6823505790b3e4fa84b312a216dc16789f9070e27da14ec9ef0ade0a72167c4b3032e17fc1ec863b136e102a14ec9ef0966065c2ec863b0bfe27dc06789eb06da4cdc1d6825f033d052601e8064822304ec0cb81190222031c0148025012e02640c9809500d6003c00880fd029225644e8806d02d205ac0378a1114ae098414e834306220eb4167837506ce0db42a7862914ca291451980cf14b6159c2b58a5914c21c745298a5d12aa1554092800d0c870f7c0db80228aab18a41a18427832e0562188c7cb14be1f1c5318d3f1aa6067401e8a0500ca1a342338d62859f0d0c1308197075a0dd41b3836d14ca291451980cf14b617fc1678a610e3a0c4452c855b14a6297421385b686230d0c0cb85d90c760564258803d10e50b3e522819712b20b3c52c831102aa18ec213c4b50962297c52a8831064e4cea188c3c71f850b3e1a1870b05250a761308197144a21d414e83ad0f761f1c3e48a632642298214ec33d0696298c3df89b526890526008800f0132025c0128029023204ec07e81970222031c0c9809500d6109c1a1829d02d205ac03782cf0a9e188431486330ad215d42b7814904c227941d6837506ce0db43a087010aaa257451d8a7f14964c745298a7b12aa289c188455586ea0db43a08a2f04c2031c06788c312ae290c51f8955144e1c6c188c311024a21ca0a4c06d018e064c035814912a6286450e8a17019e1f0450683871436255450142cf80de05ac0b480c70326025416785550f761f1c3e48643109e282c5398a7514da1ff62ad87fc909f031c4da87c90f8a1d044278a3b14fe4c746b4484f8f921f140678a43148228fa380ca39019e29e2321cd3f109e354a2aac2610686065c06383ad06ea0d9c1b68555145e1c045058a77149228dc539871d0c8629b42ad8a5314e2174c2fb863b09722c0c53347018686065c13083ad06ea031c1b3836d0aaa28bc4f284b30b6e1c044618a3b14fa29fc5258a7914f6156c98e8a529187033c51c838714791c061a181970bb2056401e8a13027d155632f8d4d0e161c043af86ef0e12282c38c8a7514ee292453687bf0aa90b3e0b5806d018e064c04a806b0292254c3ff8a19019e28345108a170aa20b3c3dd87c70f92287c50e87fd8de2170c23cc61d268e13f2167c4b30b6e286c1c387bf0f82287c50e87091a990a761a1819703260254035894f053a09844da89cd059e188431486330ad215d42b783ad13b2277c4eb83750f821c7c1c3874113b62554588831183c643fc02087fc859f253c4da89cd059e275450589d908f2277c38f89dd139a27644ef871f0f8212cc1308343032e0eb42db837513b61d041c388c313ad0b3e4da89cd06221eec3e287c70f92278c4f089df0be20d74167871d083a25043f28879071a0cd45374311936a27341308343032e0eb41a7837506ce278c4e785f106222ab44ef871d0c86275c2ad89d314a6276c2e989c094a71ef42dc8773141f187452987ae8c870d0c0cb85d91186056401e8a0f0c8617dc09f4a0f807a134c5074aad8f7a197c6a6870b0ebe1bbc38489d70e3227842aac32b0ece170c55643118686065c13083ad06ea278c3de834f136a27344ec87210e02277c3a085551186275c1c389db0ba625544e98311162304943fe901c93a717c43de84b913a62c0e2e0934294a74ca446948c38686065c2ec8159203a213e01e88c2853b064c04a806b0292213c31086290ad215d42b789d913be275c3e08387053a276a501ca53024a10c40f1429d92aa253c14e49558686065c0908158853b2554092829d10e525560f18041084a21ca427c4b3129e1ffc4ec89551406277c3e08a2113ae0e1c4ed85b7109e29be0ce89c694430d0c0cb85d902b200f45108a53a6b600340dc8022944300f4509c0b1141f143c461c19d1185280e25987c91a9a1c2c2db870913ae276c4f087bf070d25564a787ff13b2273423c89df0e3e25544eec7c50e8235a24aac9cd129e1ffc4ec847913be1c7c3e084b30686065c2db89db070e275c2ec863b02b20674302803d00ca1d041e1901c8b6f065c50944798966065c3e4865f1a9a1c0438584130c0a0f242ee863a884f00440078099012e00940148119027603f4063819300d611e40b4816b00de16dc4aa854f0c6615a42ba856f13ba27944da8261032e280c51d8a7d14f20b2c3e086f5050a0aa45258323084d280e1308197019e28fc51c87c105aa280c37a8387075a148c51e85c1144e28d24f2c0c714de26d498049dd818e283a4aac261018e25544ee84b313ca282c4da8a20941717fc1ec8a0b076a1522510c197144228ec53e87c1050a292c19e8367075a1f143a08a7f0e3a35a2510c0cf147e280c51087c514861d04520c71b1ad128860cb83ad06ea0d9c5218a310e36166451e8a138ba6294a501c2d50f820c8c1a5838d148221ec37987db10ce0a324f2c4b30cbe4be44f249dd84c2065c4da8a370596284c4ee8a730f820a14524833d075a1f1c5018a7494270dd41b38a77267a29224aac0c712aa28a45058a0f9456033c4da8a22941717fc1ec85490a9a1bac360864493cb09843e4865f1a9a) (q (ReplayFast.packedGroup 6 0x30bc3dd862507560e5c2e583370c3a053c1c6816d020e061459249578f8a1f2461687cb18521f1c617895d0d1a1a2c5d68c0b116626d44ac805d00be2664563819304ba172c19b87ff0fe21f6c40e814f12ae26e62b18643148522ce3e287c9185a18cc1d583a5116526de02b800c936b1f143e48c2d182a1f1c61786f10f9630a44ae868d175a344468b8717033a198a3ffc05d1332064c3ff495d8b32344a4adc6ef0a2525662cc87c50f9630a43e38c2f0786302c3458d1292af041c3e287c9185a1f2c61487c7185e1eec319862d07560e7c28981590dde2b1c3a988f3123e1a3434587dd175a302c3f9805d133209743ffc4af0149166633c87c50f9230b43e587c70c6618b435487ff0b32156c2af8c15180e0f0c28749558b2a38924a9c25d095e1b624a7c3310f3516663ff87cb0f8e19e435486ab0f8a253c2cc895180be2b1a2ccc5990d0a1f143e48c2d0f8e30bc3dd863307560e9447988b385b622ca4a7c7c50f9230b43e38c2f0c6618b437786f1254923ce19b85cb0ea61e6c48e88a1926e24d23ffc8f30f8a1ffc5b987c9185a0b642cc87bb0c660eac1d288a10ea6158c45948f38f8e1f143e48c2d185e0e941cf86ef0de60a4c5f748c380ba266401888b3820a290a450c7c50f9630a412d87c70cf21aa435585990d0a1eec48f87dd12021b64257888980ba2662427c8d1111120c63308e428fff1f2c3e386790d561f143e48c2d185e0e7c1cb884f033a2fbc37988a10ffe20c2450c679251d221e3798875833a2fba427c6e910e9166633c87c50f9230b43e58c290f8e192c5b9884f0b321ba443a86aa8b331f143e58c290f9230b43248c070c962dcc32386790f8e30bc4b486370c660ea41d286ab033a2fbc37981dd08224a3c0108645038616643ff8c00909f1f2c33c87c7109e1aac35484670f8a1f2c61487c9185a192c5b9819d110d20463f18810910f1f143e48c2d0f8e30bc5f786f31c7218cc316850d1c1e3054439c4f11acd213e3e586790f8e1aac439884e90eb1f243e3819d0e21213e319862d0a1e1f143e48c2d0f9630a43258b730f8e213a439c7cb0f8e19e435486ab0f8a30a43e48c2d0c92301c3258b730786213e0ce8716908735a43a38d5e90630c64600482b982617cc59247ff9cae37a41848dfc8ffb0bdc48e47018c7a221c49488e08c8718cc1d583a50209177e3e2863307560e941cf80ad052604046b38bef016e290a2dbc39f072e0c6a2ccc7c50f9630a43e38c2f073e0e5c31f831903e21aac5d6868d1c9915563378843114207ac34884208a9f010c09f45238f961f1c33c86a889f71f2c3e487c511e61b121f3d23311710e1e94481b2869720d496383d4865b0ea41cb80210036092a188c3091bf50b3e150927885930ea41cb801d002e092a154c53d02310a7600f8118850b02c40f1c0430019067e0ff860a82f71f2c3e3867d0d5105ae32d8760827704ec1958327156904ee558833515b1049697e887c82330ec41f34111897205ea07ec81302a1026631287c526a1025e1cb8625030d009e0148025004e025c04c819300d6003c0088119027603f416483a5022204944e289ef00da05a40b5806f13ce27cc52881e313ea0b3c2a785690aea27dc4fe80cf13d60b744f486f50a4617044f8805f033d078e2598951074a065c06385d90ade18ec2db86050bfe27e450089f7019e27ac17182dd13fa27a438d859913da0d2c08f8310824b044416480c7032601ac17282df05da049414e816902d601bc0f189591466295c5128a61019e1f0452d93450c86047c1888a590ab61bd4154833114c6177c14243118bb20a1208fc123023e0032142c399084d078e17682df05ca0b2406381e3070e0a141888701147628ac53e855b0dea0aa41968a09142a0c940f88a4a862315a4505428585da0b7c17283a107220b245148a3714e629b43e0855b0dea0a141548a49065a0c4450343878a2a033c3808a23147e156c37a85230b8226fc51a41e385da0b7c17283a10732031c2b7838709f6282c4ae8a3b145629f43e0828503c6292a27dc2ed05be0b941d0839912b628a451b8a730f820a140f18a48870f15bc2ec82ed05be0b941d283a10732065c0678a3712ae288c51f84b30b6e18ec51e860514861c6c2cc81e314610a7603582ed05be0b941d083910592064c4e589cd13be1f0414288b3053a275c2ad86f505520cb44e3831183e2272214ec94f00d60b941d0839903c717640cb81590246047c00684fb034d049616f811100d6052c50684f9024a01b40678a1112a628642b487fe824b04440a584f905be283417682e5074a0b24063819313a2272c4ef87c1050a22cc09289d70ab61bd4154832d138e078c2b489d90a46170452341e38966253c4dc85b713b20e1c4ed4125829613e403585d90ade20aa088c197018e0bac170812502222da40678b810ada03fa092c2eb032e031c5344111832e28b207ec13b0232031c0148025004e025c04c8193012a01ac0078011022203f44e289ef00da05a40b5806f13ce27cc14e81250f761f1c3e48b8513fa078c3fe89f483c71f2c4fd8d530786068c4f882210d16358a092c34312a2065c0638a51062227d416786210c5215a44fb80cf070e27ac4fc836d12aa0eb412f81e3024a00341a5c1bb2669078e0f18431084a0192188c3430966065c2ec856f0c76) (ReplayFast.packedGroup 6 0x1f2464c87c719361f2c64a87bb00b231bc255864901fa2ed40ce8bf5078a1bcc418884b8f921f1c319862d0e221c5c374850e81fb095c34680fc80b31f143e48c990f8e326c1d2839f00b21bbc379829317e920f600b80aa850f18dc1d583a900d2019c01d80aa80b31f243e28c990f8e326c31b863307560ea41d28287135602ac01d805915c2019c2e58337033a2fd416a8523016e20f2291c18f10d1016631b83a9075602ac03585230f8a1f1c64d87cb192a1eec319862d074a0e7c02c8bb504ae1a3419a8cdd1a26082c42588510fca1f7c412893b020a358c0ac879b14d603c4083860d1b0e05bc0bb8b40850f18b41d5839f012a0a1c0ce806900ca00f40ac42878f8a18cc1d583a517ea20f43e487c519320b543e38c9b06621f2c64a825d032602544b687bb0c5a0eac1d2839f072e158c4ad80b715c2056401e8065042225743ed8867126a0a1c4b4838d10fa1f7448f87530e9e191c38c8903023e003462080ad04e60b0402e49698f8a1f1c64d87bb12d22d0408d811d1882324417f85bd0f2d25a63e2896d074a0e5c1aa835f06b631045ef805d023e06dc16482bc92bb1f243e28c9905aa1f1c64d83310f96325412e819312da1eec43d891d071a1d4c3238903023e0034620811706aa2d024adc7c90f8a32642b182d50f8e326c19887cb192a12bc12e81930f7618941d58397051a219c3ed87f1101221ec05080f7071a01ac063816903122d024acc28d263620224abc6812439240e31b863307520e9497f48f380420772470c7cb0f92198a461c7cb0f92075433148c191c218f244cc63d244a107a444c7cb0f921f1c388863f0d51221e40e8937101121d63ef8902907b0414535482b9a1634241f58d108fff1d4c1fc8923120a22622efc2210d55166605f80b91581156e00c800c82db0ea41d281dc80fb05b41fc405d8f8a1f2c614807d180e12ac3e48c2d0c921f1c617805d175a1a343dd825701fb1b6447f87db109a0cd4105405d8f8a1f2c61487c9185a01f460386490b321f1c61780fd0de62fbc02e8c0b0d1639043e587c90ab505b61db851280bb1f143e48c2d0c86290c16d819100fa301c2af87cb185212ac2ef805f00ba2b1c4cc825d0ffe1fc43f987f50fb61f743ef881d101621fc46c816d01f1096e0e787e3107903f63e286431486096c3e58c290b321f1c6178e4d0d16302c07e85df8f8a190c521807d180e00cc444425b8f961f2403e866104b5156e0ce866881fb1f143e58c290f9230b403e8c070c92157c25587bb05b61d4c48f87dd01fa06443f98ac700b2266412e80a481fb1f143e58c290f9230b403e8c070c92157c3e38c2f0f7623cc07e868b13320174605425b8dde1f143e58c290f9230b403e8c070c92157c2cc87c7185e3904346868b175a302c02e805f13322b1c07e82d905aa21d45b940c38f961f24330407d8b321f143e48c2d0f9630a43e38c2f12d2030c605868b00fa30543788e4d0792383438786e91c6e13c46b1407d8c6e18cc03e84110c8e23041db87c50f9630a40618c0b094e1f1c617868b0b8e1f2461687bb089622ac45687db0fbe23fc49d86d9070a095c12d879b175a221c5b9407d91820edc2cc87c50f9630a43e38c2f0186302c3458cdd094e171c3e48c2d0f760ea41d283ff0bbe39043258b7303ba070c225855b11561f6c46a88ff0c3a01f44cc825d0da901f63e2863707560ea4055807f00fa20aa460c9570c6618dc20585df0f8a1f2c61487c7185e030c605868b0b3218b41d583a51ac604142878a4301e2361c057853d01d5177e3e287cb18521f1c61780c318161a2c2cc862507560ea41d2839f072e006c00f83dd03124c546c38c1d164a032c52140c38f961f2431b86330186177c1e186630825177e3e287cb1852030c5b989570f8e30bc31983ab074a177c34688c31759177e3e387c5185e1f246168c150de21f2c61480c316e6192c2cc8e4111823932061c9570b321f144b486370c6618b41d583a9074a0e7c06185df0c8e104c20881dd0786008460a8d63020a290c05c80f1158e361c4a8c05502b222ce056800c8bbf030c2cc85df1c9a390445988c192ae16643e287c90f8e18cc312870f0dce1ba47278e37002238341ff8e1d0a8e147460e48b38b32030c4ab83c3002238322efc7c50f9230b43e38c2f0c6618b437786f1182a13f61e1851281871f143e58c290f8e30bc31b86330c5a1a344598bad00ba2664061841300be191c56384fd182a156c4ad80fc8ab71f143e489b9185903f63e387c5185e0cdc2e587cb185212bc12e81930f9230b43dd83ab01f913f63e387c5185e0cdc2e587cb185212bc12e81930f9230b43dd83ab0de2156c07ec753123a247c3ed87dd103a1fcc46b814f01421874083816500d6025c59240c38f8a1f2c61487c7185e1a345d688b30f9230b43dd863307560e941db83c3182a1bc42ad85c30186191c3a9891d0fb6230427e8105148602e44a840c38f8e1f1461783c3182a170c3e48c2d0ab61bc43e58c290d1a2eb402e8999095e064c4b487bb0c6e18cc1d583a9074a10440ee8021033a070c5f787170662091c698805700be003456385df018636d404b80fd02ca2c924abc5990f8a1f2461687cb18521f1c61786370c66255c323864b16e6344c209868d0d162eb4605819d07862fbc38b86f31a2d05b606387c70f8a))) (q (ReplayFast.packedGroup 6 0x33bc2aac1c7173513f66be8d870c6e18b46bc846b088601620e6c7cb0f8a0ea41cb806b0452092c5f441259ae21f2c3e283a9072e049469084fd049607346ba44fd807e1f143e58625072e0eac092818916ae34846bd8d710c8618dc1d480ab142213f44d7822300de4aea092c643024a09046ba82231ae235ec3e587c50f8e33443e48a110cc64aec0e2846d035e1b14416882f0cd619e433f87cf0fa2361c6be8d91108215543b681ee824b00ec6b887c50f921f2c6678643150a0b6c2b181910f8e33443dd8be9142213f43238d75044e089436386791b0e36443c1878b0ea604941c644fd9ae21f143e483a5072e08440fc863f057a35dc02e873d250102763e287cb013a0d6403c807b0d950d6631b83ab075202aa0e6c22917d105a63e587c50c6e0264365409d839a1f143e589af0c862a1431b83a9074a13f404e8169018607740db8099141905a63e587c9003219840b6409d839a05a43e287cb135e1f246678643150a0b6c2b181910f8e33443dd862d07560e7c4818647142a01ac00b8019013a328c251835917d202045ab85f30fbe0dfc12a8bc5033a2fe437980b70ea62bdc48d81590fca041c4f647df8f8a1f243e58ccf0c862a1416d856303221eec1d2839701421fcc3ef87dd06b61fd21acc7c50f921f2c6678643150a0b6c2b181910f760e941cb825101421fcc3ef87dd06b21fd648f805d0ea21c64162409d942a01ac0e689030c8e1f143e58643150a26bc27e81690f92333c16d856303221f1c66887bb0c66020c0428b5717d20d7c12887df0142027430884a901e201640ba8111104a32b43f286f112361d4a3efc7c50f921f2c66782db0ac606443e38cd10f761fcc3fa87dd0fbe247c43f8753071a1bcc19a8bf9033a2f1250ac7c50f96190c54289af039a13f431986370816000431283a9072e283424d809908ae06dc125821100c928360e687c50f96281e4e686ca940b171c30e49cd8f961f141d48397036e092c433c6810d8913f600180010f961f143e4862507560ea41d28397003e006c010818903ba2d5c503866119764d6c0658ca300de34820e6c7c50f9626bc00180010c862a140c88b9b0062096433481cd0fba1fcc052809d094601ac651935b1409073612c80310f8a1f243e58ccf05b6158c0c887bb0c6e18cc4058837123e03e406384fd0822191c0e6875103521c6450644fd800600043e587c50c4a0eac1cb935b0036328c672818900de2d5a17dc0c9057a01720b4c7c50f9626bc17d81690952128c2568059194632043e587c50002000c9ad87c719a21f246678633140a04440428cad0de21b1c4e68d6685f71f143e58643150a09545e2886719d905a63e287cb135e00043e48ccf0c862a1416d85630f8e3344319862d142600cc0188c811736240c3238867178a019403081690dde1bc427e8cac82d30e7c31683ab02b21f1c3e287cb19a20cd43e48ccf0c862a1416d856303221eec3a9891d123e05a46a787db0fba2d5c426887d023608141c682fb18bd219e3e287cb00622e6c0198c811206191c3e48ccf05b6158c3e38cd10f7628540ce8bf90de6219c1464a158f8e1f143e58cd1066206745fc4a13832203ec05287e1901624843f941698322247c49287dd0fc21fcc43e880f01420e340b480f6942318dc31983a9074a07742088668941b1f2c3e286330c4a0e941cb854d058a282e65d80cd00b9281e3e587c50c6e0eac1d483df07ba328c0558c81135e00cc0378ce4940b1f143e5863707520eac05589af0c66189425184ad0952328c64080590936280622b840a93ff1f1c3e287cb19a20cdc2e5818f0c5a18941ad8a01029e206c3f2882502e217a44ff4a018f8a1f2c1cf83971401280e4a1886c9403042418b8c5e93fb1f1c3e287cb19a21eec31686250756015c02a803b007a01440208bc515ee025c4d783350b962d5c25689fd13ff16c466249fd831e042c2f488139026053a4fdc92513f3237440749f787d6384428e8e088ab7011c2ad49f586b60e324d5c33702a1253e379894e905726ac4158e0507e2382a49acdfd1b9e0e941cb89351b15272e3f08191101e03ea49ac2bd1269271e3e587c5138e19244e549c78f961f144e38c8081fb192c07e49f393d2234a4f8c61d1016248446b49ef8fbe1fd24f6c82502e527a64a1882493cf03ec443815093cb1c9c42d89139256244a4f1c30b24c9277e3e487c70f8a1b9c39d873d0e22145414a827d13bb132c4ecd28504ed275e6c38dfb074a0e5c1608e4f054a01724eac7c90f8a1cf24e9c03d012d27463e487c5074a0e5c15e82bf0dce151439d49ab90560fd44d549b59c3a38dc28e8e4e92db1f2c3e387c512da26d466849cd8c7e1c3a4e5c64f1735272670884431c5d271e3258b8693831f1c3e287c919a61f2c66886370c66104c6438649006634424dfc71f197526e63e487c70f8a334c38f8cbe936b1a3c5e5496d8f961f144b649ab87da3862334c7cb0f9219a43e28ccf150a2e6c640864f006e34424cccdff24e637424b6c68b0d222f124b4c25d095e1b5a4aec6f324ed219e3a98867126e24724adc2bb0e8124d6150805c90d31f8c3fc40fd8062344202cc059034601643e487cb0cc603f21e7c3cf106348e431e40fd8f921f1464c87cb192a01645c4864b042237e46f087c5073e0e5c72483190612310202cc7c512da) (q (ReplayFast.packedGroup 6 0x26e465f8a890fc703346c641c983922bc456d810f155107260e48b39021631623eec3b1015e1ba491544fd89fa1f74185830d1bad1f766f783071c051f6e11186ca8f9f1f8c41444fd9b2e36ec1848d9a845708ac36c41cd80a21f243e28c630c962de20e4c10d02122d42099c30d03d9047e0378d2c813b1cdc32240759b4e02b46be40518f8e1f143e58cd10f92333c3218a850322158c16d805117f2072409981c90f8a1f2c03a8b57013a190c542819112e618b41d5839f02b2041c01e811f039a003462f893302420d543f28cc5104a17a40b841cd8f8e1f143e58cd10f92333c0288bf90de60cc404e89730f7600f408f800d18be048466285bd0eda1e5a0e4c7c70f8a1f2c66887c9199e01445fc86f300ea2d5c04e8643150a0b6c2b189730f760e941cb80c70196032465d805d05821c6439b874f123a1f6c40e820515ee073401e800d01621c440e442058322172c05b89aa839b18b41d5839f02b1072e4218d6680a31f2c3e482050cc60e941cf8293013a01443e587c5040a18dc27e8633082206fc0e087cf173601d45ab87c9199e190c54282db0ac606443e38cd10f760e941cb86ef03960b0438c86e70e761d3c38783d9123e0f0c65187dd00b217cc24e88d71409072e02881a9013a1f143e487cb199e190c54282db0ac606444b980c7039a26bc018825901f2072c40689051071073631b83ab075202ac0e6923d01c204623e7c20509fa18dc31984128cd306444f344fd8c8619a2102c7c50f9601d45ab8051013a190c54286370c5a0eac1d483a5073e0a4c461819d0dde2f1427e820500ba03240e186890fbe1f3c0728007015a056457b806100ce02ac22b823b13fd1f7e3e487c526c51f3e3e287c90f96333c31986251b1a152c4df46898f921f1c28383358dd21c3a102c7c70f8a1f2c668833500ea2d5c028809d0f92333c3218a8505b6158c0c889730f760e941cf8397036a2fa41af824d071a21ec43e87db0fba213448f82050e9e077c0f0871918be0b0418b8599815a155601e800c89fb1f1c3e287cb19a22f1419a807516ae014404e87c9199e190c54282db0ac606444b987bb0c6e18cc1d283970826320441583e307ca13f40da8be906be09341c6887b10fa1f6c3ee884d123e082c3a7896d0e32016416089fd01c2003227ec7c70f8a1f2c668833500ea2d5c028809d0f92333c3218a8505b6158c0c887bb00ba070c064835b039a26bc12a803305f70e3407c887d0413248440541cd8c6e0eac1d4807f015501d608b809d0f961f144b983a5072e01d40e682c101ba00320e6c117013a1f143e58973001a1f143e583970c4a0eac03a80510576061408387190f92333c3218a8505b6158c0c887c719a21eec04b80b115ee07242e583370dde053c3fe874e80eb1f143e58643150a1f2403a873d0dce1bac0e4c7c70f8a1f2c66887c9199e18cc31683a5073e0a4c288820880eb017408b809d0f8a1f2c4b98075001904ce57b85cb016e26ac44380f6824b21f41c640758f8a1f243e58ccf0c6618941d5839700ea1c7c65d80df0a9602c40c24117875600ec4e940758f8a1f2c3218a850c66189403a80ad016236342a582fa80eb18941d5839700ea061204bc62d07560e7c08b815880eb031c02881a90f8a1f243e58ccf0c862a1416d85630f760e7c1cb81250dde1d3c48d87e510da0abc1a8831b18bd014604e87cb0f8a25cc3e48ccf00ea014400680ad012e2d5c06e80df00ba32ec3a0871f1b6e37fc2db8e590616317a04bc7c70f8a1f2c668839f00ea02744b98051001a02b431683ab02b22bdc19b8643150a049437780c70f92333c16d856303221eec1d483a5072e025c3ed880910f6247407c87530e9e191c38c81dd057e2e6c02e81c913e9025e3e387c50f9633441cf8075013a25cc028800d015a18b41d5815915ee0cdc2e58643150a02bc0c88625103a053c08585af198901463e587c70f8a0eac1d48397007e00ec01e81330496025c5f48b5700da26bc028804f00b21ac44b68de5039a3732092c7c70f8a1f2c66887c9199e18cc31683ab074a0e7c05780ad052614440ac8bf9195a16643798d6680eb02743e287cb0c862a144b983a5073e01d40928133001a155414987cb0f921f1c3e286330c4a0e941cb84fd057a1c3c02e80cd1976134c4ea854a8aab1f2c3e487c70f8a2fe42aa87c70f8a1f2c66887c9199e1bcc49a45558e2213f63e587c50c6618941d283970dce1ba4162854b14150bee0668cba841332b44ae8bf882671f1c3e287cb19a218b4312839f072e00fc01d803d00820c742d88d3718be1db4662412580ea1f143e58643150a18941d583a5072e01ac0c482fb16ad01d604e87c50f96190c54287c9199e04943e787df044604cc69086810d8a11b42448d7d0aaa084403a884d126e20ba03ac1df0f961f143e38cd104222f1419a820504120954344896d0fd201d2099c09d024a1f3c01f87cb0f8a25cc3e48211001a1fd40fd85550cc24a3c1ff84fd0b6e122c09987cc905f2474417455599de35c43e587c507520e946c181dd0aa920be16d85630f760e941cf86470ea6069c37782928feb1f2c3e483a9074a1a0c33e81a309fa4a340ee47df813a04943e787d58f961f143ea47d1892e1b2a3e7cd711aea073469087c50f9625cc1d483a5092e0f8c36286790cfe13f41ff8d8303ba) (ReplayFast.packedGroup 6 0xfe62b184af04ba064c3248033014a0fe43fc8885113501563e287c707560e943198105151200dc31b862d0816144c6438caf006602e46764053812e1f1c3e2897700aa1f8c5ad805300191f8e04b87c70f8a25dc1d58625072e047e0c48599030d01563e387c50fc6321c31b83a9075602ac4d88097006e1f1c3e28977075618cc3168625074a0e7c0828159151216640588121006614442a48ccb1a1e32bc2638cbe80a71f143e3863707520eac05589b100a21f2c312804100a6015424d8bcb0d62326c653868f023d1f8e04b86330c6e161c3e287c707520eac05589b112ee18b431283a5073e0e5c0828ced02b22a2401885991742062469c816916b603249a68c2e8b0f00dc3e387c512ee0eac319862d074a0e7c0828159151200f400680b1054e0a4c2c1ccaf017e2fea253c0b10aa912863e387c515f602e405b8caf17f60f0c0ce8068888f2bec05b8bfa86b3071447042fd8172171433442d985b2073a04cc0370f8e1f14319862d076e13dc2898cae812f01443e387c50f92334c04b8c870c920eac31b863307520e9405589b10132007c0818a890066030c688409980a21f1c3e287c919a6025c64386490c6e189417e8d2b1c320264714849b08ea329a17ec097018502663e287c7012e321c4bb882b08ae0f1204bc7cb0c6e189404b83db093602641ac87cb0f9218dc31983a9072e10442058663036e092c000821108ae019204bc7c50f96025c17e886705910bf63e287cb0d95025e3e387c5194e0d644d887cb075618cc31283a5072e040c0c48a8916b601bc67280310d9627345d0407991ba1fda01bc7c70f8a1f2466980510f761bbc01b86470c862a2416d85630ea6247c490890100f20d644b489b080f31f1c3e287c919a61bbc04b864315120b6c01b86470f76158c3a9891f124224043f9819100a201ac08b89b100f201ec5f68ca704a6128436b411784ba12bc0504097806e191c37787c70f8a1f2466987bb075618dc31983a5020a2a2404b82fd018e2074223840b0f8a1f1c5448977075618cc316839f0b32056457d80b9195e143c057853d001a045c07344478f8e1f143e48cd307560e9431981051512158c16d86ef006e191c3dd875303220bf404b891f1242235c48e893711560edc34485870786326c02884a70f8e1f144bb87bb075618b4312839f0b32056457d85c90c3a111c20a85ad1996160c2c58daa8b0f1f1c3e289770f761bbc01b864707560e94319810515121f2466982fd018e2074316839f195e0f2405c895115f50bf604b87c70f8a1f2466986ef07560e94319810515120b6c01b86470f76158c3a9891f124224042c383ff11c20bf41ec8ca700a2128442580370c8e1f1c3e287bb033a2f2c12b86d685fb1f143e383ab074a18cc0828a890f920bf22c3c0970f8e1f141d583a50c660414544863708161a242c346178f921f1439d45878c6618942a487c90f8a0bf607e814d8dce1cea07ec7c70f8a0e941cb87e2812f1f2401b87cb0cc100de3e387c50f92334c4bb8051075618cc31683a5073e00dc0ac803d01fa04145448097190e19246af8d1101e222cc6c140978f8e1f143e48cd307560e9431981051512158c16d80fd073e18b401b8159007a1bbc4bb80510f7618dc2098411076e1a240068097024202b45ad8ccb10461c64373874f0e1e1cec48e83c307b224dc64d8ca71156129c2dd861681fb1f143e3864315121f246698051075618dc31983a9029a321c48184111742006c07e8287815626c2027c0fd174100de3e287c7006e190c544800115f60eac31b86330752013c0a68c8708221f9400d80ab00c505363e287c70c862a2402783b70f92334c16d86ef00a21eec1d586370752192417e8d5f006603c44d8883d1b05013e3e387c5075618dc31983a90826270464389b11056006c05540378f8a1f1c3e48cd312ee01441d586370c660ea41d28037020a104c5448c87138219244d88d5f009e344405580f100764acc6c1404f8f8e1f14319862d0a1e20a465740378f8a1f1c0a68bfb0d12013c64380510f8e1f143e48cd30c9238d46af8977075618dc319862d0c4a0ea41d281051a222a2401b803301e22e844d88d83033a02ac143923d08ae02b471485ad1b5a1644665404f8d120edc3e287c7029a2fec57d818f0dde1f24669897700a21eec1d586330c5a18941d2810515120b6c2b187e519360a1c25385c9033a2e8432580fd1abe344471a8753136203c448e891f009e360c49b8921001a22ac46b80ad088e18746d684150b0e16b466547e58d121f1c3e2862d0c4a0f0c22b8caf017235746b68d5b0b56163c665414d8f8e1f1457d83ab0c660e940a6810515110bf625586490abe1ffa0a6c7c90f8e09f438886e710961a2438b832f0f8a334c16a818f00a21eec2b180b71abe353c6b68649190e0f0c64d88890b921f946b180c70da619b407b863d101e202c47288dd12422454440881f125a0e340a682fd0ef11f8e16087e29053357c70584f11c691f8e3f18c2e904b1f2c3e486370c4a126c1ed866090471f1c3e287c919a618cc31283a5072e152c1608cbf00ba1c7c0678d8c8ffb172c4d587fd0f351f8e3e387c513721f8c65f481d83220b6c2b180f713f61d4a3fec93d0feb237441147e98dce19123f2c0510f8e1f14319862507560e941cb854b13ae0404160868b00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x90424d804d0b6d291e3408957148e2232524c7c50f961a0436382230d8a11b44ab887d07ae0a8c4468e03148f24ac471863d0cda4a3c41147ed91a21fb2522c52507ad290e3b4863c90f721ec4444a418b26133a4eac9d51ba528fe58e806f132916de2db8a3d842207ea51ccddb1bc20fac6ec4a318f921f145188ca500b928c638d872118211fde94e87f71c9d265e590806f132d269659e806f1349226e3e5889b1462193c3258c7094631f2c3e48ca10c9a31ca43dca3110f528de28a82950e8128d62d4843a922f23ec48b4a3394223732497c8fb125d28c6390891c93db27b464f4a2f8e820a5493c49af8f9226ba44dc7cb0f92226a50eca1d1bd523863e587c911c128b60e292e2943f388c50f8e58944b28946e84a2ba53a1fdc4da4a299c32391428e8e34944f0e7c1cb831c937f48a496b49af935e26fc5b1864916b928966e2851d1b9128766ef851d1bb521ee3e4887b1439288e3c18036944337141558d7a943f147471f49999ba60aac6c8487b8f92266495a887a943b266463b864b1701255650e89551b5528762c9858f1b4d286e3e487c500a233243258b968ff718b431287fb0b61207e40f881d0f8e017440f8767184528663e587c700a2330c3b38c52942f15ec2674a158ed618f2508c66d0c79283695c81b290971f1c3e2884b103a31443b28c4e941736b47148a058ce61654211484b8f8e1f144258c4a93ff1dfc4fed2311259275e2c98950935f1f2c3e489ae93ab380c1508d9092ef005c4bb49c7938e275c71049c7938e27524fac223070d27ce111927893db303438e8c9c93cf1f2c3e48cb70e3a305a4ebce170a4235ea4e3c51d0a4a35fa4ccc7cb138d143e287870e8fb711b43ed491f923e35c44cc82a51b8120a63e587c90f8e20a24eace3b0a3e36324e9d2d907ad271e5c892b518e922263e487c500a2271c444864d190927063bf8597099d25ce3e587c912e526fe325864d17b126e667a800f25e926be5f28b610c9e2f5a4bbc0ad02ee03ba4b9cbe316be192c5f0496d801e34724b4c29524c92126424877f10ee24c23b8c88d105d1dae3b58771006d257628e8951a522133a4a0c92b1a8d24763e587c9123a4adc601864b180924d633a9234923f266415182ab1aed24763e587c916de2dc43248b6892074a240d84901852a0e1a470cc1716da192c60c48b38ece1d94968489b971a2e3c3248b7c91131f243e289c7173d221e00b8177012521f696481b290f719245c9486d9b92219e1518df6909b395471d86891c21212e65987671969210e1518386907b23ac31e48398e421dfa417c51507ad20a66668b990c9e31fa411cdcd1c9e0a8c6fd481f8f8e01745fe876517fd20763b9876d006d203e186923490171f1c02c8c3f0eca30e2403c4431b3d1ffe114860a8ff310f444c47f78cda4b8a3f2c06f00e22c4a3f1c5950ce6495a381c63d0daf48e41e946178f7a201c4a189410f61161e0c780b905ae03ea2c1c7030c89130e91081e8881f130c13880aa881b1034318840e835712c40d544a18972173c31d44478f861b5a1fcc2530da90eae38685d70f410d2e3e382e90e121d72143c3370f31072e2b485ff096618ea0acc6790d99047e1dc84a50895040e00b8088812f18744f98174809f010421a4037806e0e941cf87c50f8e18cc04b862d0a2632bc3e48cd3023e1f143e383ab074a18cc0828a89006e025c3168513195e013c4bb839f1a2e359c05c80f115f6362c0ac80c3802e166204bc04f0076013c01b87c70f8a25dc1d58633074a0e7c061800d0032005c0818a89052624d404b8bfb050635dc0788d00820335ec0788d0a81fb0d2c0d840978f8a1f1c1d583a5009e005c31981031512006404b80990c8e1f246698625072e0af461780fd019a32fc2a4876f0a9903f62b182db03221eec07b8d771ae2203c15188dd124a1d42061c0c3006e1f1c3e287c919a60eac31983a5073e359c0828a8901fa072a061c0030f8e1f141d58633074a030c0828a8901fa32bc05c858715f503f601b86330c5a144426b84d3015e185c07e40c38186025e14380970f8e1f143e48cd300a218dc31986490822321a04bc04f00361f1c3e28977247a00dc3e387c5075618cc31683a5073e0fe405680b10202025c14985110b062a221fcc0370f8e1f141d586330c5a0e941cf8105012e0564149844715110a1e01b8e430f8e1f141d2839f1abe0a4c6fc828317f502663e587c92519014e3758616809f1f1c3e283ab0c6e0ea41438053006e1f1c3e287c919a618cc31683a5073e0264643804f1ace025c1ff8513039732bc08fc6f5023d025e01b8d670f8e1f143e48cd30c6618b41d2839f03960a4c5fd86f5195e144404ac6eb2489013e3e387c50132321c1d583a50c660414544809500a6025c01b87c919a60144316858715f602e4657851307fe128402740998f8a1f1c1d583a50c66041454480370f92334c028803307f2345c04c8cec823f0a4c5fd4053812e1f1c3e28977075618941cb8053023e2d6a02ac4570082018a029c7c70f8a014c57d863707520eac05589b10f92334c0288633074a04145448055076e0fe464384110fc600c45d084a11a3e355c036806f2576230c6a147e38f8a1f1c31b83a9075602ac4d8805315f6015431980510f92334c1d2810515120edc1fc8c8708221f2c67684a10cc5) (ReplayFast.packedGroup 6 0x225e490889690df24844374015926e0052455c937115523364a188cc91d323ec486481791f6205a46fc91511e91596495856491b324ac47748d79252242a46ac92911d918f6474863c8c3b237c30e48d391b21872465c8d70c39220646a861c90ff234c30e4565919615921c6c88107191f6643f838c802b1f6400a4a11875e48f20b7c18d02dd05c60c6817082e706340b940a38326028a0bac18d02e906ae2fc81aa87571f1c1d548158f922052027c3b3009d045e0c9811692a71f0c4a942a9803e0aa2452c3af114904462b781108157066c05543c5875e0f1221bc3b3086d06260ca8188830b06540c243c9875e0f22271c3b509c513861da84e089bf0ed426f4a0d8cee10821f2c3b107c90f8e1d883e289cb0ed427244e7876a139a219c3b3086510ee1d9843a820b066408240ff833203fa21ac3b3086910e61d984388f4b1f1c3d247618f921d823afc7c90ebd1d763e4875c8eb71f243ad4183832a060a0c3c195030d1ee63e287b88f471f1c3d147a18f8e1e823cfc7c70f3d20b601f882c881f066c20747cd809a1f32500c17b1bb520de490883693db09ec42f81ec91070e3430e9357110526761f483d290f321e41c6492d871a2214441491184f607bc42fd25310bd23ae24b88e58036046245ec0ad02ee153a41cc63d24ca23a447288d1122a22f44968839099d239e33986750cda4632443c043110d238e221926a91271ba4322435986b206ba446c51512a121f6717851d1c49219e28f923a906b28c43e487c513d920b633e821703f51fae5978c4300de26723b8d24b08451b5e00e80ee8d5319cc93e45b7808a024a0bdc7cb0f8a18dc31286810d8a1b1c120849b009a28f43e489570f8a1f2c34086c7048218dc362862509361b5c3b7817b076616dc33083e91b9237046e287e91b9e374c23687c705e207c43558dcd0cda1e0c354892b111a0f4428a8741052a09ec4318877122224c43be84c7257e1bfa354c85b258116de31b87c50f961a0436286250d8e090424d804d147a255c3e287cb0d021b1c12086370d8a189424d86d70ede11b4111817b257637cc1d987e91c3e388c02687c90f8e18cc17881f10cc21aac70e866d0f0616dc431887712621df42bd8a01087116de13c82831aad05ee4ab85b71b96374c3e287cb0d021b14363895708da1b5c6e08dc50d5205ec495888d11d51aa617881f10d511bde91b885a8d531f2c3e487c70f8a1aac6e6866d24ca18f414a88e30e8224ac3b845b78f8a1f2c34086c7044616dc70c8e231be61aa437b81af105a24ac0bd46f7838e342a0bdc85b116e238c0bd46a98d021f143e586c71c46088c3e382f103e21aac70e866d0c7a238c473892b11f620b442f8835035d16de34086370f8a1f2c36286250d8e090424d85b70dae0134111846d12ae292c37386f71256216c45b87f70d5238fc7018e570fd607ec433857b099a13cc6b64867815a0ecc43e84388fd70bc413c8769850635b2354c7c50f961a04362846d0d8e088c36b82410dee24ac47188b710b6219c354817b8c7a1b5c3e287cb0d021b1c12086c50f921894336876b0ed215ec0d5817b1c6e09ec51b84ce8d531f2c3e386250fd61aa431e81ab0ed1219e36b87c50f961a04362846d0d8e088c37b892b11c6216c3e487c705e207c435587eb106a06bc41988d111260f5c28a8a2e906b07140d0827d04f11fde3e487c50c6618941d28397057a15243a047eb942237ea37bc7c90f8a223441683d7146e06ca36bc5b70c6e1f143e586810d8a189436382410936013423689570f921fdc6928dc50dee219c05885a90cc20fa41e9888f122a1fac41a86d71ba520d611181f1027e056c03b46d78f961f24330883507d21b5a433c9570fee37143e287cb0d021b1c12086370d8a189424d83b308da372451283d7111a24ac42d88b7099e132c2748dc10f921f1c6e9881d04f209f438b86ed0c891bde3e287cb0d021b1c12089570fee37142db86370d8a189424d846d1b96370437b85a911d6219c6e948eb87a60fc467a4867911a24ac471883503e2290a41ac7cb0f8e1aac51946f79ba2371431986250a8e372451283d7111a24ac42d88b7099e132c37b8279103a374a37bc4e90f921f1c13e87171b9e1d1c37b8cbc8fef1f143e586810d8a1b1c111846d0fee4aec41a47f78d021f143e586c704461fdc41ace211c4637cc15181b3106a20b443b892b11d6216c43349f7903e0bc493c4867942a49c23fbc7f70c6e1f143e586810d8a18943638241093601341d985b710ce16a421c80b103e221f602f813c8fef18dc3e287cb0d021b1431286c70482126c1d985b710ce16a432286e912ae0e5c1d282bf044611b43fb8e031cb2392472b82a30e8e283495b8a228fef1a043e587c70d561f14363822312ae21f43fb8397074a0afc3e487c713ee017438d8c210eca30aa511c7c907520e940ee8b7093ef208c1518721144637f2433c7c50f961a04362846d149228ac43e8a2913ee219c52383d307e23462433c51d10cd27de3e287cb0d021b1c0f88957072e0e9415f86370d8a1894120849b0766088c236881f141a06ac1f483c513ed292672c8a1f149128ae34087cb0f8e1aac3e286c7044628ac43ec7c50f961a0436382230d8a11b443e8a4707ad292e3e487c50e7a1cec14a851510f916de3e287cb0d021b1c31b86c50c4a)) (q (ReplayFast.packedGroup 6 0x1f1c663876718a9318e3e487c5199220746314d5b873e0e5c18c4d5387a628022efc7cb0f8e177a6a7c6e91a9b19e43224c7d8f8e1f146198c7d0ece31ea43ec87d1c2932d665a86d49a8f1f2c3e283a9072e092c24886c49a870fac38147238e8e1c8a69fc7cb0f8a12243624849909207ba69ec92f1089085e33e8217007e07e206ec0dd030934e662c8cb318ad34b600d82849a3f22844404d099bea33b6184926499a3163c26749518b1e2542662c81d03d92fae93682768e6f1cdc6624b6581321f243e28beb00a20ea41d2864b03ba2d92439ccd110e638e2668c4ef09ee3572667cde91bfa0c1c6da4ccb923e207a47ec737198a14f4376478d8a8a1d021fcc46d0835094e12983f911fa241c4849329125a236c3c687ac998b0e941cb82c0997f4b8446c865699774b3420f4cb590ea2522659c76517cd32be7148e1507d6381a656c67b0082117421b416d803205b2653c6790d89329633d843699470b8c3af4ca18b9a16c264fc0470019327601081c299370dcc0c34c9985d6041264ac56f0ace0f82648c0b109c9321e75e8c85801e3f62524c2231491320620986230a9525a611181e112d131de0098fa498eb07545f281c1034a0b741b682c098e7068c0d281ff04fa296a638cd831b020eb2637c1790486024a62fc56d0209314645088a8989f3ecc0078e98988708a40cf496992d2070a620d22f246607b40ff926f24c64b02617c1ff034e09f421e8691185b0f2427486fe985307fc94e43a187360e841494c23854a09ea253c3b5094d0a161da828498430ce4149425f8682097c1d64c1d9b5636a41d64c199d76004489b4c17854609da60ac7470df5304e135826f078a28b625d88ce833f28b40cf81a2981b18bc31c8197033611ac0314c0b89de3f9242fc1a5034609f40ff827710be07aa603c27d03493016937926325c2487c601c2a316ff06c40e28b7e980348bc31e92a725b2248258ec51d16392dfe5bf81a497ff42740098fac97f700440098e8297f3056c06c4bf59dd2003c8024bef88ea107a5f6c1ff034529662c892589487290c47a843d116e0f1491b8a5897d314741ea44b5896a0f8a5f2c1d5037d145e28b87ac97c70b940ee426b8dca09bc13581a283b7076c14781a497c3003c7ed4bdf95522f66423886114512da65b488a6979714543934bc59cc2003c7954bb5844607ba5d6c48316c52e86171875c958310f4560492188ea248252dc1ed10be09e2163c4df0a2a296a161c2c707220b0a490c92107a52e7e183927097370a949324b998a2a0f525cbc2a525152e4e283812c94a7088c5294b91838e06c25c7c50307912e362818a6097130bb43ae4b8787fe0f125c2d2e911812e0e8a282291f012e0628383c89467132c45c88b5254e491c20f8a33078128f651e84ce93a711d44e94b7f84fa09da5bec42316f320042664b73a1fa13cc7e14b71a4c609e23f6c7ed108d2dbe27484cc96d31f5c0f54b6785b6220a5b1c3fb07c52d861ff83e296bf12c41e24b5d84522d5e15581b2870f0aac1c34b41904e0e3259ec22903652c9691181ea96434a5426583bd07a92c764188a59025a13a44954b1190620f52581c44311312bee09683c50ace175431d4af78ad61d72578c22915c3071c9714adb87d22b1e274812c958315ec2104ab5845207aa556c3f107a92aa694a925b0b222834544c4cd150b10f427483c894fb07fc94e8a7c94ff066c0304a7d887a1a3c1e283e90ca91bf63a386fc925724ac31e4a7b88ea493420f4a79878a0f241f48a7789d20f5453ad2ad099529ce0bb810294e348bc937923324c628a2537c2df058129b614781d3034929ae236889894d309dc05f84ca94cf12f40554a65846a298e0e881be90b3235c42c4a6188ca0f2252fc44309de0f0252ec4751489296e0968a5987d20f5252bc3ed07a9295625a8a5094a71e9c3664a5184de233a525c0210231292614a81c2948f23d4211851508da0462521c59111ea28f64008a0c9473091c0df4a378b2223d418388b9250e48cc14a81ef146b088c0e14a3387d211b41f14a3184461b3c3644a2f848e221a515c30713d928a618389aa944b1d1c511d2e112261c9250ec8db1295285642b87d893cf19443d386cf0d8926ae13c81ed129f09f44a1c1ff034d24de7ed800f1d7d24ae94a84ca925311d41ea924b083d248620f83e9122b10f41e240bd818a02f4486c27724fe035a485c41f24920f02482c591060e108c13d8863114d23ee00f83b10b3123d62c884ce91df11d41eb47fd8daa1fde43a88d28303063c0c04523831e1ff227cc32f0a450c3e0c7830e85fb157417e414b829613e23b7c76f0fed23b60bd8a3891bb012c51a48d182f628722c3c55d0b0d0fe63e183f88b83279c028411f8b82047a143c7bf050d22163e0894e90ef063c4d5416b8f9205aa3d8c7c91a991d4e3e087528ea31f043a8414f831e053a0a8c18f02a11ebe3de87ae8f5b1ef43d841938f7a1eb204fc193013d1d3e3e0874e8f2b1efc3ca40a583260292050c19301411b663e186d881f7064407d40f7832203da07cc19101f11e5e3df87968f371efc3cd47938f7e1e4a3ccc7bf0f311b563e186d490ab221442a482791ba209a431c87710c5201643b88048fcf21dc3f3481991a22062401c8d1100522b648288ac90af241442b4851920a2142463c921118d) (q (ReplayFast.packedGroup 6 0x38b2091c0510bbe1f2c3e486370c5a18946608c5b192616c4093813108d6041c5798b53025a0d8c2fa814f1ace206c3218cb713d22a0406581708237110406d8783023e01443b2876707d21f2c3e4843d0d22046c6608c5b17860f1431686250b561f243e5896f073e0e5c091864503e60c62091c7cb0f92135437481e11955046e06d84410d22047c02887650f9618b4312839f072e046c08385b114322efc18e81f10fa9046e1f4811f087a036c22083c50cda014408d85f1024601446598e068247110432383e9023e10f406d83c500a2046c3d489c90f061f243e386330c5a110c6578e2d012a1b9c287411b88820fa421e80db078a063c1dc855f094a1e243dd888102360bdc09143b999b2110c66d418f900e369a091c11f0882014406d87650f121e2c0918783031e0fd42218d0c831f18b431285ab00a21f2c3e487c70f8a383c374870f029e359c39d8ae90e362722091c7cb029e2baa08dc44101b61e242af87bb094a21fc4f488db087a1e0c08f80510eca0fa43e586330c5a18940c781230b5628641e2811b13922d2c3d5871b02e232c4063854a8247036c220843d023e01443b283e90f9618cc31283a5072e0ed405883b90246046c0938b4b06c605c41e280c713921c7438d8c1f19620b1496e854c877310f422080db0f06047c02887650ece0fa43e587c90f8e28641e289c90e36313426c8d670e1e31240f0c3b91c1d063e492894b00a21c643a7837d0839036e220866d023e01441f487cb0f921f1c3dd862d0c4a33342af81e10b56330c40e85e712aa230462e810725d21a4c34a843d094a16ec1e280db0e32063c57a811b09562d520c7c18f0666204a255c7bb031a0d8c9a140db8f961f1c31686250b56330c2dd8955020e01442f387c9199a1eec31989c90f561c7438d8c271972152c06380db01c62a0c5aa819102e21f3c30e41e18f8e1f243e5811f199a25c41f484410cda191c25581e10c8a1ba446092e90d2610f41e289c90e8e38b42218e0e83c318fc34081e08c9b1f2c3e3839f072e02c43fd831b1986207462e41e18f8e1f2c08f839f072e078418c8c5c83c31f1c3e5811f12e2191422083e9105219b497088c111b24ba434986950c9a07fc21e83e90c8e0ea41d281dd004229f41f18cfb0d8207843ba464d8c8e29f4415455382d2126c4e644ab8f8e1f2c1f487c90f8a0254375873b0956317440e8cc31ace04b441544ab812a05ec6ad4441823e0fa42ef87cb0f8e38ac33984ab105207142a98cc3103a31741cf839708820c622a9c7c70f921f2c08f84ab199a01442ef862d0c4a16ac2a98e4f0e8e1c6c7268cb90dd2359c38745538c5a18942d583e90bbe1f243e280950dd6387439d83eb1ace04b470644ab8bbe38ac339811f00a21d9c3b282571bca12ac3278440895705ec2ef8e2b0ce61f2c3e4862d0c4a0e941cb8cc118b620f42d587fb0b6204c443180951c9e37ec6118d8712ae007c29e82bf01dd095e3b386730f961f14659883d08da1f5c12b411f8aa60fa4326811f0956177c4ba8de5178e10f41e28e0d07ea344a5e3c673176b18f492d883d0fae0fca4bac6490d1a1e0c3458bb50ece1d944ba839f072e0c642ef87c90c6e18b43128c3d1aba11ac34485aa976b177c31b862d0c4a0e7c1cb805908d625d434483190b56318a4bacb6f1bd112ae255868b0ce61a0453592b0895719cc220c5df0faa255c11192e31b99047e2a986730c9219341f485df0f921f1c31b862d0c4a25d45e381ff023e1a3c64b846b025a13a422085ab198e163c41e926f245e1f5c47492a707e61be46ef8e390d02191438281a6888313a431b862d0bbe1f1c3e48c9708d619cc344883d118248bc46b87d7254e1be41f98de90faa255c11192e31b9d0fce33987cb0f8a107c506846d103a095e5da86ca823f19242a985df1992047c72780951c3a0fc4689411f87d219242a98cc9178e095c3e487c70f8a334c33984ab0bbe18dc31687a924de1b544748907023e325c235812d0d1213a437c8e4c823f22bc2ef8cdd0f76047c37c8e4d0d1238341f9844111b52f1e3e487c7178e2f246624cc98bbe1f243e3862d0c4a38dc2d5858f198d33162ef821116de37925e4c67317922e165c28698979310f422183c50f8e1f245e382111bb22dbe339883d245e1f5c9538cc50fb71f2c3e281eb0fb6108a57cc46d0d95161646b88c08aa7154c70383f51a19154e2ef8e2b0cda336c32484ab07d21f243e287bb0c5a18946bc868d0f121e2c3c1868b16de38b45e480590d1249bc0968e250b5622ec274805f19922be42c98585029e132c17b8553110135e62ef8e2b0cda19241f487c90f8e18b4312883d24de230443188e925d204b427486f91c5a1a242d58cc7103a0f1421e869903fe069c13e82791be92dbe2ef8e2b0cda1d943c18e2d0d12389493788bb16de04b26bbc30903dd357e688800f1abd33ee6ec83f519f52e761f487c90f8e20a43268649173935c637586448bbf19e42ef41e38032078a6b3c62d0c4a13442d54c619c7e277c7014c078f921f1c373870f09d2377c4ef8dd6972b247c48e47018e020f025b4c67716d123c696588f096ef07146034b6996d2107a0e6cb770399286e9ad92b0839b073440e8a1a96ef1f2c3e487c7172a20743b28c5d18c2192c5bb4b958f8e28646ae864b172a1d9c5ba4d5d8f92) (ReplayFast.packedGroup 6 0xc76500811b03e619bc5da8e22862f48bc92b9233103a07ba0a6c6470c6e18cc208814d02e2046c0f9866f122a05ec6f4922f24664a9c1f98e5682e3046c0f9866f029a036c32385df0f9218dc319862d08d6102418b851502e2383c221805918d61c6c72a8a6b09f505c631b862d0bbe11ac3198647081205ec18e84430a1e3764337922f03c248cc0f6881d02e10c5e06d81f30c6e18b42ef846b0c66191c204814d023605ec2d68317063a110c7028dd907a2143e3e587c70ca10f4633792e103c248dc20b83d0863b1f2c3e487c718d231b4635850f0de6192c5d9831d17e50c5e31986370c8e1024337817b0f961f241cf83971c3e383c2218c6918d624a43258d3116f605b42538ccf062e30c22d6c6330c6e191c204862d0a1a16b4707844310e6319a2d6c66f25c218f491b884f07aa385c52f8e0483e7177c0a68e4d023605ec6f286771bf620f44318d6302f6177c6f2828304f20c24729414d823605ec2ef81f31c3a37942d686890d2a177c3e487c50a2a05344da46958bbe1a2471b8a79087a28f42c78e528b5b177c0f984ab9c1a004c6b141f3823605ec06d86470bbe1f2c3e487c70c6e18cc31681f309561a542358dd90812110c6348c6b1766192c5bd819d0e221ba42d64695940205ec3e487c70d12377c2d686fb0e1e234453b4547928222da255c1f30c8e1f243e386370c66189425584090d1216b438783c30df6151c46886950d1a1a3c64546fb82f6301a34ac7cb0f921f1c3e2873b11a232e43488c888b5b05ec319862d0c4a0e7c1cb86e70a8e23446f785ab0632212a255c1f3023619bc0bd80db09561a245f681c50b5a194e32a88d925c116b60bd84ab075e1a342d686530b32030c16481688ca705ec6ef8a010f8e18cc3128d750a92147c63c45ad9bbe1f1c31686250b5a365c2c88c7a8957177c31b862d08d63764221850e83e7036c32385df0f961f1c31b86330c5a07cc255868908d6102428786518d1e1a4463f450f8f961f1c634868d18d912ae3e487c701b6046c0f984ab0e1e13a433787c50a1e1cec28a88310ca2277c1ea8e168ca30f546f9450f823607cc25587c90f8e143c38746438a3a24aa287c4e90cde05ec3e587c50c5a18941cf83970a1e11b436582230b560c64917863d24664a9c94a81ef0c8620741f9864f8d1e2862321ce3f143e132a287c6250c66151c337817b0f961f1c1cf8397063248bc44c92a70d1e1a442118cb918ba207450f44ab8cde1f2c3e387c50c66189431f86e70dd2151c9179233254e1b14363846d0446226421181ef0d1e1a4440e8a1f197107ce08d866f0f961f140f9863f245e48cc0f582230d8d07ce08d81f30d1219bc917923303d6088c33787cb0f8a2dbc365817114d507ce3e487c70e1e13a408d866f01b61f2c3e2922f25c22dbc919923703d6088c365846d1c4622641e8817103e6287a18ec19d16f5046e06d817b1bba177c7158671063a38bc970926f11b223a4719811b1c5a1e0c3a386fb16ee195a252c1c50349046e06d8e15063a38bc2ef8e2b02f6377433892e1246e236408d846d094a1f2c3e286cb0a1e38cc111863d109e48bc91987c90f8e18b4312870f09d212ac01b868b0d1a0f0402c81e91c0e0f0c178881d0d1216ac63e44ab844638bc70a84ab02f637742ef8e2b0ce238543e487c70c6e18b41ea81ef03d621f43b3868f0d1211ac64b450f80a21944255c71b07a912963e587c508810c7608d846d1c2a036c3e587c5063a0f3c220c63f0d890f3e3e487c517321cea18ec17b1bba177c71586711061046e06d811a831f1c6c1e7411b82f637742ef8e2b0ce21c0c70a40db863a036c28780951cb2177c729811b07d20e941cb84a508820aa40c782c5133212aa0c7c7cb0f8a063a2afc02107c9143e06d8e3f0bbe394c719866f02360fa491792e124de48cc95388d91176143c14a855f13aa008464e81c107c6088c4ab81c508da37bc329841f0d1e07aa2afc5df1ca638cc337801f07ca0f8c28a846d099613a40968171083d143e701926f117620f443192e1122609dc2878d91003e0f9428a85450e4a3962287c27d0f921f1c2878e570e2e1c4427486e70996148472c450f8ed2380a255c7cb0f921f1c6158c250d1a08445d543358c8e048c44d4131854a288a08dc0db0bbe394c255864900a2046c2f380db0c8e1eec1d483a5026233846e981dd1a3a2e742de833487ef08440d14335907a4b2c2af864f07ee236c97181b112960d8419a44c986c61eb2255c31d094b0fa401083e3088311b406d84a50262110471944a58bbe394a220c3e91a3a0fd444c89151c250ee638c87ae866b1c743d7431d81b6388c1f88d1c83e71a24630411b81b6177c08d8e52831f0f8c19686ca82470ea41d281228237036c09883e9023610f41e2818e83c320f431e87d724b61f6a0c7c0db02e338cc2218e12826319bc719411ba4ae046a091c8f307c5047e3448292823738cc06dc3e90bbe1f2c3e487c70c6e18b4312811f00a2110433680db0ece1d943c4878b0f06046c091813108d632342d5817124ae0cd471641718f9618dc31685df08d6189464685ab00a21f243e284d51ace1cec644871b24ae38ba098c12d02e204c493788bb09d20edc344818f0a2a132492b8e24831f01443e587c90f8a32c438d814d099a21320b8c62d0c4a16ac3448131a4ae)))) (q (q (ReplayFast.packedGroup 6 0x265c38d8deb010b1a049584083874a0e5c0d48929058a18940c487c907520e7c6958c711c8a20d4155805d147e1c6c4cb407b803e06a402985df00f602544948515010639046888e350cde39242c784cf11724a9c2108011087a047a041c1a9003e01ec49483df07520e940ee801b000a1f2c3e283970106247439b86450d961a0412540838f961f243e2829508821cf203dc3a9074a06a40ee801f00ea014c1cb82c5172a177c1d483a5073e0e5c6f08e4118e2391433782ab122901d63e587c507520e941cb81df02d201ec00f832d003601d4365882507be4cd40ee8929058a02041148d2b10f634ca040cdcb10f6374203ac07b03be0cb40b487cb0f8a0ea41d2807519ea02046e581dd035a26ba040c0990022370a03ac05300ea07fc33b81eb1082487c03d81df065a007c0b483a90c6e18cc1d2808103ba357c0b689af0a2a104c0d781b312522d940e387211a310206029807503fe19dc0f58841243e0d6203dc16900ea014c08d8081002e01ec1118085256218fc0ff867703d6210490f87c90f8a0ea41d2839f072e020c6e58c7103660a54155873d1c89020e0ff867703d6210490f87cb0f92198c0e281af070d01ee0408017023601d40ff80530f961f1412986c70d9618fc041807b09f6223c2e08b6f1c4517063e587c90b82267433045c18f921f141d483a5073e0e5c6388a4507ae4a0c72244fb873e01d40ff80530cee000c000862d24664a9c0f687db083e0bc42bd843d0a9e109c031438796de374a129c7cb0f8a2be2040c16903be02020b4c5df00ea07fc02986370c66008400c88c3023638642088d2b1c8211d40b4822316d210f4221811f878a382a03ac075023e008412981a28593198c129c1b702d106b61ed86ca82db26bc1ee8972823f077c03a83a9072e092c3e587c5074a0b240d1408187520e5c125816880eb01d402986770f961f243e286330c4a006400d8017034607140b680810cc20fa408f854d0a921bac39e82950f75047e494811f16220e941cb8929058a17042ef87c71c3a28843468c1a823f34640078d688103005c00d80190a2a24a44e386370c661f2c3e481a302da19842058689253e069a03ac0530cee1f2c3e486370c660e941cf81a3034e071403a80190036005c0b686610816094c1118085010207ac95888410c7e487c0d6851509f6047a0d6c633074a222c3e487c50c4a06b439e854d16162ef45dc8a091752032438e8d8c835b0a540d683ce84a718dc03a801b0c661f2c3e481a302da198420583e9074a005c445811b003207140d387c5070e1b1c365863f010601ec129873d0e760a5428a87bb879e03f4685800f1aad0f3e1d483a5073e0e5c4dc42538c6618941d2839f072e15341628253023f047c4e342538f961f243e387c50f762c2c4c98bbd17762ee45db8a09175206341b185f5095e09742b182db05360324129878b1b210e1e02987c5174e1f1c5d286770bbe1f2c365846d16d222cc5d18e5280eb068c0ef87cb0f8a0ea41d2807500420cb4164c1dd104a1b2a03ac0530cee077c3e587c90f8a18dc31283a9074a0e7c1cb811b093605a49588223049606dc16481bb0c7e07ac3318c710e7a21046958e191c8a48dc52e405380a601d408d88c31c5101d603a8e3300a600840e182950bbe38ac4ab8ddd0ce2342203ac05312ae377411185df1c5619c46fa88731c65014e02987d100ea125c958866b0446371c1e78e2f10fa0aa41c38d7c90fb014c3e88075048238cc24b92b10cd6006c08c83b10446371c3e587c90c6618b431285ab0a964b8c0e286631c5207340618a26879f014c3e88075092e4ac431f866b0446371c3e487c512021cf2029c7d1044601d46e387cb0f9205ec70a811b1c52198c33092bb038a0fa423681af256220cc31f92d907aa0f3c029887d1afa02bc16488fc8fa3177c71587cb0f921f143e8817b1c2a046c6ee8e290ce219841f486cb08da1c0a3e8c0750f961f143e849298f921f141d28397057a1d02029c5150a3e149471280531c5d23f631b86331422102a03acdc70bbe38ac69480751bba19c47198df50f1b0c244df40759c6637d40bd8dc700ea025471782a3125101d64b787cb0f8a1a04363817b076219146fa801f018e371c111878d052a274447e83e524f205ec1858da700ea012450d478d8c5a18942d5878d1c5e0a8c4fb478d8f921f143c6496f9bea371c6be82a11253177c715866d122b1f2c3e2868113ea1b1a479cc5702122bba46fc78313fa1df244dc309122121ce1849234909719c491748298a7a139a409c595061a4b4a405cdb1094e38da403c7c700b2323c3b3880a8ff700fc03247eda5fa232a3e7c02103811eae27487008f53010421c477580a21a2c01b4769809616a421c46fb83de1fb403b45ad965e2c6c06689ce8a1f1d9459c431d809a07ea0f9c0410019067e02681fc82e3010422b8436829b1a3c3468c3e8237036c32386370c66046c0f98171029a0c742d6850f033d0c5e23a8702833f1f143e586cb044619bc0bd819f0d2a349c18b8d368d2b11d465d419f8f8a1f2c36582230cde05ec1238695062e067c6e9469587520e941cf83971bde36f43c1922f25c6237c0e28bed0d3116b618e8171023607cc33780db0c8e11b42d68651887a32ea2d6c6370c660f4218ec1710c8e18dc319831d0a1f10f41e8c4110789) (q (ReplayFast.packedGroup 6 0x2cfc0848c388203053461d40fd951a2c340868b0880a7014c06dc96d1ad90266037806d16d10256290892a80f7053c08b89ef104101762c781cc80b31dd402c405381fa036c461805d012a040402987830022345a029c6370c5a177c03d80db013211ac029844300b21c643e587c90cc20fa433987c7074a0e5c64b871d0e3618f46048c8b109e0b1400883c10a7a345c2778d0e82031f243e580db0cc60714330807b0132014c33987c70f8a383c6e18783006e4b84971921f044606c436587210e3a05b204ac05d01b603f431b862d0bbe01ec04c846b0f961f2433180530f8e18cc31281011c22383c04a87830b561434704858f191e330c6638ca90d1e1bd45e0819d17ed040602980fd00ba110c00886370c5a177c03d80db013211ac02987c70c4a346468b80950f0616ac687858f191d017607e807b01b6230c31683b100ba18941cf839702021ba43228681063205a425385b082d327443ef87dd1995040603d80db118627443ef86370c5a177c04c846b00a61f1c31285ab02d2163c0808e3b00b221b43b28c0882d301ec06d88c313a21f7c31b862d0bbe0264235805302d2201c40f84431392370c1518df082d318dc31685df00f6036c04c846b07520e7c1cb831906361f5412081f10156052207ec0db00f602642ef84aa81b7014c339807b0bbe03f40b4809501b637944ab87d51b9a088c97088232459036e03d8169012a357c06d84c500a619cc3e487c7035a094c4268e5508861ba43d5870e84a706b407e81691abe036c02986730f921f1c12b8de90d121ba438782531bb1095e03d83b112ae1f5434082230c8a1ba46e788431bf9094e27484430e0107860e381ae835b03f403d8169012a357c06d80530ce61e0c0d68deb0e8e4b8493788d911d2195c5bb8c14835b1e0c0b48d5f00a619cc06d807b012a1f2c3e283a5072e255c3ea868104461b1415f81ad1ba24b8c0e38d18835b00dc3e487c70e8e30ac641872102db0f6465e416981fa014c33985df035a37940b68168835b03f40298673035a377c2c7807b00ba014c94984e9039a10f422183c91bb1073691792a724de22ec08d841a835b014c339816d02d2014a0b6c07b00a6163c40e895511f6255c3ea8d7f1bee372411182ce82d31f2c3e2868125aa1b1207ecd5f00a603f42c781df0af620742ca80db0ce6017491792e124664a9c46c81ed1ab607340e2865502d21a3c1f941698bbe202a080c5df1c6e110c70440fd80ba18b431280fd0b62129c2d540fd80a619cc92b80530ce6177c08080fd1c6e014c03d805d245e18f49539295023f108c08dc46d2536046207ec67301fa0784178864e8203077c02e87c70f8a356c50c84a709fa316462b868b00a6177c1888673245e095c20c877c81fb020491740858a2a4b5408c4081883248cc0f686910ef901ee029817b023601ec6f08677249e1f2c04082230f8a046c0bd807b1bc21b2c23680530cee3924080841f0846282c042858f016238d2040c11b00f6014c0bd8de10cee48a4029811b02f601ec6f086771c9202040f7407b80f61f2c3e487c50cc6071407e8223023e11b4362866b25c5048e18681ee823f03f4111807b0bbe4aec70e81231c4503f63e587c515f21f2c3e4866107d2040407e80530bbe047c33b8169024638746d88595259d05a6029807b020203f43e587c90cc20fa408f86770c6e18cc331840b038a06a402e87c51c4636ec363863f07a6223c44a92a72596108c0d88591052a284471f873d015e247a091c053020203f43e587c90cc20fa408f862d0c4a16c4091888f0cee05ec51387c70f8a05a418685951a7105a61e98da28247014c08080fd0f961f2433083e9023e19dc0bd8a270c6e18cc205805d0f8e48cc953841f084610f43ba8955103a1d9450881ed029a193208fc17b0bbe28046f28def1b2e0f4c33785950ee1040603d81a902f61f2c3e286370c4a0ea41cb849b04961b2a07ec07b035201743e587c90c6e18cc31283a5072e198c33081c507d2102c1d780c3050a04142a482bd0ede271c48f8a3b01fa04046ab40858bbe390402e8053088628447054081861237e203dc07b0236357a03dc8c3079d01d63e487c512b501763e587c907520e941cf839700ea017403d817b023636f46f08019059101ee02e807507520e941cf83970042007c6de807b12520f7c042407b80ba008400d8d250c6e0ea40558625072e007c0c487cb0f920e941628dd100f60f7c1ee86610246372c06d83351112247438e89a480f7017401083a5072e007c1628075073e0ea46de87cb0f9201ec331808107b6021203dc021074a006c3e587c5075207744128a0680bb1f2c3e487c500ba198c330807b00360f6c503407b8f961f2402e866107d2198c0e281a900ea05ec500807b002e35d4041876f1bd5020e29282ab01f901ee3e487cb00ba198c31b86250aa5017603a805d02f6046c6f0405d835201d402986370c6618941d483a5072e007c00d888b031202ac0ee807b07d20f6c1ee8929058a020c02e8d2119ca34cc0e382ab15fe2db406589ea80bb0e941cb81a912520b1402e88e1023e071c68c82ab19dd047e5828b8b00de264202ec3a5072e06a416286331116177c02e811f1b0e33bc6c6866f038e1c7c65f411f8556033c0668d19038e271202ec7cb0f9201746078b6b0c96304202ec05d0f92) (ReplayFast.packedGroup 6 0x2c424fbc2e713eb15cc08240e381c6180e301818493d70ba4385876093bf142428580da93ab115421c49af8d0226ba4e8c2bb0f5527361f284b30231272607f856d0ae6137a4e3c439096210ea316c2210122119c356862d0d5d182630487b8903b173c09684b91039271631f84e6937318fc38782e90e2926d622b84348f9719f43e54431885e10942188806935f09040fe49a589fe04b24cec4f10999266633f843a8b2f13342cb877c932f0fcc2fc84388ccb0ffc3324993933a0f124c8c295250d25d60cd819700c525ce1f48971838a199a4b7c3ed0e0525b60cd81950036122c045495b800a35c24abc7831709231650686771189255619b8796926b0b9416e81c0812308840d3408f811e0004048492984ba12bc22347e185b6158c07c87e10145247e16f8261036a077248ed2d9164124563048188921f164c26649018ade159c1f248fd8e861cf429787608437087c10d80748433086410e807491e3121424a83c701b60ff41f243ab868a0eaa476c047091610da1e3c3b107b2202c1e285d5078d1b9608c84090d9512d637284b5119d238601087b1023215a420948d1803228e2461c67f092210da459c01d056a070a444c51f099521f60ea81a3081e0864332887b898202aa436c45d04420192426c1c106da0b7401b484385ce0692420c41307c920d60ea82e9034920ae10887c6867f176c19f48258aea15c41e3433f87be1e8c19f81fa9047181440fc3710f71099636286cd04ca233a40ec5f701b615a42b383c69017072c2ff83c70ace036a403c3c908720f142b785f90b9a12cc06d480187c60464380c5f70e011f7e3018c9a8f8b08441fb87b30f8a069a3eec7830dfd1f6e2c78b7c8fab347c3cb47d18b1e13323e5c0010f8f07ec0fc81a3034e1eec19c87c68f8b0ce43e247c98d0207e23e3c3670f8b098403a47bb834e0b940d147b384220fdc17281a68f6300841f147ab8032091c0e14775a3760fb48d6477183460d040d2476f83aa068a3b5c73d0e8615ac3b046f58b1e1bd239bc57719310cee0fe833b03f11cae11e81f88e3f1a040fd47018ad207c237ac4230d572004267468980421a22348cca30e561912344c1bf0d1207f2093c33d024e109a347c45307fa036a344c1f906ca0b7c31d464f86de038c30181888c9b181c30486cc863b1a0c18e463b84ce0cec03a463783aa199a319c319026918b61a286a107560f22312c6ab0d5a0d142ed87a08bbf08f40fe80010385170630181828aa7201444a450d8bfe036a27ec67519d913ee36386cd14aa06fa26bd21f246e0f5438f81b089570d1c21344a18ad61d7a220c0af0a7e1bac271442985da1ec220dc5cb11420bdc0a38799029e0c3410342d585aa1bcc3a744098c020dc439c87b887e7115465243df86921a9c3d143d18af20bbc08243cf838e195c47881b0875b15e42b68740875315a42bb80ea874b1ad4322439f803e151408c40ed868a1e8a074c0e9000603b21cbc6db066a0dd436243358db61b22190c5cf0baa1392134c06700c609a4055431f8db61ab212fc67f0082116c21b4037806e097a188c03715f507c601b84a0839700dc0e541e9806e293a0bdc037150d036e01b863a80eb00dc1d6405986120c347e04053863e0e3c190405186860a4a01bc05301b60cd431f817b1a7e4ac42368051103a07a450080371bd61bac6ef92af02f607a419a80371bd61bac6ef863f00a634fc50087cb0f8a1b1c6a385150a3e01d46ba403780a60cd431f92b102f607a469f8a0101b6014440e846d0e3200dc6ef88d1255d00de19a863f00a634fc0f48a01256205ec02c80db00a21dac40e846d0f921f1c3748de909fa1e0c97085a9006e48dc663871b07ad07a60bd8053066a18fc3e587c50d8e351c461805101b60c243b58053066a18fc958846d1a7e37e46f992e1246e0f4c1f88d0080b3036c028817b0bbe0c446f2405181b60e94336817b073e0e5c970922f246e48cc18c80db074a19b402c805100a60cd431f817b0f961f143638d4704464ac469f87c718ba1d94629842518761a440f483a9118607c447643a980a60cd431f92b108da34fc6a943a5866a18fc3e587c50d8e088c0bd80db0bbe0e9202cc3350c7e05ec3e587c50d8e088c06d85df00b20e9649a8de480b301640ff868d074a014c19a863f02f61f2c3e286c71a8e230c9588d3f076618dc319862d0346069c0db8411078a04b42148705001a135c288405980b207c41d2c6330c6e014c19a863f02f61f2c3e286c71a8e230c69f84090f8e0e7c1cb882b063230d202cc05901b619b402983350c7e05ec3e587c50d8e351c46182232562124469f86370c660e7c1cb87650d1607c42048319245e0e9491981ab03d223b461943a5873e0e5c0bd8335063218cc31b80530c7e1f2c3e286c71a8e230c69f8409105630c20f8c053066a18fc0bd87cb0f8a1b1c6a388c31a7e18dc31981f107a1016606d866d00a60cd431f817b0f961f143638d47118600dc02c868d08ae18cc31b83350c7e014c69f84090f961f14363822302f60e7c1cb922f063248cc61b81e911d90e1e4798b4e86b3042c56c433580a60cb61d987b2859330a40f442c597a22f4c3b28bce857b4a5448742578612499a129c46d07a507c622b805282f7014c3418d3f02f506b6279929282db17d41b18a0e82d34ca43d6414d95be))) (q (ReplayFast.packedGroup 6 0x1e1c35d86b916762d0c0e484ad0be21e8c3d687631439064e0c781090aa2066c0ca898d06521c6c04d8635031624b41c6893f00f21d3c59d819316321e2c5a684290dde1c243b188c78f2e2d3a3c5c18f021206540c98b190e36066c4c6818b0aa20ca40928209071a01e43a78b3b0f0e2d2c496893f073a18bc3c587a50e1a1e3c5a341938316063c084855106520494104871b016e064c07d478f8172009407d478b831e0ca4084809b032a065c3b18b4f050e1e5c379868d1632067407e47878c720e9c32e88ce8e9f00cc25680a48aa306543e187c11696286c5a64193831e0654084871b033600944c6418f8c5e0e740cb818f0f462bba0c7c195032e2a841aa871b0656063c57682db0ac61efc0cb819b130e0654550809b0c4e062c31c83a7072a39440c987b9039217d42a88647119e2bac12e85168aa306540cb8aa10bea1efc0cd898703161544575825d095e24b444189270f1e1d4a2a8c195032e2a842fa87bf0336261c0c587ad128e252c4a692fd125a1d4c128878f1576236c35d84a315c5064e3df81970336261c04d819503161c642a886470ea2246c4939329125a094412e8abb15d61ae40c981c88aa31c6404d8e510f7e065c0cd8987031618e41d388cf1c8e2bac12e864b0d1a24b45578ab3124e0b540ce8abe831f0cac3df8195032e2a841aa819b130e1c6c04d86350746062c31c83a7031e07242a888cf0ebe1d8457587190dde09740c98945129a2284496879705a6170c55f85ef8e162b922a8c09b032e066c4c38d1b006600c456e865f155d0ab60188d1a831f189c1ca87b9032a065c550871b01360664397872d158a033607480c91b1d026e3138195032e0e540cc818f0f720ab4394872f0e5a03a404d8551061a1c6c066810912c62b9c56280cf0bdd03360ca819901d2259c58f8b49019a17be3e98d728aa306540cc80e90c5e0e743d1819b0316065c31c83a71662267c62b8ad3149a312c5fe87bf0b960cdc06785570bde0b341ad8d850f0636243aa88cf18a6097425788828137189c1ca87b90e3218bc1ce87a3032a062c0cc85810b261634162838106b21efc04d810b0f1216b459785571196231c294409b8f7e06540cc80e90336062c0cb8a95130a2b0c56880c9059a0d6c2ab85291b0a2324978878b102221e443f809b01f10b160ca81970aa10ab60c7862f073a1e8c0ca8197055a0b142a8c10f021a1db455342c58c4e0e543dc87190336065c50f82c50aa21e240858985095e128c56a86b7159915461c0856305b618bc1ce87a306b21efc2c685810336062c0cb8639074e154446d8647124a233c3a787871106280c085898504ba2b52501c19b032a262412e8b32858b18bc1ce87a306b20e0431383950f721c6450182c4943f06540cb8b3502162b5a1acc195032e0d62501c19b032e1e24085835f130a2ae425786b915a91e260cd8195131212bc2518b330d6e2caa1c0c195032e06644de810b139d0b161bf837d070216342c081950316065c31c83a70ac6154446d8647124a241c467874f0f061b54599810b15a90ab63138395031e1ee438c862f073a1e8c0cd8195031618e41d38199055a233c4ed87891662267c62b8a4d18aa314c3df833705b6158c12e84af058a21a44968163022d1e260cd819503160be4182871b02122d345a7898d0f122d2a4edc19b0316065c0cc8ad315de2bb44c389c315d60be418287898f7e0b6c2b1825d095e24b4162c92712121d3c3c186d4855b189c1ca818f0f721c64317839d0f4606540cb8647058a0c2c17c83050f120ab4491caed02122d32156c71b0e32066c0c581970f820b6c2b187511236248c4938a0310ea24b44ed8551143e04242f985ef02c2261c5718ae7055a09443618739156d287e0cd8195131a24a41288b4b0d722c4a4edc19b032a276c084898d1252128c5a586b71685276e0cd8197130e24a42518aeb0d6e2b8a3c4c30d0c5e0e743d18195032e1d8c4b18aef0f0a1e247258de30fdb1a043f447638212172c5a7471b832a065c0cc89db0212270a2a8c7c105b6158c3f68750858b066c0ca818b032e0664598899f18ae2b4c5268c550f7e172c16d85630ea2248c49288751252314c35b8c450be6128c46d418f8c5e0e743d1819b032a062c0cb8639074e06640e487bd14162824598899f18ae2b4c52685f50b96063c12e825904a2314c5ba82c5119e196c32e86bb18aa30cc6228563006612b403788d313de027a0c7c19715a618bc1ce87a318ae172c19b8195166217d41b18199149a066c4cf87bd031618e41d38551071a24b44a68927083a1c6450f8c53119e191c0c78c550cb230cc25685611105063e0cb8ad30c5e0e743d18c570b961d8c0ca8b310bea0664526819b133e1ef40c5871b0ac6312c46d8753095a128c3c18c33031e31141ec8e1a943f062c4968909033229340cd899f0c6a0e8c25789291106191c2b1875f18a915460ca8b310bea0d8c0cc8a4d0336267c3de86350746062c16b82cd05b60b4c5ba8bfd18aa2fc450d8c53095e287c3af89eb0e321cc4623841d1896154450e4a1f8c8e197c2238c33120e158446d4a1b8c720e9c32d88ce9433028c4f787d8941f03241668b4102e9282e0ca81970ee61d9c1c34a09832a065c3b2835986b22cda503c45702e210e447681e9078928062e984aa9083273442049fd87d6) (q (ReplayFast.packedGroup 6 0x25c54a85bf0316063c30e8869033626241878b2b06621ae4587825100e20282198c195012e073c0b38381019a287c2b18197152a16fc0c5818f05ef18740cd82f713110c3e0e781670702033450f8563032a065c04b8a950b7e062c0c7861d0336262435b82f794060094156c8690149063e0b38195012e259431383950bc617945978b2b0d7a1ee4399864482db06541ec8489164e192471340cd839e065404b8167032e05b40c780cd0bc6179c597891b0391063e0ca8097032e2a540b383810c6a0e8c2ae85570ac22cb45978b27123607240b18a03031e1d7c3b089eb0e621c1c58b8b1b06b20cc405b82d306ba0c3a0c7c16314060654599816d03362624323865f160200c40528079120e111a0b1c639074e058a0b6c1950336262431c83a7095e12b45998b2702c7196446740cd82ce06540cb8097152a16fc0cd89890702062c31c83a711b6220430e893d05ee21a440880cd1666233c50d865916022c9c12c874e819b059c0ca8197012e2a542df819b13120e0404d839d0c5e097406686ef0f4a0d64143868d01fa058c1028b1682c706540cd8989014a00c40ce8b00819b06540cd8989032e2a541ce862f12aa2cdc3d287070e122cb458b82d30f1d025e0cd819702ce042c4c280cd15aa12bc12e8195012e07243de81630bd20e0404d86350746062c1ce862f0f5a25244a58875088e191c3d183590b7a236c2b18a1f0ec21bbc4a288a11296062c0cb85bd0f2e236c198855d157a1c2c56740cd832a065c04b81c90f7a058c0cd8167021626142f48381013618e41d388cf0c8e17c43d68359128e252c4a685bd1ca24bf40668a1f14360ab455540cd8336065c4c2818b05b6158c3a988db0f22128c4968acd04a21aec55c40978336065c0b3810b130a026c0ca809715aa1ae435b8ab9011e01b469a4097832e059c0858381013606540cc809702da287c343891b019a2b0a0b6c19b032e042c4c28ab900da12bc12e87c30bd20e040c5856302da18744348025014505b60cb839d0c5e16f43d18ad8812f058c0b3819b032e042c4c284af0f8617a41c0818b0d7e1b0c566806f031e05b450f868712362b0c56880c90aae025a0b6c56302d9063e0cb8961073a18bc2de85b915b22b3c2c187a482db066c0cb8985095e09743e18635031618e446d887f120e4bac223847b0c8e19241e584111591058e0cd819702ce042c4c28381032a0dfc1b1816302be0d7c1ad81c915722b0c35c868715aa287c25780250fc1059e0ca8197031e2cc40b38c5302da18661b1835f03921ae45e7416d832e063c56981951662059c62985f111e60cdc2e58199149a05b462a856305b6073c0cd899f0136062c30c81c90bea1eb44a5894d11b624b425182510f17311435d8bce8c33066c4cf81951662062c35c86b7179e311412885f30946220a264c5f50991059e0cc818f149a05b462a81cf032e2b4c0cd899f032a2cc40c5839d0c5e064c3d188f2828b059c257825d11060e340a2807913f2045c0ae80f682cf09740b3419384ba0b6c19b819302cf059c0b2838d00f2045a0c9c3370b9612bc12e856305b6220c30e816310d2045a0b6c1cf031e0664526819715a6066c4cf81951662026c31a83a303160e74317878b03260b5c16682d316ea2ff45f88a1b0d0e314c0e484af0bea18643d2875d085223cc38c8c330b9615840b64619833229340cb8ad3032a2cc40c586ef0e161c2462388f30b8a15743ea41cf8136338a0c9c18f14421e2c0c98199149a065c569819b133e0654598809b0c6a0e8c0c5838d115204944fc88a1106e28745ba80310b0e311c30c87610c8e073a50ec18f14421e2c0c9819b133e026c50d8a1d095e314a510c1951662065c1b1835b03921a1c5fe478b832e063c569819516620e74317832f066e2fc43c588f2943b0664526819715a6066c4cf8195166218d40c5838d115227e44508a19186610a430c8c470b8a157405c888302c203da50cc0790e9d1866377870711e6172c3cb41938336267c12c825d16ea286c629418f8136066c0ca818b032e1c6c0c78109065226340c9860f0c32184c2ae85570ac2158c5a38b4916762d342a8891b0392231c493892d04b2097458387871695249e31a819505ae0b4c5838b190e1610a2463c635074606544a6893f0f5e1c643ae86ef0e0e231a48dc627072a1cb43dc4551832a065c1a88357163e1a1c0e44193832a063c084819b131a0ca438d809b0316065c0c98b070062096416b85510392246c5a587c3095e249c1a88b1f0d0e2d3432580a50fe620dc16c492785ae0964018838d124b01e4052491b833606544c6818b0d6e1ae45a1808f1626128c3f2835319aa28622a8c71b05ae066c0ca8109131a0964018832903161ef41ab892d071a253403c80a50c221eb20c9c195031e04240cd898d0e36026c0c58197073a18bc2a8819306fa0b3416d82d3163e2d3458c8a1b169612bc34381c90e5e1c643988b490bda1ebc4a588db0ec61e2e38487a48e5f0654084819b131a0ca431a83a306961d7c5d08763169e191c3778797127621d449446878c4e0e5439787b88327063c08481950136065c0c9835306ae0c0458981c90d722d2c2f88b4f0d8639446f686870d161f3492b8e308be30e7431787a28327063c0848551033606544c6809b0316065c1ce862f0326094412e8b131696) (ReplayFast.packedGroup 6 0x1c6c377818b05f2282c18587070e122b9455f82d3017e22a498d82888a1f06540cb8aeb02122d2a233c35d082d111e01880a4882f18d41d1875f0db600d21c3c627072a1ee41aec6790fd10c3e16c830f18a90cc616c8195032e0e1a187c195032e248a17fc2d9032a065c5fe8b1b02162b0a17bc8c111ae1bfa16cc195032e04e401a82f70336065c233822100d107de28e8a78820719f411e810282e701144d7416f8cfa040e10981f681eb1bac29d84e6819b12444cc409b84ba1b5204cc8750da9025e12e84af0ff902262b18b6680f719ec020845d087100d60448099087a058c1ce83a7012e06540cb81391b5e25d40208da5088636741e48009006a365431383a3033618bc1ca8417019a163c3d18c1d0136141c3dc8db300f61e0c32286bd1359033604b8195032e04e46dc4099806a025c0ca81970272066c04c899b134e0b646dc4099873a00d404b8195032e04e40cd862f0f4636e404480990137026c3b687651345026e4d087731361026604d8089012e06540cb81391b7218bc1ce87a3006a058c6ca8daf0c4e0e543dc807b0131026e31c862f07660ebc235407b83361b9c03d4099806a025c0ca81970272058c6ca8daf0336026403dcdb30f0601ec4d0409987460e7431c862f074e0e54322867f1b4a11ac2c78c1d0a0e1c3c48d84de8113025c0ca8197027236e401a81631b2a066c4cf807b8612366201ac097032a065c09c8163013600d421e8daf1b2a19c40cd819700d207fc031803b1a4601b40f59233109500d60ca81970272025c6d781631b2a19c404d819b006a07fc030803b0082348c6d2806f113100d604b8195032e04e40b18d95013636bc17f8da50132348c01d8cf11b2a026469186710336065403d8a0d113e229c91b921f0fae07ac11180cd0112040c00d80191ade36846c983d307ae00d406781b080f7365433880f50132335c2f486990d2e16f403d40f591ee23e492d87d7083e03340f5407b8316065c0cc84af022e1fbc4f789e911a605bc0b980f506f60d5403d89bc85ff06540cb8139012e066c02a82f79b3a004467842d983360e74317876d0f4626a216ac6ab08410ab62c79256853719b44ab4167808226620b1c19b032e49520a7c3a3073a0a4a076c0ed0eda1d9c5a840ed8a1e2cc204dc195032e04e404b8db91b5e026c3c18db30c4e0e540768163166225945878765029e2ce20b1c627032a0e543b6876712ce2c4c5a8814f8f721afc3f440ed832a065c09c80971b7236bc04d87831b66189c0cd8395029e1db43b38967131a2d4406687b901da2d0a0a7c195032e04e404b8db91b5e026c3c18db30c4e066c1ca8b3112ca26243b280cd16722cac3dc80ed8d7a1fa204dc195032e04e404b8db90c5e0e743d180ed0136335c5a78b370b7e1dcc1948b5b02c6053c17f8d98829f06540cd898f04ba062c1c687f5029d058e0cc819513c20b3416d8b230d0e2d62066c2230336065423680cc81db025c0ca81970272066c1ce862f0f4636e40b18167169e2cdc4c7877316b61ae435b80ed019a2c520b3c1950c5e0e743d18097032e04e46dc81631b5e189c1ca87831b660a6c59889650eca059c59c429b8c4e06541ca876d0ece259c5a881678f721acc3f4416396662d2c3b68b5481db065435b85f11689033604780cc8137065c0ca809b0be22a9a066c0711a45026e0ca819715422a5409c80970eda36e204bc6350746066c0ca818b032e0e7431781990136059c04b810f021a26cc4c180cd15461f0c12e84af01da058c0e483570f461eb4553894512924ca42de832b114221d443f8797088e158c37786470ec22a920b1c0ed032e059c04b810f033606540868983019a2a8c25787c303160e743178163053624a448388db0b7a1e8c553429b82ce025c087810d02c603b40cb819b032a260c0668aa3095e1f0c04d86350746062c1ce862f0c8e0a6c38c87a31ca22a9c2de832b0d1a220446580fd11424bf43cb86ef0ec22a9432582d515160674548429b8c4e0e543dc41cf91a6063e4f780a482c7065c0ca81991366155c2b18a9f12362a92076c19702ce025c086810f032a18bc0b1832b064a2a9c0768a9082c7025c0b3810f021a06540cb85e70392179454d86c3151e0d4c0cc89b30bc62a7c48d8aa505b6066c4c180cd154612bc12e8635031618e414d86470c922a5c1ec8410819b059c04b810d021e06540cb80cd0bce17940e486b7153503360b38097021e04340c780cd032a065c2f88aa70b7a1efc0cd8983033226cc04d818b11b620ec0b18a970066346a0b1c195032e18e41d388cf0c8e066c4c181991366058c3c38aa5151600c412c82d8831f06540cc8197136615842b18a9702c62a92066c097032a059c087810d032e17c4553832b0f7e066c4c181991366026c0c58611094612b454d8a970d6e1aec0b181c9151e2a941ab825105b6145a04bc1670136066c0ca818b032e0e743178381012e2a544c481cf019a287c16d818f0c2212bc2518b3316561adc35d87a303922c3c1ac836104a20cdc28b418f82ce0e040668a1f0ac6073c0ca8197012e2a542df819b1312026c0c5818f0392179c46d861d129621a417b87ad06fe1d3c1568b2700621e1c58042f782ce0e040668a1f0ac6062c0ca8197012e2a542df81cf031e07242f382f6831f073c0b38381019a287c2b18195032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac3df80b9032a2a841aa819913860b6401a86850c6a0e8c0c58799126624f449f9329125a0b3416d82d3158a0c3c55f8687039217d43d788db0e3215742f7875c8173065c04c8ad3032a2a841aa81991386066c4c3896305b200d434286350316186c30a84a9095e128c0a6850f15c61a9434d86a1066204ec05a8799127e24b416b82cd05b62abc562830f0cb61a4205ac2d9032a065c3b380a18d6e072204cc2d9006a1a140ca80990e360424076814501720df41828551061e158c05083310ec60a1c49c8209028e02d407d414785b2026408481950336263438d80ed028a02e401a8685060a02843b18331050e24f450c8b3b127621d41a98b1306a22c7c0188b07123e191c32e89530a1d028616c80990e3604240768145017215441878563032a065c1ab81c906a62c4c1a88b1f0602066c4c68329006a1a140c586b90a1e12bc0a380fd0d4e2cfc2e4814f120e01e445788db0142112423b86c31685053e0cd8195131a12bc04d4147895e081c429814700f223fc05286d90062191c48f8b06828b066c0ca82d90132042401a81970f861efc2878b4f0d421a8c03440ed8336065416c809902122634128825d1626143c35c819b032a0b6404c8109131a09742878035032e095407e86a3066203b44168ded060e380205cc19505b2026408483290e36062c0cb839d0c5e02e430786130aae15742b1856116922d1c1878b3b1236249c0e4892d118e282c38387a08173065416c809902121c6c01a8685032e02e416682db05a62c7c1878b190d0e07240a183310ec6282c143893d12664ca40a285ed16921cc420b872f0a1d05160cd819505b20264084898d0316236c25787af0a1e1c6420b4143873a18bc38487a08173066c0ca82d9013204244c683290e3600d434286350316065c31c87d9125a22a41c6885110ea24fc50c8b3b0172050c0a288830ec617242e2814d168e1a841e1850f0826191c115414585b2026408481950336263419480350d0a183436a850f028a0cc43cc80ed0d6e1ae43f28b42828b065416c809902120ca401a8685032e1a8c10580fc8287062c04c8329115202e43ec89ef0336065416c81090142263205cc19b032a0b6404c8109131a0ca401a8685032e12a4257814d0a1e1a843528331083603f204cc2d9006a0e8c0cd81950316065c1ca819912d62cc4526899f028602e40a7830f0f82158c04c838703920d8c2fa814518a619e41028c450d762f3c3f4825100da1f64507885705fe08bc0d482be840b062c16c81951662066c4cf8199149a053c18787c10ac602e40a18197006a02644b5838703920d8c0a28c530bea0cbc34284a300de064c12a8bb10d460cc42e588db127a1e6a0c9c7d913de028204cc199149a053c18787c10336267c0ca8b3105b2062c1ce862f0132314c0c984468133065459882d9032e18640a7830f0f8202e41978143033600d4342818b032e02644968205127e01a435083310b961e6a04cc199149a053c18785630f820cbc0a1819b133e065459882d9006a1a140c5819704aa09445d88bcf01321a9435c8331187207242e5879b095217d468f414f81720cbc0a1819b133e066452682d9006a1a1431a83a3031628840a78cdf0ec2191c1158c5302d62dd40188d14829f0b6451080b9065e050c0cd899f033229340ca8b3112d600d4342818b032e0e1c0e487bd029e314c12e8145125a184c2ae893f188e1e6c3838c56829f00d44b5846681730cbc0a18199149a00d4342838b05b60b4c1878bf1029e1c243858331188e02e4291414f8332293416d830f05ae2dd41c4863507460e74317816b18a61e840a78330865f0e7431786ef065e111e3d08c56865f1bcc18786f1188e066452684470336267c1978bb104aa1bbc0a180350d0a18d431785130786082c6198a1910a51bce377819b133e0cbc5d88255029e314c3df81430332293416c86350746062c3b08a2102d619645ba8c3305ae28641c6444783360cbc0cb8068865f1bbc0cd899f0c6a0e8c04c8331040a096412e8b7518a605ac18786f3033a2fc2102c0990662066c4cf8195166200d40a78c530d4a30e4254820513de0284036806f0f15081604c8331033229341d1839d104208141498bf0829f172c3df81430336267c0cc8a4d032a2cc416c80350d0a18d41d1818b032e064c257830f0ec228843238953120e242443a8079125a111c1668b7505fe10a43438c33039215842fa88d28133050c0cc8a4d006a1a8c3538c531872172404c882102a2053c05b8bf08133066c4cf84af04ba00d4342809882870b6401a8383070a0ccc1978143066e2ec45f88c570d46314c3a9819b133e12bc0cc8a4d006a1a1431a80a5142601e42ae8563120e311c18786d90c8e27aa3a9c19b133e06640128a4c8d671e6c2548d1e84570974257822a8d571a845044699895e1fdc4a9468d8952220445584488c97065416c80350be205a408583810e0e2cb405c864a82d30b642f88381006a1bbc3428195032e25841c381c902d21c1c3848acf157a02fc325cd6b0b2a01ec6ac4169832a065c54a83630bd20d6450485bd02d21e4a2f8c0350dde0b643428195032e0434087895f070e07243b985e706ae17c4553832b0f2a05a60b489328be306540cc819713661c1c3848a9d152202fc6b54289832a065c16c803512c60e1c0e48aa106aa) (ReplayFast.packedGroup 6 0x62c30a84a915961a94350813b06b224b449f879880e306540cd898905b200d40cb80711406095412880fd161e1a9459484a90d7201f2038c06d032a065c54a85bf0336262403782d907020b6c3e080350d0a062c03881c9013201f425484af09462ca45998b2b0d4a1a8435d80fd06b22c3c199879906c2314203ec2d900da06540cb81c90132179c54a85bf00de0e042b187c1006a1a140c5839d0c5e236c49e807c81330e7431787a1141101c60368195032e2a542df819b131201bc16c83810ac61f0401a86850316026403886470db61a645994071832a066c4c48635031618e405c8b330d6e1e2435c8b2b10fe187458792eb10d201c423d874f079602d205cc6850316025a04cc19505b201b41c0806f006a1a14308858b0bca178c5958b2f01321adc59981950336262431a863902da026c4838a19016b10445934099832a1844342864701321b6436d8b32813306542c68197152a16fc342839d0c5e23fc450807d850e1e841ac406f80da0b6401a86850c6a0e8c0cd819503320264085810d1312273c59a807d00de10a43b0816b164e191c5998a03017101be03682d90132042c0ca810d166a25942df80350d0a065c37783870c9607241ac85e714120cdc3cd8933265201bc1bf87ac80df1bbc04c82d900da04340858195166a192c1ac83370b7e00d4342879b127a01f40ca89650332273c0cd89890c6a0e8c50c8b270cbe01ba03ec06d05b202640858195021a2cd44b28199139e066c4c485bf006a1a140cb8b01006201f437783870c9607241ac8a09066e1e6c49c82090b0e2cb43858b17016e35aa03ec2d900da02640868199032a042c4e7819b131200c412c8b35006a1a1431a83a30ec202d40528195033626241d186350ec202d43238199139e00c412c862f0fe601e41048897120e161c36c8b2d16661964593856100f902d625784ad16661964593409980da0b6401a80b502d2026407683810336065c4c28aab0062096416b83a30c6a1d8432386850db6032456a40ed874618d403681690ec2191c16c8035032a065c0878a8b01da1b6c55140ed832a06640cb82d900da043c4d9819b130600c412c82d7006a1a14064c95304b6242204cc2d900da02d41d1863502d21d8432380350d0a026421480ed0336065c1c0898515aa032456440ed874618d403681690ec2191c16c80350d0a066c0ca81970332043c4c189b315462a5c064c25d017312bc4a98033124a241a05ac195032e287c0878aa4813301b431a83a3032e026456b816902d5026603682d90c6a0e8c0ca8197021e2a942f8816a80df0d743af406d806a0264037806c811305740b289f101f101be0cb819b130e09541108ab280db06540cb8099154206644e1819b130e2b4c16c8089016a05740648383064e0c945598abf02860c3c2b1806d01f200c40ce8aae80db065c04c80b5032a2a840cd898700da2aec0378ae30d862b4c16c81c9017205941aa8616819306540cb82d90132022405a8aa10336261c0368abb00de2b8c36181c90f7a02e40b2815d15a60d540cc89c30c6a0e8c0c580c901da0c3c0848879024a4ca410487af01f21c642ae875d0e0e2b92076c56305b60bea064c1970132066c4c38199004a270a05cc197033602644c38195154202d416c815d01122b4c1aa81991386258c01a818b073a18bc17c87a1070e07243de8289061e158c16d81250412009407c40b5811202e40cb809915a60b640ca8aa106aa06644e1819b130e258c01a818b073a18bc05a82f90f420e1c0e487bd051203b205ac197013206644e1819b130e009404480b9032e0264569819515420d540cd89870c6a062c0518079016a0324187810906962afc6718325071903260cb819b0132261c05c8195154206644e183a3072a1f8406380c905822b1205ac197033602644c380b901461fbc994807915a6065455083550332270c16c8719016a0c3c3f080c9019605845628ae70f5e1ce40e440b58112065c04c8ad3032a2a841aa818b0212338c1c68325016904260cc81970132270c16980b582862afa044c0b9032e026456982d9032a2a841aa819b130e022430680b5021207240a2814d01461fbc0a39329077105360cc81971386066c0128986828f022405a819701322b4c198832b0f7e065455083550332270c01a86850c6a0e8c0c587f100f222841c6879505b61bbc3ae830e828b02640cb81951542066c4c3806f15c601b455d82d90212072404480b501722b4c01a86850d76132465a850e8213065c0ca80991542066c4c3810915c6051403686c31575051604c819702122b8c19880890b862b940ca82d90b8e05343068ad306561efc05c8aa106aa06644e1819b130e062c5078ac50d0e0c3c16d87d9071a27bc41380a302ea00cc0658add15ce0f640884109832e02641988089032a1834569832b0f7e02e455083550332270c0cd8987031601bc5078ac50d0e03b618782db032502d61988195032e0264550819b130e2b4c4b182d9006a189c1ca830d0ece1e1405a81c915c61ee403786790fd234bc6f38241011d02260cb809915a60cc419587bf0172065455083550332270c0cd898705b2062c0768767039202d4571806f0be6283c0448ac50d0e0c3a05ac627072a06540cb82d906620264569876703921ee438c8963016a1af44ed87290c8903b60cb809915a6)) (q (ReplayFast.packedGroup 6 0x147c4fe42878cde110c31e884f078208141e6891c84bb0974339866d1f2509767cb866f1f41096e2c78673252509663a2873e84ab09ec3bf82950f4e1d0a128c6c30e8508be22d80da84570c2c2c99296828305040ff8066841f083c11881f8841719dc62142098322283a040c6710101081e33a8848840b19bc58141cf8cee24120e4c041140d067e1d7881c83330d9c3e24193875e202a0c7c3fb0d1d062e3448c9c82eb201c21b4089896202220b6c455132d00c62b1803082d719ec4ea4169880e26920b2c2130f95053e0578828829b01044da4147808221b20a2c6790669050e33c839682771a042ef41258cee107a086c3b511b904262e5887680df007403740e386de038a07ec57113d503e6023896c81db0ddc30440c986ee245205cc575085102de1d78824816b176c1ef40a58d06067a051c4d70cad02865f4851d14e9026e2bd851509cd026610981a6812f0d242eb87a2811312cc1e2407d8b6a187c2d94079846a070a038c52507a901be15d81c280db08840d1403584c20db40da824a806711341e284b3086d00c616d8750804b06540cb80350d0a0b640368031021a043c01281c900e200cc30686110bca2a6c0378aa706561e6449d8875032e066c0ca89830d6e026c551406f832a065c16c8025039201b4018810f021a00d44af839d0c5e01ba038c195032e0434087895f073a18bc162806f870e1e82019c195032e0b6401281c900de01b4018810d0332043c4d985630336260c3e080350d0a062c038837b06a62a3c03c8033154e1e6449e88db095e1ae45514033806a01bc3e082d900da00c4086810f032a06640cb89b30ac601c41bd807900662154180837f0336260c342818b040e01f407e4079832a065c4af839d0c5e16f42dd85b9154e2a6454e869d0b061e82038c195032e0b64037806d006204340cc810f1366158c0cd89830f8200d43428071121201e407e832704aa00cc30a85bd0b762a9c54c86a10daa2a8a019c93f0d0a06540c581970c3a1e640198aa680f3065c0cd81951306062c03c861d095212bc54c86a5154501e60ca8197011101c603782d900da00c408681950332065c08789b305b6066c4c187c1006a062c03c80fd00e202262de85bb154e1a9c54c407185b2065c0ca806d0062043c0c5806f0f8204340cd8983033226cc16d807901fa158c01a868500e22a9c03ec6a3012e2a8a03cc32704aa24b2038c06f05b201b4018810d032a06640cb810f13660b6c2b1819b13061f0401a868503160cac3cc892d127a097412a88db154603f425486a51531009603782d900da00c408681950332065c08789b305b6158c0cd89830f8200d4342818b0ee6179c1ab8025154e16f41958799127a24fc46d892d095212bc12a8a9915461a9407e402580620d5c03685e70ee601bc16c810d032a06640cb810f13660b6c0cd89830f8200d40c580250b762a6435086a7154603f412e83270a2d009601a82d900da00c4086810f00660d5c2f3877300de06540cc819713660b6c2b1819b13061f041d1818b072a21fc30e932910221ebc38c871d1526009407c80c7058100ce0cb819b032a260c25484af15321a84551403180da06540cb82d9006a00c4019810b12ca0e1c0e485e7033626242df86ef00de0e042b187c10d0a062c038843d09521a3446d85950b2224f471e879300d21ba41ac869f0c8901c603682d90066042c0ca8197006a00c44b283870392179c2df806f07020b6c2b187c1165201c403c86a50d3603f41998669016e2c5c17e86450e0a2cb203cc195033626240c58b33140612bc0e74071832a066c012898880670b6403683810336065c4c28025032a065c16c8035006225841c381c900da2a542f4819b130a1bbc037838105b6158c3e08685031600cc0388ad500f20e1412a8ab10d4a1a8c56586b306b101e60cb818b0702066c4c28195152a17a40388ad506c602d4254807d0d562b2a038c25d095e02d2019c19705b200c403683810b7a16e42c08359159e1c3455e80bb1ad500c603682d900e2042c1c08089006a0b64036803300e2042c0cb85bb159616e4567819b130a00c456a84af04ba01bc1c082db0ac61a1403c815d01f2063c4064089832e066c012898480f3066c0cb8985095e097431a862f014601e448389530c92144c1e18ac88067066c0cb806d05b201c4085898500622b54257825d0bd201bc1c082db0ac61f040c5861d10d2009404480a28063066c0cb806d05b201c408589850bd201bc1c082db0ac61f0401a8685032a062c06480311556026430e88d311b621a4456893d014a2ac412a803315961a84050835902761d9444181c906be1ae455c40a58192065c34286a306b222140ce8abc8067066c0cb89850c6a18e412a80a5089600cc1db8ac90cba104a050c0c90d0a065c35286a102761e641ac409980da0b64038810b032e066c4c2806f07020b6c3e08035032a12a42518acb159a1a9455886b704aa07241b1809900f900c601a82d900da042c064819b032e26142f4806f07020b6c2b187c1032a062c05c84a909462b2c56686a106b200c43b280a08063042c0cb819b130a062c1c085e9019202e42548acb0d420d64352813b00620964342807d0f32057c49c820901f103260cb85bd0b760d643508aca817300c412c80b58112187443480a280fb066c0cb89850d0a) (q (ReplayFast.packedGroup 6 0xe7e0aa8268839b1d3c001872f073e004c2eb866f08860734056805d1fa50736397839f0e9e004c2eb84430cde06a400181cd0b1e1ca21cfc72f0e9e000c0b980130ba2004c262810700fa400c00587a9206e164c185927d206a0e7c24b8f35252613bc81986e70c8a1a0436080531fe208a45e747a980263eba3d2c90f0e0f22e438388be8f37125c7ca472f8e9e000c397866f0886004c3cd805d201d1e6e397866f0e150fe62c7830907f11cbe397866d002640da397c0130e16400a1c5c38b0e5d1e6610881a68f2f0f0408c43f9800609ec94388610a2a496c1fc811882e719bc0b947958eaa1cea0b9c44302e51e4e114889a8f231c2c2e1478f8b2a10823c5c00f1d851e264a782788e231d540d380978e26025c3884787802239da3c2c0111cf51e061ca83a30581136e26d86448ee706943b882928edb0c2486c476797ca07540d2884d03451a360ea868c8ecb0a0c3ee44a5894a06c23a9c935006d1d3e3a7866d00261d4c3b1c003000e35ac17c47538cde17423a7c0130e9e1d460088e828e174a2438546398cfe18e23a7c01301621d3c0088e748e9f20f443187d7002239ec5148731800e004473c8ce90e5f1a044154729907a4b2c8078fe90e163eea38ec82b071708441c5471b892e091c37287aa8e1b0a440d34129834a068c0e081bf126a0db4606821881bf037c094470b85422fac5bb81b08e131c5438782e9094112b641e87d709590be633f82f88e0f48cc4318a288d1b069434681c08e0b0c2c93e4703a0c20a8486b46dd8f021b72379d27d05460bc45f581fd04fa088c92181a48de30a9427e46dd84fa1c522dbc5b7015a02bc88245b7a0b202c485645458a8a23aa0e7c677060e164451b8515023211b40e78a4925a5037e00180de8597044c16582788483164c185883881bf125c12088eb01be16da36cc0131fdd02e61f280b90e7d1b5614981a08d870a5464e469785062faa301c83f0d2d04a6094860288c3004c7f9444788c2111a35cc53b11d5125624a848501b51ace2a08495023115762ae827a8d574a2459e46a78a821a9624981188d47164c94946a18ce2458a34cc66f0d31192600180070c911a7e2c888e28d3b28cc28a83e502320fa4236890a82e716440e64129800605cc1208497025216da34dc1f905e227ca34cc6711fe10ee621d83b908711a461b6824a8d1f1d1c290813085170a2c266464991da122c07c86488d1b0a5413e8bea8c73000c003848905f218e447041638006001c0b182f881c7000c00388eb048e1eac24b80e3012512b6001830709591a2621d865b086d1a1e41e87d7095b12b44b481ee8cd30c2c8c346038006001c24b817311d6090404983690c05196e21287b10e02292a325c52f07c91926400843a8c3b13cc266461ba12e02bc8e64619a11e02bc8e14617a11e02b487642e385c61d822e2c5c5016202bc82a4615a00a02bc7d4461381623f02308c00f1dfd183e06081128c1302c4056909e8beb3eac05790148be73e940578fde8be33e9c0568fbe8b1b16347d245c98b9202bc82f45efa10a02bc8cc45eda1f202bc82b45e98a3e23d2263cfdf01623ef2255c10709550b2e16584f8850f110c31e9257123a131c14345e3a05a02bc7d745df87d6119a2e3c5c7016202bc82e45c38bbe170c0578fa28bbf041c05885c28baf3f1c0568fae8ba319b481b45cb850609e22e4d0c1015a444a2e3d0bf015a44422e2d091015a43ba2e1cfb1015a3f222dfc46d105d16f687880ad212916ee84b80ad21e516d623392ad11110d1e1a381fa8b67147c2778a7508cd166e2c9830b0b2f19b446f458d815a3ef22c5c4f31111161e14a84508b0723342cd4581861249a22aec115103221821a5c2830695155e0098ff88aa317ec2d7452385422cf2167c229059d145e33689e288b71d1432b4381800e116c1c087a88a2745f488083072369143e336863c8a1b088c5ab44d785ba1cfa16fc1c305be06fa264c7b909f512be7d480ad1f8112b618381ec8957031c96d44a9912a22fc16244a39f9a02b47da447d9f6602b47e5447b854a279223bc3f10e0511a627784f1204d06161b9818488cf147c1ea4451847a070a225c61f0c521522224c06100ca1774213444788d2036a214c5f91941107e055806888373cd40078e68882f145452543df87d214542af43d98a7a0f921e6c041045e036c23e8436878310ec21b85f70b9e16ba1dcc487045d0e5e0308a6700cd0e361748760857f0afc7cb86751ed10e2e0cb8a7e870f19d44604235846a06f21b1c34306820d8c1c3438991d21bfa1c3c39b06860d040558060870b159c28942f78f0619b417b43838bf216ba1c0c5d300cd0dfe3c1877c86fb4a14265437b8c6215321bbc3750e790d8e03384bd00c10d861b28074845f1144117435f838629bc0df4359895601921a9c36506a50d5e3a3813086a70d9c64e4351854a2faa1a5c30704f10d2621d89c70a190cee1b381c2866f187c3108512866b18ac3188512866717f40c1432989c60ca4273433186e60622197c4830dba1b92195c26301550ca62e68512864f17443cf430f847a0cea182c309060e3d5a180c8590dfd0bfe2c8842085fb4aac06b42fb847a06fa17cc4890876200421b42d98f06165a16bc5cd0baa10e2166c04108fe114421b42c587ae11b450b843a857f19cc33b8f6c8513) (ReplayFast.packedGroup 6 0x164c083830f1fee08ac277841d0aae147426788b7246e295c73c422b8616000c487822b117e09f4431827b052a069c0d281d3038609140088cf9043505462f881510dde0c2c2c9929324de4994276881724c60b2a0a8c5f1095603e40d4830b0b2612b4277883902a112b62568ff8883b0c3c7fc40f9850213e420e866d002603e47ea441d89f2107418585930b3617c627886a28b3720e43bd8fe689f3166c33a84f88b370abc2c9830b2532107408384f90cda004c2abc00b0aae3fec1ae8ff68aaf002c3f6824120911076140841d0aae13bc115827d0506069c2cd82211fed12b60038d650be2411c34f903308d31a0c41542af855e0cbc16cc01320010abe16c8013055e11a433a84ac88d30cbc7f742af865e0b643a7801308d23fbc7ed86750f02164c197800b06ba1b9c81286450cfe408452c844311461e141574469865e1e1c1978fef08d21e923c3c6751fdd1dee373877b25251e1627486dc8e671b9c3aa870e85b3004c083832f0e660c3c8008593065e002c18590251fb619b493e90290fda11a416c902686ff19b41bf4781a4fa40a2187c6810006001c187823d03fa0c6c0e1477b89d249bc36ed263125e09e436e877c8e671a14009832f0e650c6e1b2831a8ec719d433691848e9f0c2c1869160848319f400385f104260902399cd550be24092397c7ab1e591ca635f81c28e27147c49592e1246e0ef423347038cea275a357c6790d5d1bce2c886f325250cbe262832e8de70efc92b46f184da02aa31cc0132005179e0098fea865f021419745838b2222fc4538a46865f004c3c242f5892e23ac3d5824707c615a4197841285e74a444ce42998982104a146c6770ce64222042c013010909fe048806d02e709f40e29274810b02143a84163a17602b4887410fa10e02b487240d585323eea042c0d502c6021206ac0130402035404286750ec503560b9870b002605cc063827f00ba1bcc1798b9701aa043c14680110e050a36063871300223b62087d12f0e26467206ac521054a02543478b9b0c7a04c45f584eb05ea200c94a874b099e0a34087886b0022272c06a42f382e6031c042827f076e0bcc3788fd485e705cc37980c7010a105413f82f30b061c4c3c34583876e18e47f042f38a420a9404a868f173618f49378beb09fa04c427682f3252a245c3a584cf0e4e0a342f3858310c91bce0b9808504fe031c1db8fe70de31c4c31c458d860e26fa0b9c01302e502163948085000e0e2c33b86730947004c7fe441d800e0e2a100c0111cf10216100870b01090e8e07880d68403004c1008786810b004c04240f99fc635042f8408584fe080441e92cb0c7a4a5402e8003000e05cc07c8085206a3f7493e86f3061619f490740f9907a4b2c00380f90946163433e86f282e700440b98a711cf10806009827f0402031c1d1820104fe107481a8ff10de240da20ec63d252a004420e8e8a8e27000c63a4241872a0e7418d81fa810b23d42c880848403004c003827f0e5e1c4c1008733095a09047fe4733800640d40e78ffa8e5f004c02e872b80223a1213fc01304fd1c4e33c82130e551c0e67985f11d711a760ae81148be319f42f8427f84fe1d42324c60d11ce468a306c6750cee483a157c59116f20bfa145c30b234509fe157828b00161914373827f0c92004474586731d0109fe02e8003000e412c6b086750ce60be413f428b80220a2c00582af0c8a1b9c30686498c921a72306c2af0c191a76003822101221eec31ac36305251836008800b0c8a1b9c745860d2526163c740460d89de3a1a20ec0030b1e0214267427f80ba3fc413f9030855f004433c828b80ba3a12140c67514e109fe6ac85f082a30c2c2c9822b121e0a2c140827f117222fc0f3841910c6044c13d835b055e21c443787f5128e0544084860d083a1dea27cc30b0b26004c917926f24ca4a8c94981e724c60a5c276811309f209e22f8c00704261f1a28dc2a50e0511c615082a522b10fe681f80b11fa50e8e001800703161e042284299815a3f4a0e6d0f5015a426207ccfd1015a3ee204ec5d500ef1764134405d8e9e073402e8635002601dc04e8683000e3504415409d80ee163406384c501f101de0098299018e002c00180770ece07541ca83a303820b04244867f013a046214fc62b0c4612e42d784348533000c03b8be503aa070414a823d044612bc2f8867110bd01de1db863880bb07343a7805d00ee080e0098201802205ce73980ad1ce901de3a781cd02e601da094d065015a433a03bc05d0e2601dc00985d680ef01dc00990031fe2033e3388a7080ef004c397405d8d0a000c00383b700261ca4399805d025207540e884b500ba1e140088003088619bc73c8ce719d61c6c34e8e5b09da13ac745858f06120fe45068a3d118a0a5414c829f019e227c28d82010406327444192c5044611c403b47338e52004c02e8007031600446744173800605ca02ec4430cde000c02e8fe88e5f001c6ac818a8e53004c0088e808e27004c7ee418b847a1a040c546c18dce1b020e6c74f098a06a40e681630c6a004c001800701f202b469d82f88c6b19fc08384c50006001c244879681f3002c001800701f10e9e84d80ad21ed03e6244867f05f204643228395074e189c31a80f90496152c39986cc82c71a0c0b146c18eaa1c4a052c22305e202922e8c22325c5)))) (q (q (ReplayFast.packedGroup 6 0x5c0bb80e687b3007c1ec433d826e0cf418c4849854220fe0d98c6501b10d1e18983469077216c45b8a68840f0c341034839896220de20283c4906717fc1e284b1062110a6271842909cd20be3748507004920ae1e2845f062120a62c78be68c93183447386490cde464a413d115061243ba080c101175d1c0623a86f4804b138c01287008ea700943a94231804a08c21a4c02506911e160128784886300942184745804a1d121b0c02506c101e601280788e63009439843b9804a0ee2276c02509d906460128190888f00942234767804a1d9a0c5c0250315196e012865a8d1300943444495804a1252117c025045d1c0e012870285f3009417c4825804a277a0e4c0250391182601286088433009410c421b804a086a0b2c02502c9067e012819e878f00941e3463b804a18ea0ccc0250331064e0128192831f00940c74175804a05d201bc025006d0c46012831083e300940f841cb804a072a0f4c02503d105ee012817a81b7009406d4075804a01d2410c025103a10dc21d83c30e8a0f82406c025103a2d849778001101920761fd844d078920363a2843a901711541e442d58ce6163c16a40cd808e03320b6c04702d9201e07387ef85c20412210c6770845066e40b8112832f163c21040558a76292a012c19b032e49543f780550049200627485b48ffb011c46146f58ce61bd23fbc23d0f911fd610981a2832b065496b47f39282216a3f8c0af0c67005c508462f88aa0f12313c3ff02590f3e0ea81bc873b1d1c1e74395956a06569108b3c804b1fc40ca8627073a18bc1ca83190b5600920cac03d032a065c1ce8395016218ca3f7c7ef1aa2003c68247f18c4e18bc2d88025073a0e5418c47ef8022004c674411fa52a496c001811e84cf099c0ee47e58baa14422a5c5ff0a951d7e05b875e80f301e40e1837300e9154e2a983d48fc3011c04947dd8ada15cc27147d987260e4432c84bf0ebe1d841ae88ce8fab00f402085b083070dbc07581828f430d143d047cb84c61b2a3e3c03f042207d23e2c05b07911b7e2ec85108a0b14143c0436185ba0d82301c6790dbe1892119c23314c508fe12288b281bf180c0f54045808a037c0064231847e08c23e1c01d01c90d2616b834888631efc2188ca107911efe2e784250b610d1e024834702691ebe3d79145229213cc7ec47af8f5e302c7ef47af89ee13c48ab47ad914a16ba3c3c1d10f0d1ea62ec84268f2f0e6c2134787841a068a3c2c6e900061c0427147818dd213923bdc1d503491de62ba875a8e9f1ba428384e28693159c1a447458b9a159c2fb80da8e031c04096471b852a2762389c01322491c061e4870109c90f36185913486b704d42fe813c863b115c1e240d5879a0c7406a80130e1619c41ad431d85420c741e680131fde0a04343c83310c2107206ac2810e2620cc43080d4879b004400982a100f60f34343827f1cf21c6c1148b3d24f24b2c1848f210ce220f238dc4fd1ce10d6e13f902484130d6c1044609803623c21dcc03d07710a7e259829e8bdb18242f6419f833e0f22099c67502651836338860c8d67006438d467b80361aca091c6750245083e01f820e82db19ec0b642cd8cfe0b321e6c3b30036327a1dcc3cd0b4e0ee2398c40303e10f361dc85a1079907ce1d981f28e4b0ec4928471d8ce23c42381c04105f11a8e150859b842605ce0d3817303450136026859a8d3719dc33891fa8d1b0c2c3399264846308c403a40a585420292343c2a106390bd6010871b11a20bd4137c26f096917c618386868bbf102427d431d84221a0c026869b0639029641e9265259602922d9c489023109fe150827e814b02940d9459b8d061c722adc6711e41102e25f856908150e2e01f838a8aaf09f43cc44f9807e1c72276c0050ecd13ae2bd899889874bcc4cc44ad84fa0242255c3b30ab5129624588e486fb42bc056910a865f0fac5f48273912222549318203a596300a0f2c51d04e503e633b8a7081ab0a840d981e504f501ee03d820301f2004c06a427386fa132c45b88bf243e218c1398c1681f3080c0a88013065e147c10180f90cd627f482280030e161a347f440f984060cbc28f800b00220a044198861123210747f480f907d6177c2d985b5112241342758bdd0fd2413c15287251846035c13b874b064a256407d40f9800603e2234c7450ccd03e668d80f8865f0cbc157820388d2080a251c67506123102101c07b040511a60088013065e11a433a87131cfd11a60098730883b0a845bf43bd83aa0702139c27d04e612921bec51d06fa49c2164c3bd04fa09e442d885d243e48cc16481ae877b06940d381c503fe130c0d74383a15602b48814191834a069c0e98218831b0adc12181c281a306340c880d087031ef43df8778861f0fa423342f39f8a02b47d640f98ece3c7a03dc0f900f60546009900e80f7054407c8107098a004c538866b0cee19c481b904b00f60884656838107050b2e28e84ca855f004c81542418ce2480a0a8c0f90946041c07c801302a2090434180f920961a7c81b4281a5b24a5423383bd111105460038d6b105503e615780f902a219d42c9800b00264a8c38186f320161474801900d045719fc3f4415181f2041c0a8866d002608aa0a8c0f902a108ae7f58241201105462c982f3000e352c7f586f308d2400a07cc2810026054433680f9055e) (q (ReplayFast.packedGroup 6 0x2ab400780d3035e22fc4318003000e1d9c803838b10f23fd4817904513761c0414a87ab1e7106be0018767202d034e45b851f01a6003c03d8fd9116e147c00780d31fae22e420c923300f6001c1c588791faa3f747f4867706121bd42c781ee81a7003c90f9325246e000c00383d507ae00bc016846d036206bc06982a10446056c03980931e5d07be3be82d503de07b4237824d266110962e785f9084a16ac05887be925b15a426080da90bf17fc42f44f78a5e036a16dc92d09e613dc8d5403185b600c24afd051054641824add00112b3003c7724957852201d24aac5cf0bee036a0a5c14b12fe25e4039897c8ac73a7400890a6806300c42b189fb01ed254e29d83e086030c0413c494d8b4a036a4a5c5f70a9a18a42d84949856e0acc03a462f88aa18bc2b783c8905b011c00d82f8842f1bac2734199905a066410b494798ee41a24a2c01b07c524e6311867f1271250626083c4927f0bac984493d8b4e0532330c01d0ecd15c61ff86610ae2189a2a5c3ff0a9506160458185011924ee1da86eb1a9913be003882e86770cec7db90a509e2430219dc33b1f6213dc84f433b89e613bc7d54005800a0d9419d435b801600241ad47bd8f7a4d0a49cc48d04c920c6418807092673bec03d8f18925b401480584ef1ffd24a62b484b90a6e1ccc2ed80da8a93188c31885488ef3113406d43f38ef226943ad416d82da011c412848107e5249e29a89258a06036a37ec5850df9237e0318a0100c91a4e33f85b300020f844558436887f19bc368843f0d250276315809c9073120421b454b87ca0f8c41c88de86630f942a583e2810f181c0438330924702c42d2889e9243119c1f48ac7111120a63398828923b010443c43d181d60f4439f445b88b61cfa241c4930905246e67b800f1a8912de339847510510cae25b832a92331ed415b876a8e3b246438e8ed4923319dc3378eda922b07040d281bf0376068a293c15d0b2a19cc293418d80320632121c2431165242e2ca88e292130fac458c677062d20fe33a82568d5b091427d837103851a7e33a867d8612296a102c1d3056606f202ec011002601741028e790b7f084401f87f68a6708443e382f12581081600980111cf6004c0088e8b0612081462044bd881e02ac25e86ac828f19e40a342058cd6148c1028e788a4719ac27c445d855620fa06ace731cea030c72d405d80260044745805d24660e2c73c8675245d0176008801300ba088474281ff071639e445883091cf501760d181c5002600441c58e790cea035473b92e325c2088c114921f1cb606c402e845d094e39d45388e7a88bb256c00b8e89055639ca02ec295002600441c58e790cea4b8491b8e770cf219fc7428e8100ba110c3f18e7f1cea0a0473982a11cf50356008801317f6035473c8011002613e474586830cfa3a04742858f11c50356008801301aa19ac102c6770ce23a047428147995a117411081470922103c35640d597f6004c0088e771cf601ec1028e810766010406a800d1ce6005c72d82290022004c16483091d15081600880131cf60814742822102e60a8c744829504fe39cc3dd807b0de639d4291820b1cb5148e00b817712ee039429981048503221c2df8976840b004c0088e7b00f64b8431e88e3040a1a7c90f857b08da39d42918e7f050211d47398e5b117a221c17882230591148e39288fb1cb6148c739490780ea08640ec81a2920b0b041c7829291ff2fec47ccef9001e405247bc00f1e711fe623a87f9079123d6318933891e74b6492d892090ff04645b1887e91e3056c28a80ee91db14ec27388e789c604644e685f90b9a240406d436186720d82472c5f90962036a46fc5ff062112561ff853b0dd60f941f080030c4e125427344ed89da19123facbad01b5017602e87248def291437b8c228a5b1bac27284e30b3a14b406d432b80fe0caa1b6c747197d06ee0dd836c83f70acc15b821883f319f410987f503f607e40d387bb04c2226a46ec2a317211f263dd82310f911ec622a909e878f221422a87fc86e71ec42af84b1078d0da645982b506e61f0a09bc13706d204f246dc6c9115a1b121cec2a30739233600f83e29197232c85d853d23fd232e29d853f2155177e11e85df08a1231e0a6845708da264a0d5c1ab0791230e36681190f4e2f2a131c26310f50c6e19c831a915f00f401d818690cb214c4328fa4915b0dd43dc4821891219fc40e850309fe208406d80010a6a16ca31dc3650c751f2e2fd85aa84e309c43e54407880e04b22bcc5fd030d0bbe177857911150da61b4818891571754454c4b901b522863968af6913f1bac29b84e691370ce41b380748dcb008437281c28f9f00840df87cf034a068c1b6c36d0ea5062e024818a912f1b6c653488587e605ac0f4862e910313fc06d487fa5421d140a643db87b612cc20848798cfe21de22b817490eb20c45f44871836648846ea486f8556149406b47858a0e1e1223dc47b184521b63bf81ef0f4e088c0ac486b8aea12cc06d4865854a36fa42fc6010d89216677183eb1dc9215e18583071dc121563ba8ee31dca0fac77547758eea0fd61f883f5234d214e15082a31f7121462ff86010d99213e18383092241120e24180da8307060c0c3484d8cee49b23f7ca4b139a17e406d44958bf2173427f849501b607a45af457381ce03bc2b987ee9097) (ReplayFast.packedGroup 6 0xf8428a856b099e22ec2ce85dd9e063bf4336926e8b3b25c464288b7243e490425dc00f203911762e886c8832b042c244867f105a0ecc656817100821a244cc84370af606542d3805d08ba104c12587e90976003c7818eff0cea06b225dd01f1cfa405c7ec867515e1117602e810b091219fc1dc80411332169c2bd84370d1205c4416873107c214542b58667038a133c45b921f0496117400792df1fb1117696f8ebc849721e4798420780ba3a4c0078faa832b122433f8041133215ec344817104be32b40ef810b098a20b419983c10b5e0f842fd84330d9a1b1422c86e30446098c348824b07220d9c44e805d08ba19d425d8f4520ae429c2ce9069061a081c3908194897712ec7aa90ff21a63a9c29082ab004e265225dc30d097616b4290815d1f0911768fa91011f0e42a48a6852108b9167685484bb20ad144e3018be289871cd440f44bfa0d23a4c0e390a0831f122440e879d031e036c1f0852f08aa104a25dc5930cea0c3452089c111721e9c91986cd0446048a137c65d04dd1166244867f086e173c344882d078216bc1f085fb0d9a1b1437186590d221d02227c4890cfe169c1dc87310fed059e0b392150cea465a0b3c66d0ce2466a085c10b02ce2fea219c5fb1271104e244867f073a12ec32d41e183c228c432a44038c4217dc20983e0873b122433f86c90d8a130c456416780820e74244867f05f2266421b85a302ce18c42ce852d0e62100c6568264880719fc45687b90d920e4c65688ce82cf12244cc85a30cfe10dc2d981f10976254c46d410b8912059c22c839d0216207440588210b3a00041fe85b313310e762448c950a2600044cc85a309a21a4a085c4890cfe042c311839d07c6254c000889b086d0e7631184890cfe12e425f84370d921b14979853b1159042e24482a90b3a042c1ce85b308064282085c489055219fc086905721520be441684e10f9a10cc3c085350a561704029842d089e429406d90a30f0617742ed8b3715b2042c62b45b38b46212a2cec4890cfe0f8c1f080010a5626644aa8436873b0fa424482a905f2168c2ce852d01b6429c2958a4b09c63a4c834908b0dd20e748524459891219fc43f8167091219fc22c863b0b660f8414e80010972427c4cc879d031e17ec132463b88b2059c244867f0a62427c40e879d1116099430083108a63007c381445982ce122434284590f620a7429887e482cf12246568166889f116422780da8a27122433f83e30b6614d4268863b0865059e28981669043208424483e30b66222c1e44513891219fc43f82f9091219fc28985b307c2000425c89990b461cc431d852d0cb7196c132489b8976236a289c5350a5608ba216c513085a0c3418490e8885b4c4486e4167891210b40b3488b8f3a063c3008938885b226c244867f0b9e10b42d388f9103a1e740c780db04ca0f84297865b915a1ee4364839314590b3e18482ce885b122444d85cf0cb610b4063867f105a0f0419985af07c218842fd86cd0d8a24e4371879d0cba43e48f683f71f020574063824b0d2245d41c88367061a222c2d6489b891219fc43fc041086d1ec63d890be90d70174780485f801e3c6a391c91311b21d1c4f387229047457c7b78229226d19560e38654901b3b3c73282291d751f96466829d0a8622a23e5c40301b5130e244867f10be17ec261479d87fe04b433f848910191d5e003807506c6064234fc1d103a601d2317c1d103a6255c0c8416d87fe1b020b5c04708aa18bc0b583c9114a05b428843df86da0f7c5124617825a1f941e243a7920a0e9c877858f0c2d03b60108a650abe292c35383b10dce1fa407686bd12921cec148875710d621043ce850b0e2910be0d181a503fe09f434f417f808e1ff406684910b9e221c217817f0b5d173601085cc8f2719cc41e475988da1d6222dc51508b51d6611188868e3f14744eb46418812208c08c44eb8cea26fa254c67505461e4a22ec15d08b9121e28e84a8885f005c04943a585ca226a10ac215007e1c7a18fc0430125075e0eb87590cc6190431f83a50409094633c831e839311b427540ed993a0944525407781da04d409f85d30f95013e001800708ae4a8418e81c9009e24041fd848b090e01dc06d41c980060724217887e92cf0aac1d142d7800e4a8418e817105ae15bc4b2c48f01b50be6001800705f120ee41d80d692c70ff429583e492c30c342cb495fa5122e424a2c4570ff9192e1fe864a920b24148e78595238524162c88593239517262e480ad01624302472c6750cee47a2455c00f1de9160e33b81330fae160a43cc00f1ccd1b0e36189ba90b3003c768484b8b3a036a3fbc52f07c1028e1f881c711b2028a3f7c001000e03aa06ec36f01b9049e2e981268daf0aec36b45cd8b9a24043df430186121e0c18040df8ce2037a16dc6ef05b5146e28d895e8d27122434947db85ba2412156c67305590fd61fa8858808b006c022451b818e146a3ecc6730fb50b5616a81a68f7f00843f7422b876608aa218c5f908611e562ba87d88e031b9c3ca46f5815a212a119c01904651bc62fc87be8d83125c4a246af8b9e239231dc56f1155083e340820e88df1d54373870f068a1b021d5c73f0c021cf216fc4c10de10b561e483ab0d5d0936001800703df114411e87f70d0206fc16f863b03f906be33a8d7681a701ec45b92370a3e))) (q (ReplayFast.packedGroup 6 0x1a8c7be45719eee0aac4af4267834a099c0d3451385464b84355921f20f2113c74788dd210112c615580c703522d5c4038b911019026610981650132152c28981a285a3353c8b4422d864a0b4411643d98cee19cc8be42e18ce646920c1c7d725ad05ee15483d9003e02bc29e896302f6060c17087df020911ae33786732191042e31486210a56042a227c5710c4e11ac37085da87c3113c1f0446b8ae21b8441d43e188d612e425883e08edb3c0c007901e88071db420148bf8cee19cc89a48b78cee45a212ac595140a0c2c4519263125e095217dc6770ce645ba11ec16f05f5062e33b8ee082df0084109823d08a2062c0b748a985f6192244ec861108e0c244d5489388da2812448c00f1fd91c463738710839f00840e7424b80ba092a2edc4ff124d02d62ed80b4911b1bac476456f8b5215ba1eec3b107b9136e1da84da88a7114c1e4488b876a224a3c7c6730f1d0e9613083a490db19d443648818722246241dd2ef170e124c22c86268e470a9428b461f9fc2003c76245a7801e411225fc00f202d05ee00f853d12c612fc2d3860702f5141605885048bb3036c058859f09c2176409b45058b3e14120bdcb8f02f5132e01e80b10c3e05542cf813685fb1c8c97040bd8a4202f44ee84cb01760bf2242c48516c50a66448923717ba20ea0c2c299030901161d8804490ff39ec43cc0111ffd21d68e1908f0a5a46da425c6770ee716443b9465188da194241cd023010a4052116ca15045920b68dc80af2119151647588cb216615149034237846e01d2410c00f2005202e96c8aac900f459c8498b5d23a51fde3378772863719bc18d41e983d20c7232ac3f10ca90b1631e929525b2147416247df8722061a3cbc2690f2e02aa371c00f1d9d0b5e45f889505971b8c165420f88ae083c16b47dd8a3e25423e6c30909fa1f2e52492348f63003c75b47af803228423cec9d30c790be617c83448d67003c75145dfa0c2416c512905e84df008436086b304de234220bc829082e334217dc0210bbe1a0417d8451047a157c13786410d8d177e34085de8f03446c3a3911e8ee71dcc9494779801e3ef212dc58f04b61dce274925f07911db61a2853b0dd603d427184ff19421da62fd82e2880714ec37580f50852138c2018ca08ccb096c2748626855b0ab4542825a88d3071423445718cca4a342b88b888e8b0fc41b64345868a0ee218dc44317dd053e00f853d029e02bc473416f82de0c6c0d347418fb6069239ac0e50fbe03aa316c6790c591cc61f8887486e70dcc1e24721a52a24821bbc94900ea0ddc64e441788da105a381c29b0f0610f461647018a3e0a844ee427384e60794371cadb17d11abe00f854a83e310d45c98b810e0217ec0f844ed83aa13b40eb877288170754331840b0c6d06c691b921f07aa25cc0d843b98f0a10d45c089630d5e04621a2c53b0a6a14ac28383b9068a036a362c0210ecd1a4e755800f1f8d032637580c88a5b14f447545018a0214b20f0c46d03c11a46337926e8d1314f405784e08d0b0a8c7c2466985460a8485d46678c42041219ec33d027d19760078fb889d70c24275463b8c924b8230ec2a30d5518162fe85b08c0741f425490bc8bab0c1c3b641838306039a1a4c6eb09ca0d2410b45798c0a130a097c36f025e15e2145c5d50c060a2c871460386120c1c88e45d5a2d2475c18690f08b9b1a7c0d240ff8fba03fa171c73b05c61d0a2d3c53d015e007c27b42e1820a03fc17085308b430d0c034459d8a124a82296c6eb0a5a168c27245758082237a2b7c0b1138a1da22b5c30b04f1120624089648aa30f141e487670ade10422a0c01b0076024a201c623080514c605792c286030a0c180452f8c7e1b2227bc80701dd135e8e58783238d12fe058844f09720f0c1fe894d09c112262fe889e88bb02bc00b857288b31754440444f8b9e1754270419589fe16ca05ac0b5032a1e8a200c40122c219a486f4401889e100418691c0889f43ac184910c886b141c37484de8827139c27086e9066d103e0d387bb184110061858307230d0ffe2b3892487bb0104027800d07ba0c720e5c1cb06390f0602781f2845f100402385b3045e10d21dcc6e90e12176c5c0439d971a036a1a3c45f07890c465d68310868b0fec096433f8a8213da17cc3ff17250996229877884bf0c34091925d0d39083e0238838832b0d140d3418f8dfa2b6c1b6410b939a1f2c1f240c981ea14ec2e684e2804f14c402e84890cfe05c401340a58e8a067a013c0a502161314244867f004e32b4166825f008209942a88998804f01041c5819509123b4405290dd105a3d9483c815d0216131433f899907821164199839d22f6103c29080271315029633f810b032a122402589990b4e168421b818f0af61a2465680a52152428c83c866d041e0324398888d07c1032683484bf145a1172052c2f9091219fc1dc8c95059a32b40858195009626642d385a1086e063c344882d089e099420980c90a5e0f841f48575195a0b3433f82650f6a012c4cc857b086e13142b584cd014a449419f87ae814b32b433f804b133215ec1d980a50c3a003c3f48efe814b407c7f690190cda02947ff433f867e083c1a386e70e2e135c03a456b916e22ec90f88d90bba321400781e1202d113e08584890cfe0ee4656804b1332168421b85a7031e15ec3448731089e) (q (ReplayFast.packedGroup 6 0x175401382a5184621342b8408b849e015447585350a2a009c3608497068a006c1d886e91a9a192426d82f900861414496808d0116088c0ad8849107a4b2c3eb81b3054606bc86642f9868a093c01383b10dd2353432484db05f2015426283cb0c9e49bc931865d0a8a429c86690611216431a32ec2a3173e26ec831464f804e19242ef4641a4ca13f418391208bbf0a8493284fd060e10b40088eb689b70be402a801b050a251c41d85d5173511ee221878e86ab0a8c93e83070bbd0bf6013907320da41ac838867705f9093e02a801b050a093a146c2a108f6294c93c424f80aa23ac28a8027068a093c1aa84db20fa42148439081051a0a8c51244db868a009c02a88eb0a2a093c1aa801b07620a8426d90e5234a1a348c844db92361454035822d0cd6136c91e4355a25244c4832912d226622fc1ab424f80aa246c4758515004e01ac1d886e91a9a1924320824f20a6421c3829088849f0a8411690e5234a145c8d0422d854249f451189030c7a2fac97087c11006487c06c81b306aa093c1164641a26a419486791330e4644ba301c17303fe21c22cdce8f001e3e9a29ec00f1db1121621e878e889f1de475044039d720ea60078fd4868b015400d84970f5609bc123864102b10b3e767800f1fd509760098ffa847b34b402a417b8036121208cc7cb24c902667c380111ce10156013809900aa05ec7ca81190a7905ee04c80551ee61c6429e817b1e920a941678f69047a3d6c12e870a859f026402a8f730a7a05ec7a482a5059d09762cd825c8133015429e817b0752423c1d4853d02f6015404c8119217502661d4853d02f6015438c8345089e42d4301906b05460be404c840312be3a52301c53d0e3208f6227823c868b0ea429e817b00aa41f485e86030cea41ac36287cf06e60d1485a81c507d20db485c43a980aa14f408c832b071601541a3853d05f201541d485d98c5a19222bbc00f206d0ea615283a88ae344a427e9154875349945f583a9061215722b1c00f1dcd15767f88283231d14f602a853b80ba14c677b8513801e404a25dc6eb0fa5125634c9030880742f433690b687c3088c36143b980ba479a1d4d2110d2e40da1a3c8211dcd0cae78a800f20690b8e33a8872859f13f47cb42c38cea1f3215fc3fb068d09562ca8960829f0624327838f00f1032625d8f0080e719bc33b917880ab105403981190496105403981190dd6053c29d82070eda1f7c33980c901ea1b8412a82a108da015415440f580ba3a9c0078fc281931bac0a78207016203d40648263059e0aa2131c05d11223b4207ac0b101ea00f429d8415033208441f080670ff6049c0fa82630656254a154c05d190d0466375853b076212541dc82a90806000c32581190c8a1af417142a98a761bac0a780b1111a03d427180010b3e169427f85d907f6120c4a9416f93da07fc0b9407382de10540bd824b02de10540bd83b102de007c057800d0a7a01cc362855f108224042bb83a90d1204bc0734073876205bc00f80af001a0b0c47d803f0a2610b403990e91046457c8da82a9102501ce1ec8531057e45ec8be82a300e514c688090ff09524372289c3b102de007c057800d058600fc47d80110a263a9417d8ef3101a203c76745138022144c42b85310cee0afa298cedf0d523b82289ceb71d6a12a4751446b92062ddc5f542c3876205bc00f80af001a30643b6867311f600fc235801121a60b0c892446b8ce63a8475c82c397b2496c1548a04857f08a41839279052a14c40ad86fb055311b4154416f82de0afc72e800f1e4d0afe235816f05860afc22785131ef615c47324513857e1c2a161c46b171a232c16143f39cca003c79742c388d618b4227816f058639847b08f5f1eb23d7400782a50a2e0fca235c16f04950e567b780111cc905be0b783951d22003c7d440738b2a49c493c855d10c201cc92d8a04872b05bc32e8395076e18b423582f90416144c1c590868a270a8c3518512872b158c15186a302e60a340ff839511cf41e40088e8e8cbb05bc103844f05f2239c32e8e9c91cf18b4235886b0f9e0dcc0e283e9189e0db474d800f1f6d21ae746800f1f4912c6151817282df05bc25886ab9de6003c80744b182de21ac355844f0962082c1c5916c896319cc155879312064b2c0e283f709611aae0b786ab10f346cc0088ef08d5721ac339816f055621e4355838b1d9d21e6007887890d719cc0b787df089e0be443588cd11a21f3c1b981c507d20db4777800f2015234675d800f1fad2336778800f201921ae775800f200d1f7e02e83df9dc6003c7ff416f82de105413f82a10d461924385416f8fbe21ac22788a90f9e0d140e2816f07be3c94007904e87bf23340078f1f07be3c8a466d04507be4132454d2fb1d9905be20a8677115205bc7fe800f1dc121ae3ef8b8d089e21ac465c02106e6258c1fd80db0a6a1a92435c2c310d63b2c0078fe690d719cc15286e107e6003c75084a70f0a1a5c76443f39f7a2e3431684a70f0a3f847f1879f07e63f943c187471855113e2a58785089d1f7e3ef876d80ba1db241dd14b00263f9a3efc7df100f21ac007801120391f7e15286e1100e017475e87df1d4d201e00780111fb23f0c3efc021094d097e2ca825e8dc3057418585950ab90f7e15283de82f714f400f86a502f51a8e1088172857f105433982bf04ba) (ReplayFast.packedGroup 6 0x6ae02281aa8557352424a420f8c560aaa05ec2a5017905c610781708087010c27b43e58a06114a188c31107c90fbe340888a8607143c92d87830cea0dfc93584210eee0c0c22284730f7903ce1f784f50a321d340798564862719cc234421586260852346c47517cd1a263a38c15018a1be232ec0b10049193e283846e8217149408588308c9b18f4292880a8c8319cc3ee46399cc6003c796460d9da6180e0078fee889b39ac17cc00f1e6d0b8617c82e1232110ce33f8999086e10cc226865a8317180c339818a8c073c5c33a8ed48bff17f40c445df8a4a1fcc611446988ea11a2132c48d04c9176e2ed86750ce247ca2edd1790cda45f22ead0030cee3faa2e5c51f0a3a42ea0d9c1b3231219c4902407380e645cc33891e48b6716cc33788b68b671a848e342d185a245bc33691688b4b3d940088e628b3311d43ce809b17cd15e61f891e286b3469433691a085a319d433891d684d31e5c1ac826884730b4411c457180de0aec39a427b902e498c13d456f8a0e4a821f0c83900f640420e5c4570b5215bc5c681cb029909ee45d830b0b26290413d83e1022907a600e859882e3001c0b8845703d210e2100c2011fd9154e39590188a8b1b1c2bc86c88a8301144ad44ab82d20e7206ec0dd0955029e05384488a7f408c0078f068a6b16443fb452d8cee19c490642ff85fe164454442fb8a3e18f449592d905f50f9e786800f20590c3e2ca878f087a050217dc4e9061e04b20a0c007061a04cc0a081128257243c1f3813281bb006412387ab019a124433f87e10256193406e40d985f6036216cc2d9234d036606c91628a57003c7694511801e3c72286c3f1162114162a983a28a0314941d144f7803231ba26dc62b0c621442269c2910e290f4605783d0854f0a9c1e4446f94c21ccc23787a2891f141c5c08ac1058d117629f844102ee11721f1c6eb0162009427f83e3042e16941ce848b88be20da1f1c53707c620aa023c3b5015e011a242c6210bfe181c27b447b8b1e1fda0cdc8a30182066a234c7d909d21fe222ac6290c4216aa20bc4d30e7d10161d98047808e48fa1f1c40507fd0f46375801d057614fc1e843e1852a23c21efc4e90601094e129814c873f13cc3b24355863a4a841f488008693123c49e416b800e05ac442434588aa2e020f0c3f103c1072631e92950a3e219c0e484ce859b19fc02082cd069214042d941e183c20f4a17ec4e925410b4694a8416855700f4232839e851b20945304285a5c630a43ff422f89e608ba138c70b2151093e1508602847b0c249304239908e21841f081ae845f0a0c37e422d908e048a0b7c2a102dd080e11c88b2810b01140428724836719dc337919682b3218c10140558612172a022c0550a5a015435c804482170fa40854151801e40ba0a2c0270c19042e41e92cb055649042348a228117004c8d4404580aa0114045408d9d82003c7ee408b80aa022c085808d02da21e2046c10b01160154046816d21160044748408d8216022c046805502da0f7c31c808b0216051402a816d07be054402a88eb0a2a125c1558793100a4b2c5ab822317f215020a2c3450116042c02a816d1831042e02a808b02da201c045808d00aa05b40858159092e23ac29a814511ce192400d828524fa0616184830720c50566085805511d614d4045816d092e02340a2864902b2015400d82850bbd0566046864900aa23ac28a806b123608b2085c055011605b41a2883b00aa022c0b683450216251a0a2c145115a225a085c08b00aa23ac28a808d068a0a94085815922aa3b044dd885b264a0e8c7ee415980aa05b400d8497050a19dc15285d518462444430885d0446496c0a2815900223b34750847b1d8d0566869914d228e1654040878e821701540b68262811b015400d810b091612941f18535045d022e02a801b0116023483b82852136131402a83cb004e21d433b849720aa06cc845830d0b2a48d447189ff0446056484a408d80aa006c142808c81b319dc33a91ca811b022c0138055092e02340d980d921ea46cc8e491db0cee0c342ca926f107a238c49787d710da475206cc34500aa125c013808b011a06cc11e8185239619d406c4185868a015424b8027011602340d9823d0cee036615588eb0a2a125c00d818524de20f433c8bdd122e4b2c06c872716ae056c3d38223011e1b2c13884b4847b44dc868913b228219dc937883d061a165449787d711c621b489f4185855649bc41e891725961434461408d811601544758515004e0d141d8912322ce45b48b190db055645bc0d982fb0b2a457c51288e305a245aa045c24f011602340c2823d00aa23ac28a8027092e13141e5828d0a8a433483090cb0cee0c2c2ca82e30b2e27fc11190c702b31e9c0ac428d85460a3427e90bc851b19dc1aa418580aa006c142824f004e061414682f98cee19d4909428d830a02341508641049d0616046824f00aa23ac28a8027092e06143358677051a0c1c3494185849e0234045805511d614540c241b380aa23ac29a852b00362eb41ce4185854249f427e8a23060e1e02046c05500360a14045824f00aa23ac28a86c107d2009c24b83450baa0234828906b20e241d42ca859705fa19e4837408d804e015447585350a56006c04690d722ba454c33a8185175a22742ed925b090a0f220c2c6c1092e006c01d8184811b))))) (q (q (q (ReplayFast.packedGroup 6 0xdfe76b87731d45099e00782671dad0c8e00780310e3a1c2c747430386060c8c31686490062003c770825b1dad0c8e3f8862d0c9200c4937883d0e16498c96590852112420c6018283210e0bdc2b586eb09d21974829430380621b8a0bbc177015a005c9709237050225dc07282230ada4b8c08281c510850b960578285802e48f2018c285006214ea142c62d0c920a1401887ca850b00c41428649075e29c434980c30e160b8e7d7800f1d290a160188346838f03d42c6824a8063071c0188284858f003c00882979f863eac47d9010850b03cc184876c806300c40e3820b01e60c2411282759ce2003c79f42279d2e23ec75642258cee29c4385820b075e03cc1848761001e3f4c104c0c31f750786105839483bb18b43ef41c78fbe00c433b8133200a060612d900e8267003c08bcee904b63bca085c6411f51028e2c08f28813f39fc008901080733eac7e180c31e6100c6018806d01220b940d483a10c4a0772018c3b50cee00e404f80a300621c2c538820b01aa03dc008901e81ef0c2407940318146131433b81a90e1629c4105926f0dc2498c49780f706120b8c93e92610702089411381ff081e069c0d187bb04fa0e84149827503ba0c8c1a18169091604142558031052e0602018c5e1137a00c41048ad7152a12243ae40f79e7e1fc47dd40f38cee3102051c0a301e5027e01c80450cee027c80390092002403c805887f0d2219ec49787f11f52042c80683e31f8201641bf409f8fbe01144ac8039001e082c33b8eed1de63bbc7328eeb0d221fc441e88e91d221f5c0858ef107c63a943f18c2f026500e602283b50cee027c01c887f04161c2c538883d0c7a230496592d911aa035446e8b9100220a5480881e1203900e602283b5098a19dc142870b14e203dc10582c700721c843f88fac807318f496c83f10a1a00e42f583d281ef125c2c24039918223541f881c70cae1954286874d107a4b2c3f3926f24c61c2c2358c03052e14a446488691022045c07b8038858f396c3f88e72850b19dc8049001201e39ec805850f070e257c33692d9107a235414a900d2596078204fc09f0fbe03ce33b820b0e1629c4235805d040e092c00780f505461174780409f813e028e33b820b001e1c2c937926301460c243c49260814739c43f88e9e813f191c022867701e6027c38c926f25c223a405184731dda1a2477940f3808a256204fc647171a1e7c33b800f1dda3bcc7788eef19fa33fc3c1926f050a0e1c375863d25c224bc73292e925b21fc421f8e9101e60c0c2bd85890b2a15fc16389c911a63a9427484ff13de02c41c4809f0df602ec1ce80a91301144e02e85129003018c3ffc2df07891f662c8811485db003c38e42678fb216447514097834e069413382ed012d1b6601386d88ff7004c8b847f58cea19c482547b788562294153c2a707890e3605b838c8b5f19fc06687fd092209242e786cd0f6e16ba3f9d09f080a3e023f0c7251e6d1f660d68edc8f971f2c621800f1e691f4e782800f20411f360078f0a846f0ebc600877305f608dc79647cb988639a23e4d18f23260bdc8c647bd801e40ca344c7830d111bee37d889e8af315e477b42418cea0902040d22f061a165404087e28f4b01744559010814f00ec10c80a700e91e5e0078f168933092424c87b70d950e263c183890d211e4e12d90048f233004796478184b63ff23bcc17303fe2c92062c1af0b1e03142664777816220ba3b0c3af1e3a3a7c78b8e7101862f7c75b47458cea2272396c76508211c8679984eb205519ee1058f2e8cdb071c3a2458584163cea24bcfb701863f3a188c66d0b0a0e7a11bc7611f4d01568f8805523e505ee8f691eb00aa405200dc3b10fd21b9c00d816d02f619ec285868706220f2413580b5092e23ac38784d313721cb411b468788c6142c1e442378d96092411b42a19f3a030c8624111816a044438742998542147c14c87210d0d1da633f888a8ecb18842b485b108691d860618fbe8de73f0437990028e673fcc395c00f1dad1c9e33f823086ff16541bf472387b223948b94705860e3ada381c2e1028e486a118c3b51ae107f68da91af0b2e46c2024c049046207f237dc6210bee1da2370ca710f211b6e0ac8f848d8b051c2ed44f79dc219b476d449d980a464211ec67704790efe2c7830904f24a5c430925b077e13da20cc6750f4906be2c7830904f2296c430885d24b648cc20c84f7084206bc3be849d044a4cc2312c2210c4a0242361c30d0b2a2312312c6790db618921ddd1630e1641f218bc47511320eec18b46c1804e46a235ec591023e2f6235cca711d4d1a8e10c81a28d370a84351468598861a14235415982b2121a127c229049d15c634d91850cde45fa0d9c571036609cc29646a98cde2c72350c91d0b65192e7c782731f2915c62b2866f036609cc8d04565a31209cc8c845038a0619bc33992028a33192c35387f48a0747ec336920082f719ec00d864b02f6036a27bc58f141913d692d9295141a2a143e84259861205ba0f0c1c707e22ab40f082590cad125628e8a4288e746f48e891d901463bba234d2e111b2487c91b918b22fe3b540e3895f07e22ab40f08657052a096628a863f04b10c5605b8760841b06940d1827d03fe1c0a0fec7c903fa083418a807488a7088c95e4285845219c41424445803a15c2198c0450661) (ReplayFast.packedGroup 6 0x310c38580cf04463e543cd90bb110e1a4a00dc073012e007c00d800f1daa3c5c2758e68818b158c04bc097033204cc04b862d00e6003c009818b022d025e1c58097018a01cc324801302c6003c08bc0451da23be4781811709d623ec7338ea70d7a1c920b1c00f02da1abc02281630cca3a7c770824f1ce1058e76b8f1d04b23a5a099c7df00e6031400780451dd2199477940c5818a01cc00f81a902660664316809100da088447d87bb05222f8c1c980a70fbe003c0c581c704c504ce06281990c5a099c3ef40c5812e01cc007801f0352031409980c711f600fc0d981630026076c35c8ed083b749bc45d922f254e0bfc12d8eb683673b6c07c8eb082c7011411380cf1dad04ce062804502661c2c74780f71d3d04ce00f81a904221e641fb869b007e3a7c5f1826d1d2e163c92f8148818b19bc3398f20807f084401f879907ee0a445f1826d0891025e0398045001e3bb433781330fbd022e316853a80e701cc316825680e70314039800f1e0901ce1c58097055e022c03980c5231246442b281e509e245ca039c0c5012e0abc045801f00e607640b18177854619242354163a41a481c29680cf08d64b8431e870b18861a4c0b182950cd248dc94a8f95007a25dc140817d0a2a0d9c50b813e81170abc06280970c92127432482af180a031404b82af03e2007c41780b1015e1a4c183866909fa484c324927c80e7031404b838b00e646dc8ff857122fe187493e870b0c7a29c47c482f121564a543498383117a08dc319857b23ee26748ee40738716031404b808b03b601cc1c581db036615942358c4314e20a54334864b02ee1a4a0edc5b303b507c600991e683b747148e191c90a3a2c744fe91a881170e2c0454073802601cc60291e68117031404b801f0c920854970883d243e218c0458c03077106c60ed81f0812f007c37380c50362025c0ec87550f6a1cf439d8295057214548559201018a46dc1c5917f1376216c99283a31e0906c600f838b0dce025c0ec87550f6a1cf439d82950a2a06c431d4257818a14ea045c0c50115025e1c580c50c9211a400f838b0dce0abc32480c5003e06a404b827d001e095c78b42eb86122dc2157c0c50ac5076e29b84aa83b3076c10c86a3034e07644ab42a180263bd214bc01322ed03668cf82732329031606c8055055e0a5c06c862d0a06011c14b862d0a06036400f82a105d614ac3e683b70e8a4a5400780c51e0d0bae374882f1702141c05880b5025a1c3c20087150cbe09f40d181ff001e296c76942e584fe081a157c29701b21fec45580f7055d0a8614b801f042a18b43e6800f1e0e11ec784429781b2015414b403987ee00e40cc8b810a0e085405a931302590a6624586e70eaa1c44237827d09d220943e8871b07550a5e15080d90532003c0c582971dc2398c25b8ed6852f0a5c1058e6b04b639c214cc2a101b2003c009818b05ca3b4476b83af05323a3c061837e85cb062c11288ff1e0606bc062827d117602442ee42a181b20b94150801f03b61ba41da862d105e2e04283848b09561924057843d016a04b4269870f07d2241c3ca8695093209049658863001e107472e42e581b2007c10a82a184ce08dc14bc01307b2003c7338f030f1a3b42133c013001e045e1ec8f031d26096476840d992b20e2c08b87df04ce036409942678c5a007c24583af03b603643748b810a0e10f405a812d09a612ac38783e9120e1e5434a8499001e399208bc1170fbd026e23a8895114e23bc04d8420822f0364007811704a7007c10ac7851702141c5c684a708be1cb409640498d02076c10a80488483229c44a801f0dd2123a0d0c2a1223105ee01f817a832b0bac0d0417b8f321ecc31a40858cde011a02ac523008d007e00f821107ee103c27c81c50f8e19ac2e84047842249bc41e92632596114c29940398c7e13e2018c00f1dd9007e00f8031123a098a00fc031028e00c402a81950072011c00f8671004e409200fc2410e16310c0f980851e66007c7934085810a10147d640478072065402a8031008e1c2c538891d052d00e6018819500aa00e43fa83b30e1629c4621817a848301ec370417b8022035201cc19500aa00c401c80478ce2247480c4039808e0ecc38592e114e2310c91b817b0071011e3858a711886011c79881cb1e51011e05480471f5506560ca87de80ab004c02a4145828a09020fecc430e160b943f9417b8082115c18e817507d21edc129405584ce07f4018891d0bb61c2c621926f14e2498c0bd805505da3e1c1888f8285db0ecc066857b25262dcc061833a85cb1c2c53885ec815302a4950426783fa00c433f891d0462176c007846b05463c020fec013006207f40ca91af236246ac33881ad188615ec0668f6e83fb00c40ca91af0ce2310c7b780cd0af616a421681fc832b247401840a989fe072c1f28457090205340ca80a90ae908de1da82e4806300c4131862d006208dc8b1855d231e3fc4133918909e61f22133c5d9006208dc8b1918f1fe21574316869707760a8c8c8844109d21f2211bc031046e0114316830304ce0aac7f9870b0ee63e9c47d8fbe84cf18b41768031046e011419188fb04cd0c8e181862d06450c0e01882ce846f00c411b862d06060aac3c88fee860714ac3168649046e00c4600800f1cc508de018862d060635247f58fef0e1608dc7d387f11fe5)) (q (ReplayFast.packedGroup 6 0xfc01c80a7005500fe023803900360212015c017009a020c00d803f008e00ac01d805b23be47842548f7e80b7005c02081a9012e08a45c1867f0db500ae023801f002e00ac0ec80410cfe12443fe82490b5e1b340bc831f06d6023c001805b0269025e164830923ea18747c3403f802e01340a3803f0d4219c48d7403f808e006c01f808592b61f7c00f802b03b20e4c00b804108ae4a8418e859d0916142c13484e907d2036c055893d029211b40ff83d3111e48cc55a8f7b01423dd201fc01b003e00ac0ec838f002e02148d391b925421674245850b007e470427480db03fe04ac1a490ea8117003c7744085802e007c01581d9008219fc48e82491ffe46ac77191b302fe121c28e908b100a259a02ac04108ae0c7416f8064807f010422b92a10b3a122c28580670902209449e87a88057005c026803f00aa3fd414b801f002e013401f805522ce006c2b780d9230600ac1ee84a480ab015401f8017009a1b64045803f002e01340428055012e0cbc2304085810a19ac445801e812f005c02685e6810b20f443192e1243e0214601808b80aa005c00d804d007e0972042c03f002e01342f38055802e013402a8083923a1b1202ac01700aa247401f8017009a006c602917a80ab00fc00b804d123a457a01fc017028e0154042808b002e0ecc02a803f00364b84385883d14e2310c041408580aa005c0a38085012d0156023803f0036005c0268147013601543388167028a19d4197870280ab026c02a801b007e029e621846b05460044737409b802e013402080970cd621dc36240978036015401f8017123a1a12045c67100264102042c6710cea4862041d21f10c6300c0d04055802e009c01cc05d007e011c00b80cd0af6247402686c50072088c0bf803f002e006c38581fd214e257484e4047802e1da400f403f8fbe00ee48e80168073005c02683b3059210b418480c304e100ae020845725420c74027881d0a164d6c412893d04d1006e00f822b002f006c01580170c5a0174809402b802e0244015801b00720664316827d008a01741ec8047203e06bc80a403983ba005a015c0390056006c00b862d0332017402a4039876a005c6a7801e8057006c00b82210056007c0ec862d033240042ea8fff1cf60fb41288651028500ae00b809104fa06a431681990036007c015803904fe00ec02a80831fde00fc8154083810a19cc0414085a08a3ff44848f3e8107020c23a8d4320720efc7fa40839e5a0efc79b405587b202147f6403f877e408a01dc03b01220a3c148806d0c5a2f8c1c9826104da029c5398e7300223eaa01cc02b002e088401c893b0962005c0cc801b1ff60b846218f3c807308dc01580170c5a0b92015c01b002e01b40e2862d033240048038feb0baa3ffc80783eb00564014144882925c61bcc0f087591f5100ae00d8017033217547f5806d038a007c1da802b0106310c7d482371e5d00ae1ae900c802f005c29d801b002e400c02a801b002e40c480186991fe21c2c0678c431f5e175c3198f34802f006c00b8553002e00ac00d8039002e006c04f80170056006c01f808b008e00441c58e78811719bc04582870ea1022e3378085a02a022c80f403f8cde005c015801b076a00fc0238443002248bc38592a706363a2c3f180d4808f0e2c7f6403f8cde017400f86e9076a131480f830902de3eac2fa82851e62060c04d40398cde011c1d883cb040219bc385820b019e0b1c06a40178056006c00f8085007e122c0ec8017008a189c81d838b0a160aac7fb8117012d005e1c5801b010a409401f802b055600e400b403f810a00ac00d801f03520314085803f0d3623ec7da410b8056006c04280c5008a40ec1db82ab02163fda062c02b00aa006c04283b700560aac7fb80c50217022c82540c58036021400f82152075025e35781a910ca05b4332877904523cfa042c66f0056011c042802b0036025c3378781012e19bc1db8bdf0cde022c7e988fb0e163eea04bc0450cde3fcc10586e10fc10216337802b0036021401c838b0cde005c8118fef076e022c8154017802e09cc00f80971ff60a647fe409784e60edc1d7801f17be082c045904f1fa611bc38884e904fa1c041048f3e811706bc4a7823c802f007c0ec8ff304163cdc01d8249207e09643a28fb124b618cc00b817d0b86224c0494039803e00e400f882f015e006c015848b02d206c442980b102e607fc0458fef14563f12045c01f105e006c2458169036202bc015885302e607fc1ce850703b21fe4283812d17021ba405a81110e2a196413e84991e5a19f479f40858056094c042808b0036025c7f780f72055025e337825b1802006c7fe82251e7d022e00d8ff30416089479b40738ce6065a015c02b003621fa015c01b2012022c039801b201219bc800802b200a147404b838b1fd5025e80083af0cf6290c7e080c3201e1f747d4402b803e131441785070c2a04b473d83e90482020c402802b10dd01ce00d9009201a01cc045c045200a19bc0c040738036400400f86e7201e01cc2378755091607643278825200a0eac15c810a80e7006c00f900f201219bc10a87928037031402a8097011603140bb80970a76031403982bf012e007c00d862702da076428581172322484c2758f94822f1b9c3aa87b5067e1cea00dc64900e6025c062801b241a464478a920b15c2) (q (ReplayFast.packedGroup 6 0x5fa114d1bd237e08a48dd40d98512096406c8f0c8513096478a4287854a07aa03cc38f06de01e20c7d1ff23fa063c8fc421f8a3e071a0fec525043d066e12c808c812720d43314031802200c201fc0450f0a141c14783ef007e15bc5c0843d0126005c417812d033e02c42b48053053202347eb912321a20c343c785950336311a049cb81087a15bc01f8515051e1ba42838785008a005c417812d015e02c41f4856909720a64208808d1252024c14490d4812716540fe403f8a0e10d41e482870a0e0f2421a85cf0e9e02c45c98785008a1d9401f80170532023201fc74f01622e4c14785070dd20f2421a85cf0eca10f42bd83ef0f0a011401f81fd002e0a6404990ce83fb1e3c0fe88a28127283492d8744807f1d3c0588b930a0e0f2421a85cf0eca1e140228017007e0a64868403f851e0fbc3a780af0162141c1e4843d002e10d42e785b10bfa2e4c3b2857b084a13bc3c280450f1e228c45388170fae0a648919067007e0c34111869d0126044214bc01701190a3e417828f0a0e1e14022812d17020a5c14cc4b90ece104214bc507025a02c414b86290ec90a5e14786e90a0e1e141a283e5111604b45c084b90856137c2b480db0a6e02d43b38708851f005c4544289a1a2414428d8fbd0a0a3a82143c42b111507f618581fc850348dc083427f802e44e213ac45f1282018a0c5c16d04f101f618c807c826f18a431085ab026d046e92d92950236062a139d25b014502063eb813480230044040422f802208ba0c7c011031d09c6008926084db0044346426780221432130c01117bd0976008873084b7004416242598022300212bc0110f39094e008859884a300441a8424f802217c2124c0111061072600881c8848300443b9423d80222e6a08cc011023108a600886fc844f00445f7422580221c7a10fc01106ad086e0088866842b004423b4213802223ca105c01106d908260089234823f004408f420180222f620fec0110db907c6008870683db004453841eb80221a5a0f2c0110d1d07860088cba835b00440d641db80222faa0ecc01117cd04c60088130838f004449541b380221a520d8c01114f506be00889ec834300449374199802248ba0cbc01114510656008926883170044211418380221df20c0c0110efd05fe00881ec82fb00440f5417780224992039c58f16f201ca0b9cfe5001e3b220b7c01105f505b6008926c826b004441e40958022025203ec13d0bfe04d2004c3b5001600241d9807d0b56055409a414f80222c42076c011062d02e605c802101da1a9c0558a6d06a61ed412282b7029e0de205cc02103221d9c0d2838f07220e4c15b837711fa228405c4169802219320b3c84119020cc20b2c4a1102a157a052c0a50f7d058e0088c7282b3004430541458f4206743584105875a041209dc0110ca504ce316824a821b1bb428c846305aa087c10d894900f20d4c3da824506f1041e00892e081b3004458e40c580222302051c0110c79026608380a301b2031404c813301ee1692083c3950147041c05183f2820f041c20a8f53022205ec08640a3827602c441780c502f6028c07b8274827704ec0628777022104ee0228f711f1a04cc07b8f6682671bbc0bd40a381463db42d2863f004a3cb4274828305ed028e05180d90189028e13a86390022028c184926901e63cd2086c1071ea21a4c07b8f5681470044083810d1116031409981cb01463d42099c05d00223d9418492691e6104360088f571ce204340e5846d12de3e1a083c10707e60444062813b0022041c1f98145026619fc088926f24c60314185856b0b2e09f42bd8439087a250c14d41338022050c1f98f970616041c0888132828b004400083f30286005c5e280411f2e0c2c08c92650b0e3da20a1c1431efa005c5e280110b7e02047b14143820e050c2ca830b0222165c0624143820e04ec08880c48277005c5e28f3f002249a434b82f1060e0a5409d8f6c826703149348f3481b3044405880d88223005c5e286e9008a036400380030ece092c2838b81025a12e42088629016e1d941e3811082071494152850481b320bc12540c59e76003c7364097854a2432041c9fd0023025c00880d90206031420a80830c5a1c8a095c3070616464a08bc3ed07e243ea085c3070799040e041821302ca1e1c0d3810306c2114206cc0d901df005c15440c581b20314289809681cb199c0c340d98c5a020a06ac0e501de317c1738194819f0074532823f00ea0ac411f869f038103367b79305235103160a380838a46020a053c91d2249020e05380970022020a061c24517ca1ab2055ca6d0c5e1a8a053c5230c91026e0e98a6d040a1d040de40978a46025c27b86750ab5025e0a3818a811f1c9c7f3408594da086c0d181a705221a7a02dc68714da19e41b98021175a0ff453280db0d4a2144122821b0e1a01d2023c54719a100fe8a091230246434201dc7450b1e13d201cc0171fbd00ae3758c90803f163c781401b801e3c0a00bc017004e007c00b804d0082051c1d9802b003619ac16880470072059c0ac8763230d00e633587e906b1006e01d8c05002e0134015801b04ba00ec00b80470036247401c403b8056007c00b804d008e3fac8b091650076457c2788643045645b201cc017009a00ac020917522e245ec33f81588057005c0158039028e004c3fa40398036) (ReplayFast.packedGroup 6 0xc3b38033016200c400787df171a184c803803f2016014c807862d070e0c34804879f11aa235c1388011041a07fc53e90031826115c0804031806602c47528e7b0fbe00fc7778ef30c5a0e1c18680311dda235c1388ee7009a08340ff8054801701144ad804500163f6c070824d1fdd038602280b103da3f1201cd10b050e4422005c00b03da02c4022800f1d51002e0228013007209348a1803f02e60a0c022800b018212ec8a74039808a14aa019c0330072005c3c54039806600e2060c251008d00ce1268032815b000c48a4033818200cc007900511fe02b4090902d01ee40fa019c8ff03523ba40198e82818323fc0d4916500663fca056c8ff015a02be001851900b609bc02380c7041e02ca056c0ad10be40f2056c24d0e66011c5fa82a5015a003c27e903e815b05b40238bf5054a26ec78e4079833a07040dd81be8067011c005807900660a54056915b08e21fb4115808d01ee44aa056c00303860914055403380f2000c00380ad0ece299453680af018203840b5822b0cfe1d7c356803300e9038627e9208818302b405780f70a2102be126872a815b02bc27e915a80f302b403c8176815b01e4056819502e502b614a80ac80f301e414a80ad22b60c24057c38b225502b60018a650f5607040e180a783a609143ab407983d605cc126921706124662026c0a91dcd011e00b804701f202bc026878b0be50186027808c809b018400b838b008e01ec8928079009a02342c887f70c5a44ba04ecc130d8d01360238017009a018403d80a680ff1a0c0b84079802e011c030838b02510186030801700f6011c07c80ad00f22474869407983da005c02380f9015a02bc14c90d122820bf42c984cd1172079c919845702810186023801700c2023402380f9015a005c86880af10960a62030c017008e0234023801700c203e4056844e80df211c430828e80c3005c03d8047060e1644100826103e220647ec860f0999011e07c80470f9e07440e980ad047e038c3ab404780c2093402380f9015e16dc41681ed230101860308047024603e405780030ece0484067823f14ca0e643b880ab03221d5c0e2827d13a201fc0c74061824603e4001800706e61f3c5d683fd0e6e074c0e88079024603e4121806100dd01fe120809c80c30644001800706e61f3c3a983fd0d3e0d0c033806108ca01fc3f2406f81f206440558123000e01bc06087cf193a1a7c0ce80e106860a7403384650c110306023812301f202bc00187670242027412091ff23f246dc810822f23f9027602380f900061d9c05682f3220e43ac1be822f221101e63ab82b500f203a42a180db013a2982045cf0b010b003c815404781f202bc09183cb0242048c07c80af010a011c04580c103ea164412687f70c5a468a060c24d2325022e07c80af01160f9c12680470b26022c04280f91fe206b411f80ab231d022e04280f9015e022c1268732811709340238595010a048c07c808b0182003c31687f71fed03063fb89d1062604cc76d408b808e165404281230626022c76788571dbe398c28e89910f55022e02380850246003c31685351fed011e04280f9015a1a4c07c80ad015e022c0918047055a3ab2023c0030ece011c007847c808f03e405680af0116048c001800707e207bc8708313008e3d4428e89d1021d022e12690e6810b03e4056808b010a1ec47e94085810a03e405680af01161a4c091803b04063ab2042c0f9015a02bc04586930286048c1d390f70b8a12bc0e681ad06261fdc2dd8f530b7a0634042408b81821aac06080f9015e022c0608143024603e40828ef11dce01bc55482230459041607c80af015a03041d38123001e400c31687f7201103060a180f902460c1c0bd874503e2058c40c81d30422098420c8593020a044c0609034842303e4057812302f6080c07b8f0c8407003c07b85e282f702bc0bd81f58a2240fa0bdc2610f2e40da0a1c14303da050c0bd91cb044a18620bdc123092a03e405781ed0117022c30a4143824618b407c80ad0d2602bc09181430b7a444401d911c828703e40568693015e050c87780f72229050e07c80ad0d261aa4091c7df024603e4056813501ea0434131412381f2048c10180aa8247001c10887990f6605ec149823b067207d2086c7d710c6065a082c06f0576088c0828d3d024504162c98a410302045428a87a702b6041407440f9840e09d4086829f098a00fc07c8143211e41dc2e2861b04aa426a0a1c017053e02c401f8045098a04343168275057e419483e85ef1f4e41ec829819503d6096418582950f56050a15fc29f016200fc26281ed0b92170c0c2819481f30a7c262810d0c5a09d485b90950b8e03e4841429f8c5a09d414f810d04ea0afc83f82c521650afe0868275057e41f425190bc858b03dc86142bf855a0ae674f800f1f750a7e8479095212211ec84d414382863e82086c017049a21aa052c37307f60ff445280a480b7000c0058d4d122a074c532804500b6043213ac20702eb19fc0b840338cfe05d40198291016a10cc38b848d1049042e08581948243000c0038457063a154413a829f096604840a642af80060b0a155c017190d046e08d8ebd00763b3208dc07b07621554750859102360802151c6210822185a14dc16f1d210a6689e807b226d032606482990c22406a14cc22f03ca3eaa147c279129e)))) (q (q (ReplayFast.packedGroup 6 0x153a027c00301d5013600184e2808f000c270403380061392018c00309cd007e00180e6801b000c006401b800604fa008c0030279002e0e98092800f07cc001c007002e0aa400b80070022002c00f800302ea023400d811b00764bea00dc017000e0e2c2014007803e006c02780068037006c12680310656011c063800b098a001c00f8003003600cc1af8c9d06ca0dbc05280b302720a54008806109d20f2402f807f034d00c6023800b0022014405e801f000e0dcc1fe83fb0006011c063801b00660d7c64e836506de029400584c5016604e40aa80db0bc2014401880110c5a3fdc01d904a806300c4023800b0a42007c003837307d2000c063801b00660d7c1a78c9d052a02b40e280110fee04c402681db034204ec2be87c10e921d2c1928bdd0da61b44068888280a3002c003801b002201440078ffb0076413a028c00b000e006c0088edf00763c92003c011000e002c00d801f0066327414a84c5015a074c0b28003008e031c1af838f02ce18a4480805100fe016e04887a30e2d014600d800b0062004403d8047018e0322019c033003e09bc05681d1014d00ce02380c7003e001c00584c500b6000c00d81670c62238404386bb0c5202b404183a503a602cc0198051028a109409c4033815a020c148803280b7016c00f4083815a2bf4019c2450d3d006e019801f000e020c17a801b0dce007c0038047018e02e2041c01b003e02b40e8829112921a7c037c2451939006e019800b00f601bc3088083006601bc0058011050601ec41f801a8107002c019806f049a01ec42c406f8066002c126801f00f6009c7f69013203e163c03740338066007a018c007010602140188f0e810b020c003803102a1020e04280950106001c126800f1fe902560418007049a3b62042c0070016004403d80851df600ec78f40858016001c03d84bf00160044003803b0b4d020e00b80070c3d00c6013801f802e007c018808322a2007c00b800b00f6450c008803b123a0232041c01f01063c2c041801f0109020e00584c50062007c0088083001e0f84005801f002200ec810800b098a0482041c00b098a007c008807b1dea00ec0908f04809b004411e80468063007c026824d00623b4a026c017003e0e2c89340318c06007e018801e809313cc180401f8016011c28f800700f6007c02480d3009a47bc2c59016809b011c005851f04cd0126005807b1dfe071c2798e7c803f004400580470436147c0519295099e17940e385b925b2119c2ac849f10061bbc03d801f00922ab46818d071e0211e415280c1017e035a00fc00b008e028c96c8467003e0fc4024401f8016011c28f80a3252a133c373800b00f60cb400f8ef68093002c26280071266001c005807b097d001e00180830a96005c02680951d7e002c2628083002e0134003808d02d602540248173015e00440238e771d8e162c15e839e800f011c005851f012a013400b804902e602bc0088cd1116a235c0038e77073e3b1a003c095015e020c00b804d00160044003803b03f23ae204ac0af0016011c04a80d3012d025602680170006020c2a58be08093000c041854b002e01340248be10016011c0418049015e005c026851f01a633441aa808c809302bc0418017009a002c00884c5008e031c0598095011a00ec0248eb8812b005c02680030106152c04a8ebe815f005c0268ecd001e013400b8fe8812f011c005851f0106005c02680071112334426784e9011a15ec1e4840704ca266204ac08300160d54023406f80160044184811f00dd020e005807b009a0aaa030c00b012a011a026c0030ecd004600887de8063011c0b7800a8023002c0088017006201340309138809b00c40268083004e158a041c0272005013600584c5006204848db403380161314057403180160ab4355401182de011a005c0170066002c0088031009a020c04b81ed00061d9c126853c812f003c0f680e301c20fac058804703fa025c2ab80c081c703841f583e900061d9c12680ad03a6038c0f686eb012e3b443778315082e04b2071c29503d603a2070c0e10dd602b40e280e301d309340f68013012d038e0f58107052a48dc46c845b07a90386023824903da02c61268ede812f3b7401f8ed081070134019800b0062004407080030ece011c05880831d5e446407885250206025c08b8283007e445a041c0470162003c75a852503fa020c759803f1d4d0386019804d01c202c43d840e1806600c4126804d002202c435986eb01620cb4047c0f70d2501360188033002202c4026824d1f7e0abc1fc407f84fa076a026c0110066002c018807f061601340018767008e09340478ff51fe239e42ca83f10bbe3fec49d8ff70a2e4aa414a872e811f00c400882af00ff000c127808e809b01fc0268307011f09347fe407f861601360018767008e001c19687270cfe137421d846d0dee3a2410a90428063004401980470062131c7f4830b009a08f4047404d9fd202342ca830b008e0e2c7ea8201021a206492d8931061e04540898181030621140af81610212498c40d8c23268100c60088033001e00c4026808d00fe0aa401f81730696080442e881924b648cc1878ecc80ff004c03f838b224901fe01f817300620e2c085404d800e0aa401f83c700fe4a840b98ec71d9a0f7c75c403181623a82008c8d100220934167401183be) (q (ReplayFast.packedGroup 6 0x41c583cf048a017c03e809f004600dc00586cf0446026403d409f8046027c84d908f0d86415204cc3cf0446003c7678e651de63b9c12f8ea480f700bc1c58feb01be4022027c01f04fa008c05d8081013200bc1c5916922de0bdc8b540258176007c3d5827d076a1914196807b004a13a40278085079e1dbc12286b5001600da042c023008a040c05c8228809f007c03d8025003a041411f89f7009e22bc042407b803e1eac05d83b5015e007411f807b00f203540f48186815f008c3ef401f81760b7414983410fb60074017801f0c7e02bc3b381a31826247c2a240af803e18fc05d87db003a00bc3308915123e13ec26184090bf602ba00fc0bb05ba0a4c1a087db07420a5413e802f0cc2068c48f801f006200cc28a84090a72025419a88cf0d9611b4086804501ad02560178c1307fe1b2c2598832803f0ed405d87db003a003419680c9004a22944fb84d1003e025437a8604819302ec3ed866105ba0a4c1a081a3123e0e8413e802f00f6207c06586cb119e18ac06440d783b60b62065c57b065a0e2c23680c90b3e06840ec92630d260d1c0958278819302ec03d83b5003a1f54006407b8c4214e403d40bb8dd20cb406340758d3e08d403a40b9805e096407f4095812a00c409787ee815307b4349409f8716008c83b408f8f7a3c4a032c3b5010500be1c58045005e0194089801722a2128c8934065805e0e2c022808f230e458403290df0342498c256856a80cb0e2c0178045011e01948b0408f808a023c017862d05b1023e0178147071601140328401013e07b4047409f808a03cc9004065804600e600e84a6805f18b40ee802f00ba008c1c583b5012207a413e842d031500be0ee862d028e0a5c0178237004500be00b8bc501da005c1c588a901ee4492016c62306f5005602280150205008e0118015005a07543b7823103ae07ec3518245079d00b600a86eb004600a444080d307160ed4322819104fa0e840168025071a13fc1ce845f078a130401781fb0b422522017c73d0d7e08140e1821900020192016c263107e1db2014c0b9013d005602e8039019200a429282a50152041c91b932507aa035c01682d30176158400a880901f500a6011805d076a00e404180291e0239bc01f82888053008c1da80390106003c06583e907e200b4014802f2086075443e863705de25ea065c02300ba0ed401c80830716407401f8ffb206a22c479e40a984a2032204cc3cf0ede088c0ff817c807300e401183b50106046c01fc0410396115c1f283c504d2130425988df029900e61c580450c1a008c02283b5010602a408d862d0132008c02280390222022a01cc0450116008c054811b076a020c01f83090e8a058c92d81d3024213fc01c86eb1102034c0c8869f04320e741a1845f0ffe01a201cc11b0152008c3a2925b024213fc1da80830612058c5c680c9008a24fc094863f00720f1416f84110c4612cc2a680310faa32840828801037206dc093811d0b5a1fac065814a8073008c3168c13007e0324022843d08be2834092878f08b215ec23680390062129c30081b70d9504a609084ff004618b4609803f0192011409183c5087a04943c7846d00721b240db84a68247104431184b311b50486022812d079210f422f8a0d082215ec2b48046823701143d240a9808a1f4a01cc0391f89008e00b811b008a001c01180a90551047e0228017126d046e00b811b07163ae408d801707160ea208dc297002e03c607b88a8819303c406482e2822b003c7d740f181e204540228023000d03c615c820702360c24078811503961d140b192d903a2010422b831d118e21ec46f411b8716166a08ac0dd002e04544a29068822b005c63b40f1808a0324855891d17fd032602e80f1019104460ea842e81e303dc15c40c981920e2c83c838b002e419412c80b31e810326022838b20f603dc85840c7813e031c33080c8818f027c07880c702360a5c11b8111002e0e2c02280131faa04547ed411b8202027a063c0f1002e027c01f838b018e46a404691730d26007412740c7807e03c400b809f0dd2011411b81110202031c8a14101847e02aa078c09f002e00fc1da81e90551027e078809f0dd200fc1da81010192000c063824a822b24247f04101808a00fc3d240f1807e14ea04fc09f076a0324041c0190105032600b803f0551027e08a86e902020444022811b07161004029803f01ea1ba4064803f008a03c404f411b807e081a078c03f008a05744e780f10541045608a838b007e098a08ac03f022a044429d803f01ea11d401f83070eda149c1034115807e1f7a089c04504fd043e2748046821b0a041eb410b9e8e3d2c1658f4c816b1c3c05a83c8813302647c5410985620ad403a404f8a72013a082c3af0019040e8478ee7238a47240b491b682031704199803081ff02647bc40f98a3e095a075c2ad115103a6076808c8007000c0f140e7800604da03ec00300f9038e001848481ab000c06a40e180060a12069c0030df50346001827a8193000c07f40c78006094a060c003088902fe001833c8173000c16640b380061eba058c0030e6902be001841280ef000c03b40ad80061b5a053c003042d02960018368812f000c2144095800615ca049c003136d021e0018554804b000c012408580061f0a041c003247901ee001832880c3000c19040518006) (ReplayFast.packedGroup 6 0xa5403f81a5034e06e4082805700160f2426d855080070174001800b11fd000e00980ef000600140048fff00223eac00a802d0032044480f40198a3e405c1338e7c802b004c7ff83b10042073c0438fc28023004c00e82c3203d00260778011001e00740044011801e03bc00180050022008400c802d1d2603e4733401181de00260098ee305863c0a002c005001200442988027005a005400580131df219fc1158f011e06096c00082c2802b004c00581a124c6041c91b8199246619fc1158197001e407480a825b17d2012c08b40118012001400591a923561b04115802d2366147400a4009801246a48d8803921161b0400591ab005a0b6c10f4009801200e4004800500260074127869311f600b40678107246e15e41e9846d145e00aa004c5310022002c013802d0012072447f40098026000402580090231004685190a52152002c009909f00923eaa002c005002219848454011802604443b64005801600148d591a90ece000401081c900590016009800502223c0a002c00f000900261c5842c800b002c3b38021005a000480a81c92025000e00181470a75000e07780050026002c00190f903da46aa002c0ef000a08843b7400581de004c00187df000a073c07a4005800a000c3ef802d001243ec87f851d04ce3a9a004c1ed0025001600980030fbe001401680f50b2208040f883071032133c2f487d90a2a081c0ad80ac800b004c00187df0472073c8804003882a004405580330266000c0bc8043000a01442fc8008806700f401b806d03a2024413e82210ede01ac01a843d006500de1d88021001900d6009802d044e06cc451885505d61db2019c1490cf212f2008c00b04421eec01e809100660a4c001833906860044033835b08aa111a009c38b00161ccc1318013005a005c01b8035178a24740cd40358076004c016816f034200d41d7801d03d2001c349916301a2464a01fc75f016e29b43ad403b802600b412c82ad1ed900de1d780370106005c75c4037801e005c1d780831fa9004e01b83af00420f04043803b001e004a01dced504823a8a01bc017080500d648e907c806701b404881d30c6900c622487a90f8900b63d2800b0a7e00b43e9895b006200ec045403187161832016c91d0f4900a60438fd0804b091403a402380163ddc7cf8f991ed600ec7c8401f856e091444087b5037a18fc04e40139fe209047df400b804a004c0058017005a031c0b9801f1fb200a489b401f805a008c005801f002e03a45e2402d80ba19fc0058017004a44dc016888b02e500b60058017004a3f640098029850620fc4544025803e005c005891d011a2f1412c80238016047a009c00b003e005c5e280450716449c7ea8023011a004c12c91248047005c1c5800b123a1c4a00fc00b076a005c070802311a1002e1da8083004a002c1e880290dd60e2c1da802d056e07ec3b780d3006207440dc80350d3e001c006803f0b6200dc053801f006500c6005802d05660adc351402d80160f4401486eb09da220401681d30d3e08643b58031034d00de00587d5006e029a01fc00b0dd618ac0ab8061083d00de00583d100521bac3ea8385006500c6005836304620004394402d80160f4401486eb038206f400081a506c60a4c174873d0d7e08c2012c00b07a200a43758025009a019401584ed110200b4018873f01fa0692018c2b303f61b52012c02509a2067c00583d1015d00be13391c4805700f41cd821d005500b601e81d303a21a7c10c802b82a60e5a012c00b12460f44014803d0dd60e2c015806509960e141f18881031202fa00fc7390129002e00581d5003d005642a814e8017005411f800b03210056012802f008a0054123801904660d7c356863f006200cc0168567119e12642a64015804601144ad80bb0046009401b88cd0046028c00a80471dde05a484b4015802a4b64011804521263bac038803f0ee9011e0178023018a235c0518747008e3a4484a909b04ce1e0c28a810f0df1011e00a92d900460114038803f07e900de05192d9008a105405c885500ba0332012c02f0af600dc0128019003a008c00a804704da03fa023c025003a01ea012c037004a129c00580470b9a02ec01786ad048a18fc0df81c3009a025c1b88ca10d96304c19b404780162bf2012c037005e02ec193838b008a0ed42fb84d9008e003425387d500a6252c2e980cf043a00941a6404789a2067c00e80ae8073007400340378b52168c33f8037044600e4000801d008e10c405740478cfe00bc21b889b0cb500de2d485a30cfe037401780bb064e0cb426a80370072000400e80230136011c1c9804f00f214bc516843680f30e2c029802f008a06ac37886b7081a21545eb8bdb179a2f54345828a809f19fc01786cd0d8e11fc46740478cfe00e400e802f0f720b0436686c7037a11fc5284039805e030c2644037803e06dc003401f834a002e005801f003a1eac11f81c3126a01e406a803901ca02c2005c0250c7e02ec00f87ab04fa00bc0228023001600dc3ef808509d204b41e4826b024612e431088f50cb500de011801f0f5600da005c01f0f56008c0058037807e1f7a005c01f079e09143b7803705d20e2c0ff8223008a1eac011804f09d2002c20580470af601ec04083471baa09b47b1407b80461502005c01f0ede07fc02784e9079210f41a087ab077a))) (q (ReplayFast.packedGroup 5 0x1b9c0e183750e850076009900d206a09847e84009801200742da80a1001e3c9c0608f3c803b002c17c40118016007c274877b01660ebc21e83c308ae024c1b9801d005a00ac22680b30836004401a83f111ed00d603985b51e9d00ae016877b005600d400a803707e2054201bc5b5022900d60d981b100e6147c62783f11d3d00ae016802704e6089a014c00b001e0fc481c402780160f9a010c00b04260f9a00fc0070ef608741d783c9025a298422f80930042104405b805a802305bc72e40098016004c7358e691cbe09847324007801602cc0038037005218d40d281d50056069c0ff83af001a00740048011041e0a9c22b845f00be039c06d40118016004c01681350fae028c96c87ad118e00d4013817e801318b400f8190800f004c01480b3000a000401e80410382070c11180330162002401680a30412001c01d8213001e00447734009802600e405980050002070416f83e9007a070c01482230ece071409a82090fae05f40ff81a705260d0c03484650a3200ec0078011001100ee0098059201e07b47e9403980260f1402b81a704fa0dcc016812d09d200f40028001038602cc01481c1006602c411180410c5a068410488e9000e0964349808f060e135c37f402784b2001e0138006806b004c054810280671cdc4fa812c8057002c31182a2805300140e981bd0f7607fc1118159002500161d780830009004600983090e0900160058013000a0044014802b00421d9c3e781d10c5a12d41d78087036a0dcc16f83fd052a1b942418a6108ca1b7c03481ff03f606bc1838309104e0614427911f03ca446a015c0210ece1f3c0e8862d096a06d41b983fb07fa1b94249828d090500a600287cf03a20dcc16f82b502121f3c0e9837307f60ff4010819104320d0c034846501b6038c3f24027860a004a008c00b000a0dcc3e780210ece074431684b5004e06d40e282df07fa0fa4372848314c2119428586df00d207fc0fd8009104200841d78087001e002c00990051f82160c80740099dd63bbc1058ef0800f002c7ba816f1e8500160058005005a002400e82bb07e6001c06c825910410026002802d00160024007900502de3ea2004c29b00163ba2002c013001600b414a83af000a02ac15b80110012003c015821310c2080413b827d034a069c0dc8093010e00a40fb8fc88057002c05582b70012003c0158767000e40bc81a825d205900ae14a81b9034a09f413b8863123a0066005903505ae40b2004c0ab056a0a5412c8009001606e40038f0d002b05bc74a4011800a02ac15a82b7052a028c005802d25b2200c94a810b12423e6c73585011e6d002603f81a4800b) (q (ReplayFast.packedGroup 4 0xb40d181a704fa00146098015061209e40078863003100160098ee7107e3c5a000c38b0012068c002876f1826005400381a705221a7c11f87ab002200b4000801d004600341f88e6f1cb6399405e8e5c801b00740038009034600143b78c13002a00fc0d382910d3e08fc00887ab048a00b400684e9079202d421e852f08da078200ac00b0012068c00381a705221a7c122823f0022001437387b50e861b2c2a4844b0325000600580050012068c00381a705221a7c12281c3000200443d5876f182600b40e8827d003e084c43083970062005404488f509360f6c2fc8607078a006c21e82f1036600a413c8ee8803f002c226401d802209640164011800e00240d3829114da00140128c9c801b02842da8f4c801300240038a6d043200140ce82450379002610e800714da086405983af034a1dec00f85090a1600441e282df0012003403183db084e24741d7800d034a06dc3bd862d1826005600586cb0f6a0dac03b4009800a001c536821900de004c003803d0082000400883c507d2007c28484e914da069401980050ef6086405981ff005a104400480150042211c51a817c802b004c01680b3034a001c53680330002010401e8009000a028400e800f03860294111801502fa084c423401d801600f40208001000e00140808549003a) (ReplayFast.packedGroup 2 0xe000c0008005052e005c07540078016004c0018001002e001414b80f12279001648e80028003002400080dd00aa068a000c62d0002009c00380090ede069c13e8011005a068c148869f047e00040028c13002a172c2bb802f002600243b780010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39944 : (runProg 6 (evenMask 217) (s39944,get4 s39944 0) p39944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h70 h74 h82 h89 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s39944 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R (R Z7239 u74 74) u89 89),(R u65 Z24 65)⟩,⟨Z1099,Z4951,(R Z7775 u125 125),Z1099⟩,⟨Z1850,Z5662,Z1850,Z1850⟩,⟨(R u112 Z2433 112),(R (R Z6530 u89 89) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z343,Z3618,Z7337,Z343⟩,⟨Z1314,Z5051,Z1314,Z1314⟩,⟨Z2007,Z5785,Z2007,Z2007⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z6756 u68 68) u74 74),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3828,(R Z7452 u125 125),(R Z614 u74 74)⟩,⟨Z1480,Z5197,Z1480,Z1480⟩,⟨Z2165,(R (R Z5988 u68 68) u89 89),Z2165,Z2165⟩,⟨Z2976,(R Z6846 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z771,Z4749,Z7653,Z771⟩,⟨(R u32 Z1631 32),Z5376,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2305,Z6270,Z2305,Z2305⟩,⟨Z3158,Z7130,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R Z7257 u74 74),(R u65 Z130 65)⟩,⟨(R u82 (R u70 Z1140 70) 82),Z4978,(R u82 (R u70 Z1140 70) 82),(R u82 (R u70 Z1140 70) 82)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5699,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2473 112),Z6596,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z377 u6 6),Z3665,Z7356,(R Z377 u6 6)⟩,⟨Z1374,Z5068,Z1374,Z1374⟩,⟨(R u48 Z2038 48),Z5832,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2774,(R Z6780 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z651,Z3861,(R Z7488 u125 125),Z651⟩,⟨(R (R Z1518 u89 89) u125 125),Z5255,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨Z2205,Z6108,Z2205,Z2205⟩,⟨Z3018,(R (R Z6877 u68 68) u125 125),Z3018,Z3018⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4857,Z7680,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u96 Z1652 96),Z5417,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨(R Z3207 u125 125),(R Z7166 u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3519,(R Z7278 u74 74),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u119 Z1190 119),Z5000,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1929,Z5724,Z1929,Z1929⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u2 Z477 2),Z3708,Z7380,(R u2 Z477 2)⟩,⟨(R Z1409 u89 89),Z5126,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2074 112),Z5863,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2829 119),(R Z6810 u68 68),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z671,Z3880,(R (R Z7587 u89 89) u125 125),Z671⟩,⟨(R u96 Z1556 96),Z5284,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2232,(R Z6182 u74 74),Z2232,Z2232⟩,⟨(R Z3050 u115 115),Z7056,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z4913,(R (R Z7704 u89 89) u125 125),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5501,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2359 48),(R Z6408 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7191 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3560,Z7305,(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1232 96),Z5018,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u70 Z1966 70),Z5750,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6735 u68 68),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z554,Z3765,Z7427,Z554⟩,⟨(R u96 Z1445 96),Z5164,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2131,(R Z5950 u125 125),Z2131,Z2131⟩,⟨(R u119 Z2872 119),(R (R Z6828 u68 68) u125 125),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z737,Z4148,(R Z7634 u89 89),Z737⟩,⟨(R u32 Z1581 32),Z5336,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2260 48),(R Z6214 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,(R Z7106 u125 125),Z3104,Z3104⟩⟩,⟨⟨Z1044,Z4935,(R Z7740 u125 125),Z1044⟩,⟨(R Z1812 u115 115),Z5573,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3337,(R Z7221 u74 74),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,(R (R Z7243 u74 74) u89 89),(R u65 Z30 65)⟩,⟨(R (R Z1120 u6 6) u18 18),Z4960,(R Z7802 u125 125),(R (R Z1120 u6 6) u18 18)⟩,⟨Z1865,Z5678,Z1865,Z1865⟩,⟨(R u112 Z2437 112),Z6544,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z347,Z3639,(R Z7342 u125 125),Z347⟩,⟨Z1330,Z5056,Z1330,Z1330⟩,⟨(R u119 Z2015 119),Z5803,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2743,(R (R Z6762 u68 68) u74 74),Z2743,Z2743⟩⟩,⟨⟨Z621,Z3832,Z7458,Z621⟩,⟨Z1484,Z5211,Z1484,Z1484⟩,⟨Z2176,(R Z5992 u68 68),Z2176,Z2176⟩,⟨Z2985,(R Z6851 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z775,Z4773,Z7660,Z775⟩,⟨(R u32 Z1636 32),Z5389,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2309,Z6282,Z2309,Z2309⟩,⟨Z3166,Z7137,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3467,(R Z7263 u74 74),(R u2 Z154 2)⟩,⟨Z1160,Z4983,Z1160,Z1160⟩,⟨Z1901,Z5704,Z1901,Z1901⟩,⟨(R u112 Z2477 112),Z6608,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u70 Z383 70),Z3671,(R Z7361 u125 125),(R u70 Z383 70)⟩,⟨Z1379,Z5072,Z1379,Z1379⟩,⟨(R u48 Z2045 48),Z5845,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2781 u114 114),(R Z6784 u68 68),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z656,Z3866,Z7570,Z656⟩,⟨(R u32 Z1522 32),Z5259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2212,Z6140,Z2212,Z2212⟩,⟨Z3026,(R Z7038 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z936,Z4874,(R Z7689 u89 89),Z936⟩,⟨(R u96 Z1656 96),Z5448,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2339,Z6322,Z2339,Z2339⟩,⟨Z3223,(R (R Z7177 u74 74) u89 89),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3525,(R Z7285 u74 74),(R u65 Z237 65)⟩,⟨(R u119 Z1194 119),Z5004,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1948 u6 6),Z5734,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2645,(R Z6672 u125 125),Z2645,Z2645⟩⟩,⟨⟨Z518,Z3724,(R Z7391 u125 125),Z518⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨(R (R Z2105 u9 9) u33 33),Z5867,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6815 u68 68),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z692 u6 6),Z3884,Z7594,(R Z692 u6 6)⟩,⟨(R u96 Z1560 96),Z5298,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2237,(R Z6188 u74 74),Z2237,Z2237⟩,⟨Z3060,Z7060,Z3060,Z3060⟩⟩,⟨⟨Z1008,Z4923,(R Z7710 u89 89),Z1008⟩,⟨(R (R Z1763 u66 66) u114 114),Z5507,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2363 48),Z6424,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7195 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3566,Z7322,(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1241 96),Z5024,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u70 Z1970 70),Z5757,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R Z2680 u114 114),(R Z6740 u68 68),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z561,Z3773,(R Z7434 u89 89),Z561⟩,⟨(R u96 Z1452 96),Z5179,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2136,(R (R Z5962 u68 68) u74 74),Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R (R Z6832 u68 68) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z741,Z4512,(R Z7638 u89 89),Z741⟩,⟨(R u96 Z1601 96),Z5353,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2273 112),(R Z6228 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3113,Z7110,Z3113,Z3113⟩⟩,⟨⟨(R Z1064 u17 17),Z4939,(R Z7747 u125 125),(R Z1064 u17 17)⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u48 Z2405 48),Z6484,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R (R Z7226 u74 74) u125 125),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3439,(R Z7248 u74 74),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u82 (R u70 Z1127 70) 82),Z4969,(R Z7816 u125 125),(R u82 (R u70 Z1127 70) 82)⟩,⟨(R Z1869 u68 68),Z5684,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u48 Z2458 48),Z6564,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z351,Z3647,(R Z7346 u89 89),Z351⟩,⟨(R u82 Z1351 82),Z5060,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u119 Z2019 119),Z5810,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2754,(R (R Z6768 u68 68) u89 89),Z2754,Z2754⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3849,Z7469,(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z5225,Z1489,Z1489⟩,⟨(R Z2185 u74 74),(R Z6008 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2994 u114 114),(R Z6858 u68 68),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4793,Z7665,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5404,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,(R Z6292 u125 125),Z2313,Z2313⟩,⟨Z3176,Z7146,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z158,Z3503,(R Z7267 u74 74),Z158⟩,⟨(R u119 Z1178 119),Z4991,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1912,Z5708,Z1912,Z1912⟩,⟨(R u112 Z2481 112),(R Z6626 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3680,(R Z7369 u125 125),(R u65 Z450 65)⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨(R u112 Z2058 112),Z5853,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2786 u114 114),(R Z6788 u68 68),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z660,Z3872,Z7575,Z660⟩,⟨(R u32 Z1532 32),Z5263,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2224,Z6160,Z2224,Z2224⟩,⟨Z3035,(R Z7043 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4903,(R Z7694 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2345 u125 125),Z6332,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3235 u55 55),(R Z7181 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3531,Z7294,(R u70 Z277 70)⟩,⟨(R u32 Z1209 32),Z5010,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u70 Z1954 70),Z5742,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6686 u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3756,(R Z7412 u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5142,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2110,Z5871,Z2110,Z2110⟩,⟨Z2852,(R Z6819 u68 68),Z2852,Z2852⟩⟩,⟨⟨(R Z697 u6 6),Z4060,(R Z7604 u125 125),(R Z697 u6 6)⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2243 48),(R Z6194 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3077,Z7070,Z3077,Z3077⟩⟩,⟨⟨(R u82 Z1016 82),Z4927,(R Z7720 u89 89),(R u82 Z1016 82)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5540,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2377 112),Z6444,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7200 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z310,Z3578,Z7329,Z310⟩,⟨(R u96 Z1247 96),Z5031,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1981,Z5764,Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R (R Z6747 u68 68) u125 125),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z567,Z3800,(R Z7439 u89 89),Z567⟩,⟨Z1466,Z5186,Z1466,Z1466⟩,⟨Z2145,(R Z5970 u68 68),Z2145,Z2145⟩,⟨Z2958,(R (R Z6837 u68 68) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z747,Z4716,Z7643,Z747⟩,⟨(R u96 Z1605 96),Z5360,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),Z6244,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3120,(R Z7119 u89 89),Z3120,Z3120⟩⟩,⟨⟨Z1070,Z4943,Z7760,Z1070⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u48 Z2409 48),(R Z6496 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3393,(R Z7230 u74 74),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3447,(R Z7252 u74 74),(R u65 Z126 65)⟩,⟨(R u82 (R u70 Z1133 70) 82),Z4973,(R Z7836 u125 125),(R u82 (R u70 Z1133 70) 82)⟩,⟨Z1885,Z5695,Z1885,Z1885⟩,⟨(R u48 Z2466 48),Z6580,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z360,Z3656,(R Z7351 u89 89),Z360⟩,⟨Z1363,Z5064,Z1363,Z1363⟩,⟨(R u119 Z2023 119),Z5815,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2759 u50 50),(R Z6773 u68 68),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z646,Z3856,Z7477,Z646⟩,⟨(R (R Z1514 u89 89) u125 125),Z5242,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨Z2198,(R Z6024 u68 68),Z2198,Z2198⟩,⟨Z2999,(R Z6863 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4848,Z7670,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1648 96),Z5413,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2318,(R Z6306 u89 89),Z2318,Z2318⟩,⟨Z3182,Z7152,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3512,(R Z7272 u74 74),(R Z166 u3 3)⟩,⟨Z1185,Z4995,Z1185,Z1185⟩,⟨Z1922,Z5720,Z1922,Z1922⟩,⟨(R u112 Z2485 112),Z6644,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z472,Z3701,Z7374,Z472⟩,⟨Z1405,Z5104,Z1405,Z1405⟩,⟨(R u112 Z2067 112),Z5858,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2822 119),(R Z6806 u68 68),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z667,Z3876,(R Z7579 u89 89),Z667⟩,⟨(R u96 Z1546 96),Z5267,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2228,(R Z6172 u74 74),Z2228,Z2228⟩,⟨Z3044,(R Z7047 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z970,Z4908,(R Z7698 u89 89),Z970⟩,⟨Z1723,Z5496,Z1723,Z1723⟩,⟨(R u48 Z2349 48),(R Z6346 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3260 u125 125),(R Z7186 u74 74),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3553,Z7298,(R u70 Z287 70)⟩,⟨(R u32 Z1218 32),Z5014,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1958,Z5746,Z1958,Z1958⟩,⟨Z2671,(R Z6712 u125 125),Z2671,Z2671⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3761,(R Z7422 u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5146,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2121,Z5914,Z2121,Z2121⟩,⟨Z2866,(R Z6823 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R Z720 u74 74),Z4084,Z7616,(R Z720 u74 74)⟩,⟨(R u32 Z1577 32),Z5310,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2253 48),(R Z6202 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3087,(R Z7096 u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u82 Z1028 82),Z4931,(R Z7730 u89 89),(R u82 Z1028 82)⟩,⟨Z1796,Z5548,Z1796,Z1796⟩,⟨(R u112 Z2387 112),Z6456,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3330,(R Z7217 u74 74),Z3330,Z3330⟩⟩⟩,⟨⟨⟨Z332,Z3614,Z7333,Z332⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5036,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z1998 u55 55),Z5777,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6752 u68 68) u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z590,Z3817,Z7446,Z590⟩,⟨Z1476,Z5191,Z1476,Z1476⟩,⟨Z2158,(R Z5982 u68 68),Z2158,Z2158⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6841 u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4734,Z7647,Z764⟩,⟨Z1624,Z5372,Z1624,Z1624⟩,⟨(R u112 Z2287 112),Z6256,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3127 u57 57),(R Z7123 u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z1091 u81 81),Z4947,Z7770,(R Z1091 u81 81)⟩,⟨Z1844,Z5649,Z1844,Z1844⟩,⟨(R u112 Z2429 112),(R Z6512 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3399,(R Z7235 u74 74),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R (R Z7240 u74 74) u89 89),(R u65 Z25 65)⟩,⟨Z1104,Z4952,(R Z7790 u125 125),Z1104⟩,⟨Z1852,Z5668,Z1852,Z1852⟩,⟨(R u112 Z2434 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z344,Z3619,Z7338,Z344⟩,⟨Z1317,Z5052,Z1317,Z1317⟩,⟨(R u119 Z2009 119),Z5786,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2726 113),(R (R Z6757 u68 68) u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z616 u68 68),Z3829,Z7453,(R Z616 u68 68)⟩,⟨Z1481,Z5198,Z1481,Z1481⟩,⟨Z2167,(R Z5989 u68 68),Z2167,Z2167⟩,⟨Z2978,(R (R Z6847 u68 68) u125 125),Z2978,Z2978⟩⟩,⟨⟨Z772,Z4751,Z7654,Z772⟩,⟨(R u32 Z1632 32),Z5379,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2306,Z6272,Z2306,Z2306⟩,⟨Z3163,Z7134,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3456,(R Z7258 u74 74),(R Z139 u68 68)⟩,⟨Z1148,Z4979,Z1148,Z1148⟩,⟨(R (R Z1897 u5 5) u33 33),Z5700,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2474 112),(R Z6600 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3666,Z7357,Z378⟩,⟨Z1375,Z5069,Z1375,Z1375⟩,⟨(R u48 Z2039 48),Z5834,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2775,(R Z6781 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z652,Z3862,(R Z7567 u89 89),Z652⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨Z2208,Z6110,Z2208,Z2208⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6882 u68 68) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4858,(R Z7681 u125 125),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1653 96),Z5427,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2332,Z6316,Z2332,Z2332⟩,⟨(R Z3208 u125 125),(R Z7173 u74 74),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3521,(R Z7281 u74 74),(R u65 Z231 65)⟩,⟨Z1191,Z5001,Z1191,Z1191⟩,⟨Z1930,Z5726,Z1930,Z1930⟩,⟨(R u113 Z2518 113),Z6664,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z478,Z3710,(R Z7382 u125 125),Z478⟩,⟨(R Z1410 u89 89),Z5127,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2076 112),Z5864,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2833 119),(R Z6811 u68 68),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z677,Z3881,Z7588,Z677⟩,⟨(R u96 Z1557 96),Z5287,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2233,(R Z6184 u74 74),Z2233,Z2233⟩,⟨(R Z3051 u115 115),(R Z7057 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z4916,(R Z7705 u89 89),(R (R Z988 u81 81) u115 115)⟩,⟨Z1749,Z5503,Z1749,Z1749⟩,⟨(R u48 Z2360 48),Z6412,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7192 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3561,(R Z7306 u125 125),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1235 96),Z5019,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1967,Z5751,Z1967,Z1967⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6736 u68 68),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z557,Z3767,Z7429,Z557⟩,⟨(R u96 Z1446 96),Z5167,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2133,(R Z5951 u125 125),Z2133,Z2133⟩,⟨(R u119 Z2873 119),(R (R Z6829 u68 68) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z738,Z4172,(R Z7635 u89 89),Z738⟩,⟨(R u32 Z1582 32),Z5337,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2261 48),(R Z6216 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3107,(R Z7107 u89 89),Z3107,Z3107⟩⟩,⟨⟨Z1051,Z4936,Z7742,Z1051⟩,⟨(R Z1814 u115 115),Z5574,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u48 Z2402 48),Z6474,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R Z7222 u74 74),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7245 u74 74) u89 89),(R u65 Z32 65)⟩,⟨(R (R Z1121 u6 6) u18 18),Z4966,Z7806,(R (R Z1121 u6 6) u18 18)⟩,⟨(R Z1866 u68 68),Z5679,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2453,Z6548,Z2453,Z2453⟩⟩,⟨⟨Z348,Z3642,(R Z7343 u89 89),Z348⟩,⟨(R Z1332 u18 18),Z5057,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2016,Z5805,Z2016,Z2016⟩,⟨Z2748,(R (R (R Z6763 u68 68) u74 74) u125 125),Z2748,Z2748⟩⟩,⟨⟨Z622,Z3842,Z7459,Z622⟩,⟨Z1485,Z5216,Z1485,Z1485⟩,⟨Z2179,(R Z5996 u68 68),Z2179,Z2179⟩,⟨Z2988,(R (R Z6855 u68 68) u125 125),Z2988,Z2988⟩⟩,⟨⟨Z777,Z4778,Z7661,Z777⟩,⟨(R u32 Z1638 32),Z5391,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2310,Z6284,Z2310,Z2310⟩,⟨Z3167,Z7140,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3498,(R (R Z7264 u74 74) u125 125),(R u2 Z155 2)⟩,⟨Z1165,Z4985,Z1165,Z1165⟩,⟨Z1905,Z5705,Z1905,Z1905⟩,⟨(R u112 Z2478 112),Z6612,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z404 u68 68),Z3672,Z7362,(R Z404 u68 68)⟩,⟨Z1380,Z5077,Z1380,Z1380⟩,⟨(R u48 Z2047 48),Z5847,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2782 u114 114),(R Z6785 u68 68),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z657,Z3868,Z7571,Z657⟩,⟨(R u32 Z1523 32),Z5260,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2217,Z6148,Z2217,Z2217⟩,⟨Z3029,(R Z7040 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4875,(R Z7690 u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1657 96),Z5451,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2342 u125 125),Z6324,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3224,(R Z7178 u74 74),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3527,(R (R Z7286 u74 74) u125 125),(R u65 Z238 65)⟩,⟨Z1195,Z5006,Z1195,Z1195⟩,⟨(R Z1950 u6 6),Z5738,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2646,Z6678,Z2646,Z2646⟩⟩,⟨⟨Z519,Z3726,Z7395,Z519⟩,⟨(R u32 Z1414 32),Z5139,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5868,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6816 u68 68),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z693 u6 6),Z3885,Z7595,(R Z693 u6 6)⟩,⟨(R u96 Z1561 96),Z5303,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2238,(R (R Z6190 u74 74) u89 89),Z2238,Z2238⟩,⟨Z3061,Z7061,Z3061,Z3061⟩⟩,⟨⟨(R Z1010 u18 18),Z4924,(R (R Z7711 u89 89) u125 125),(R Z1010 u18 18)⟩,⟨Z1765,Z5508,Z1765,Z1765⟩,⟨(R u48 Z2364 48),Z6428,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7196 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3569,Z7324,Z300⟩,⟨(R u96 Z1242 96),Z5028,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1971,Z5758,Z1971,Z1971⟩,⟨Z2681,(R Z6741 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z562,Z3774,(R Z7435 u89 89),Z562⟩,⟨(R u96 Z1456 96),Z5183,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2138,(R (R Z5963 u68 68) u74 74),Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R (R Z6833 u68 68) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z742,Z4536,(R Z7640 u89 89),Z742⟩,⟨(R u96 Z1602 96),Z5355,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2274 112),(R (R Z6230 u74 74) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3114,Z7112,Z3114,Z3114⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4940,Z7751,(R (R Z1065 u5 5) u17 17)⟩,⟨Z1821,Z5585,Z1821,Z1821⟩,⟨(R u48 Z2406 48),Z6488,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R Z7227 u74 74) u89 89),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3443,(R Z7249 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u82 Z1128 82),Z4970,(R Z7817 u125 125),(R u82 Z1128 82)⟩,⟨(R Z1870 u68 68),Z5686,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2461 48),(R Z6568 u125 125),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z352,Z3649,(R Z7347 u89 89),Z352⟩,⟨(R (R Z1356 u74 74) u89 89),Z5061,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u119 Z2020 119),Z5811,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2755 u50 50),(R Z6769 u68 68),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3852,Z7471,(R (R Z643 u5 5) u9 9)⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R Z2188 u74 74),(R Z6012 u68 68),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z2996 u114 114),(R Z6860 u68 68),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4807,(R Z7666 u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5405,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2314,Z6298,Z2314,Z2314⟩,⟨Z3179,Z7147,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z159,Z3505,(R Z7269 u74 74),Z159⟩,⟨Z1180,Z4992,Z1180,Z1180⟩,⟨Z1918,Z5712,Z1918,Z1918⟩,⟨(R u112 Z2482 112),(R Z6628 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3682,Z7370,(R (R Z455 u74 74) u89 89)⟩,⟨Z1395,Z5097,Z1395,Z1395⟩,⟨(R u112 Z2061 112),Z5855,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2815 119),(R Z6790 u68 68),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z663,Z3873,Z7576,Z663⟩,⟨(R u32 Z1533 32),Z5264,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2225,Z6164,Z2225,Z2225⟩,⟨Z3037,(R Z7044 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4904,(R Z7695 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5464,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2346 u125 125),Z6338,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3236 u55 55),(R Z7182 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3533,Z7295,(R u70 Z281 70)⟩,⟨(R u32 Z1210 32),Z5011,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6688 u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3758,Z7413,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5143,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2113,Z5872,Z2113,Z2113⟩,⟨Z2853,(R Z6820 u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z705 70),Z4068,Z7610,(R u70 Z705 70)⟩,⟨(R u32 Z1574 32),Z5307,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2247 48),(R Z6196 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3078,(R Z7071 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u82 Z1017 82),Z4928,(R Z7721 u89 89),(R u82 Z1017 82)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5541,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2378 112),(R Z6448 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R (R Z7201 u74 74) u125 125),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z320,Z3589,Z7330,Z320⟩,⟨Z1255,Z5033,Z1255,Z1255⟩,⟨Z1988,Z5765,Z1988,Z1988⟩,⟨(R u49 Z2698 49),(R (R Z6748 u68 68) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z569,Z3810,(R Z7441 u89 89),Z569⟩,⟨Z1471,Z5187,Z1471,Z1471⟩,⟨Z2146,(R Z5978 u68 68),Z2146,Z2146⟩,⟨Z2959,(R (R (R Z6838 u68 68) u89 89) u125 125),Z2959,Z2959⟩⟩,⟨⟨Z748,Z4720,Z7644,Z748⟩,⟨(R u96 Z1606 96),Z5362,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2281 112),Z6246,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,(R Z7120 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z1077,Z4944,(R Z7762 u125 125),Z1077⟩,⟨Z1832,Z5608,Z1832,Z1832⟩,⟨(R u48 Z2410 48),(R Z6500 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R Z7231 u74 74),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3451,(R Z7254 u74 74),(R u65 Z127 65)⟩,⟨(R u82 Z1134 82),Z4974,(R Z7848 u125 125),(R u82 Z1134 82)⟩,⟨(R Z1892 u33 33),Z5696,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u48 Z2468 48),Z6582,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z372,Z3660,(R (R Z7352 u89 89) u125 125),Z372⟩,⟨Z1368,Z5065,Z1368,Z1368⟩,⟨Z2025,Z5816,Z2025,Z2025⟩,⟨Z2763,(R Z6776 u68 68),Z2763,Z2763⟩⟩,⟨⟨Z647,Z3858,(R Z7478 u125 125),Z647⟩,⟨(R (R Z1515 u89 89) u125 125),Z5247,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2202,(R (R Z6026 u68 68) u125 125),Z2202,Z2202⟩,⟨Z3005,(R Z6867 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4850,(R Z7672 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1649 96),Z5414,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2319,(R Z6308 u89 89),Z2319,Z2319⟩,⟨Z3184,Z7156,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3514,(R Z7273 u74 74),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1186,Z4996,Z1186,Z1186⟩,⟨Z1923,Z5721,Z1923,Z1923⟩,⟨(R u112 Z2487 112),Z6648,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u2 Z473 2),Z3703,Z7375,(R u2 Z473 2)⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨(R u112 Z2070 112),Z5859,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2823 119),(R (R Z6807 u68 68) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z668,Z3877,(R Z7580 u89 89),Z668⟩,⟨(R u96 Z1547 96),Z5272,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,(R Z6174 u74 74),Z2229,Z2229⟩,⟨(R Z3046 u115 115),(R Z7050 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z979,Z4909,(R Z7699 u89 89),Z979⟩,⟨(R u2 Z1725 2),Z5497,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2350 48),(R Z6348 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R Z7187 u74 74) u125 125),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3555,Z7301,(R u70 Z288 70)⟩,⟨(R u32 Z1219 32),Z5015,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u70 Z1959 70),Z5747,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2672,(R (R Z6731 u68 68) u74 74),Z2672,Z2672⟩⟩,⟨⟨Z548,Z3762,(R Z7423 u89 89),Z548⟩,⟨(R u32 Z1432 32),Z5147,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2125,Z5922,Z2125,Z2125⟩,⟨(R u119 Z2867 119),(R Z6824 u68 68),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z724,Z4092,(R Z7617 u125 125),Z724⟩,⟨(R u32 Z1578 32),Z5312,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),(R Z6204 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3099,Z7099,Z3099,Z3099⟩⟩,⟨⟨(R u82 Z1030 82),Z4932,(R (R Z7732 u89 89) u125 125),(R u82 Z1030 82)⟩,⟨Z1798,Z5549,Z1798,Z1798⟩,⟨(R u112 Z2388 112),Z6460,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z7218 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z333,Z3615,Z7334,Z333⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5042,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z5781,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2713 113),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z591,Z3823,Z7447,Z591⟩,⟨Z1477,Z5192,Z1477,Z1477⟩,⟨Z2161,(R Z5984 u68 68),Z2161,Z2161⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6842 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z766,Z4735,Z7650,Z766⟩,⟨(R u32 Z1627 32),Z5373,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨(R Z3128 u57 57),(R Z7126 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z1093 u81 81),Z4948,Z7771,(R Z1093 u81 81)⟩,⟨Z1845,Z5652,Z1845,Z1845⟩,⟨(R u112 Z2430 112),(R Z6516 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3422,(R Z7236 u74 74),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3430,(R (R Z7241 u74 74) u89 89),(R u65 Z27 65)⟩,⟨(R (R Z1116 u6 6) u18 18),Z4956,Z7798,(R (R Z1116 u6 6) u18 18)⟩,⟨Z1856,Z5669,Z1856,Z1856⟩,⟨(R u112 Z2435 112),Z6536,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z345,Z3620,Z7340,Z345⟩,⟨(R Z1328 u18 18),Z5053,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2010,Z5787,Z2010,Z2010⟩,⟨Z2734,(R (R Z6759 u68 68) u74 74),Z2734,Z2734⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3830,Z7454,(R (R Z617 u68 68) u74 74)⟩,⟨Z1482,Z5202,Z1482,Z1482⟩,⟨Z2168,(R Z5990 u68 68),Z2168,Z2168⟩,⟨Z2982,(R Z6848 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z773,Z4757,Z7655,Z773⟩,⟨(R u32 Z1633 32),Z5380,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2307,Z6274,Z2307,Z2307⟩,⟨Z3164,Z7135,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3460,(R Z7260 u74 74),(R u2 Z152 2)⟩,⟨Z1149,Z4981,Z1149,Z1149⟩,⟨Z1899,Z5702,Z1899,Z1899⟩,⟨(R u112 Z2475 112),Z6604,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z379 u6 6),Z3668,Z7359,(R Z379 u6 6)⟩,⟨Z1376,Z5070,Z1376,Z1376⟩,⟨(R u48 Z2041 48),Z5836,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2776,(R (R Z6782 u68 68) u89 89),Z2776,Z2776⟩⟩,⟨⟨Z653,Z3863,Z7568,Z653⟩,⟨(R u32 Z1520 32),Z5257,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2209,Z6120,Z2209,Z2209⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6883 u68 68) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4865,(R Z7687 u125 125),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1654 96),Z5429,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2334,Z6318,Z2334,Z2334⟩,⟨Z3210,(R Z7175 u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3522,(R (R Z7282 u74 74) u125 125),(R u65 Z232 65)⟩,⟨(R u119 Z1192 119),Z5002,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1932,Z5727,Z1932,Z1932⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6668,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨(R u2 Z479 2),Z3716,Z7386,(R u2 Z479 2)⟩,⟨Z1411,Z5133,Z1411,Z1411⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z6812 u68 68),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z678,Z3882,Z7590,Z678⟩,⟨(R u96 Z1558 96),Z5290,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2235,(R Z6185 u74 74),Z2235,Z2235⟩,⟨Z3052,Z7058,Z3052,Z3052⟩⟩,⟨⟨Z989,Z4921,(R Z7706 u89 89),Z989⟩,⟨(R (R Z1761 u66 66) u114 114),Z5505,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2361 48),Z6416,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7193 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3563,Z7320,(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1236 96),Z5020,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u70 Z1968 70),Z5752,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6737 u68 68) u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z559,Z3769,Z7432,Z559⟩,⟨(R u96 Z1450 96),Z5173,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2134,(R Z5960 u68 68),Z2134,Z2134⟩,⟨Z2892,(R (R Z6830 u68 68) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z739,Z4212,(R Z7636 u89 89),Z739⟩,⟨(R u96 Z1599 96),Z5339,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2266,(R Z6222 u74 74),Z2266,Z2266⟩,⟨Z3108,Z7108,Z3108,Z3108⟩⟩,⟨⟨Z1057,Z4937,Z7743,Z1057⟩,⟨(R Z1815 u115 115),Z5581,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u48 Z2403 48),Z6476,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,(R Z7224 u74 74),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3436,(R (R Z7246 u74 74) u89 89),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z1122 82),Z4967,Z7810,(R u82 Z1122 82)⟩,⟨(R Z1867 u68 68),Z5681,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2456 48),Z6552,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z349,Z3644,(R Z7344 u89 89),Z349⟩,⟨(R Z1333 u18 18),Z5058,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u119 Z2017 119),Z5807,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2749,(R Z6766 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z628,Z3847,(R Z7460 u125 125),Z628⟩,⟨Z1486,Z5217,Z1486,Z1486⟩,⟨Z2183,(R Z6000 u68 68),Z2183,Z2183⟩,⟨Z2991,(R Z6856 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4779,Z7662,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5393,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2311,Z6288,Z2311,Z2311⟩,⟨Z3168,(R Z7144 u125 125),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3500,(R Z7265 u74 74),(R u2 Z156 2)⟩,⟨(R Z1172 u55 55),Z4986,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1906,Z5706,Z1906,Z1906⟩,⟨(R u112 Z2479 112),Z6620,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3675,Z7363,(R u65 Z443 65)⟩,⟨Z1383,Z5078,Z1383,Z1383⟩,⟨(R u48 Z2048 48),Z5849,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2783 u114 114),(R Z6786 u68 68),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z658,Z3869,Z7572,Z658⟩,⟨(R u32 Z1530 32),Z5261,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2218,Z6152,Z2218,Z2218⟩,⟨Z3031,(R Z7041 u74 74),Z3031,Z3031⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4881,(R Z7691 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5453,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2343,Z6328,Z2343,Z2343⟩,⟨(R Z3233 u55 55),(R Z7179 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3528,(R (R Z7291 u74 74) u125 125),(R u65 Z239 65)⟩,⟨(R u32 Z1203 32),Z5007,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5739,Z1951,Z1951⟩,⟨Z2647,Z6680,Z2647,Z2647⟩⟩,⟨⟨Z522,Z3733,(R Z7397 u125 125),Z522⟩,⟨(R u32 Z1419 32),Z5140,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5869,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z6817 u68 68) u125 125),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z694,Z3886,(R Z7596 u125 125),Z694⟩,⟨Z1570,Z5304,Z1570,Z1570⟩,⟨Z2240,(R (R Z6191 u74 74) u89 89),Z2240,Z2240⟩,⟨Z3066,Z7066,Z3066,Z3066⟩⟩,⟨⟨Z1014,Z4925,(R Z7715 u89 89),Z1014⟩,⟨Z1770,Z5532,Z1770,Z1770⟩,⟨(R u112 Z2375 112),Z6432,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7197 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z308,Z3572,Z7326,Z308⟩,⟨(R u96 Z1244 96),Z5029,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨(R u49 Z2686 49),(R Z6745 u68 68),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z563,Z3793,(R Z7436 u89 89),Z563⟩,⟨(R u96 Z1457 96),Z5184,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2141,(R (R Z5964 u68 68) u74 74),Z2141,Z2141⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R Z6834 u68 68) u89 89),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z743,Z4620,(R Z7641 u89 89),Z743⟩,⟨(R u96 Z1603 96),Z5357,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2275 112),(R (R Z6232 u74 74) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,(R Z7117 u125 125),Z3115,Z3115⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4941,(R Z7753 u125 125),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1822,Z5586,Z1822,Z1822⟩,⟨(R u48 Z2407 48),(R Z6490 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3388,(R Z7228 u74 74),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u6 6) u18 18),Z3445,(R Z7250 u74 74),(R (R (R u2 Z61 2) u6 6) u18 18)⟩,⟨(R u70 Z1129 70),Z4971,(R Z7826 u125 125),(R u70 Z1129 70)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R u48 Z2462 48),Z6572,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z353,Z3651,(R Z7348 u89 89),Z353⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨Z2021,Z5813,Z2021,Z2021⟩,⟨(R Z2756 u50 50),(R Z6771 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3854,(R Z7473 u125 125),(R (R Z644 u5 5) u9 9)⟩,⟨Z1506,Z5233,Z1506,Z1506⟩,⟨Z2189,(R Z6018 u68 68),Z2189,Z2189⟩,⟨(R Z2997 u114 114),(R Z6861 u68 68),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4843,Z7667,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5410,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2315,Z6302,Z2315,Z2315⟩,⟨Z3180,Z7150,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z160,Z3506,(R Z7270 u74 74),Z160⟩,⟨(R u119 Z1181 119),Z4993,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨(R u112 Z2483 112),Z6632,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u2 Z470 2),Z3697,Z7371,(R u2 Z470 2)⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨(R u112 Z2064 112),Z5856,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2817 119),(R Z6791 u68 68),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z665,Z3874,(R Z7577 u125 125),Z665⟩,⟨(R u32 Z1534 32),Z5265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2226,(R Z6166 u125 125),Z2226,Z2226⟩,⟨Z3038,(R Z7045 u74 74),Z3038,Z3038⟩⟩,⟨⟨Z967,Z4905,(R (R Z7696 u89 89) u125 125),Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2347 u125 125),Z6340,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u119 Z3255 119),(R Z7183 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3534,(R Z7296 u89 89),(R u70 Z282 70)⟩,⟨(R u32 Z1215 32),Z5012,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨(R (R Z2651 u50 50) u51 51),Z6704,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z535 u9 9),Z3759,Z7414,(R Z535 u9 9)⟩,⟨(R u32 Z1426 32),Z5144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2115,Z5883,Z2115,Z2115⟩,⟨(R Z2864 u55 55),(R Z6821 u68 68),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u70 Z706 70),Z4072,(R Z7611 u125 125),(R u70 Z706 70)⟩,⟨(R u32 Z1575 32),Z5308,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2248 48),(R Z6198 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,Z7072,Z3080,Z3080⟩⟩,⟨⟨(R u82 Z1019 82),Z4929,(R Z7725 u89 89),(R u82 Z1019 82)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5542,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),(R Z6451 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7215 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3595,(R Z7331 u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5034,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1990,Z5775,Z1990,Z1990⟩,⟨(R u49 Z2699 49),(R (R Z6749 u68 68) u74 74),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z574,Z3813,(R Z7442 u89 89),Z574⟩,⟨Z1472,Z5188,Z1472,Z1472⟩,⟨Z2152,(R Z5980 u68 68),Z2152,Z2152⟩,⟨Z2962,(R Z6839 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z749,Z4724,Z7645,Z749⟩,⟨(R u96 Z1607 96),Z5368,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2285 112),Z6248,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3125,(R Z7121 u89 89),Z3125,Z3125⟩⟩,⟨⟨(R Z1089 u81 81),Z4945,(R Z7768 u125 125),(R Z1089 u81 81)⟩,⟨Z1834,Z5624,Z1834,Z1834⟩,⟨(R u48 Z2411 48),(R Z6504 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,(R Z7232 u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3452,(R Z7255 u74 74),(R u65 Z128 65)⟩,⟨(R u82 (R u70 Z1138 70) 82),Z4976,(R u82 (R u70 Z1138 70) 82),(R u82 (R u70 Z1138 70) 82)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5697,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u48 Z2471 48),Z6584,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z374 u6 6),Z3661,Z7353,(R Z374 u6 6)⟩,⟨Z1370,Z5066,Z1370,Z1370⟩,⟨(R u48 Z2032 48),Z5825,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2768,(R Z6777 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z648,Z3859,(R Z7482 u125 125),Z648⟩,⟨(R Z1516 u125 125),Z5252,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2203,(R (R Z6028 u68 68) u125 125),Z2203,Z2203⟩,⟨Z3006,(R (R Z6868 u68 68) u125 125),Z3006,Z3006⟩⟩,⟨⟨(R u82 Z920 82),Z4853,Z7673,(R u82 Z920 82)⟩,⟨(R u96 Z1650 96),Z5415,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨Z3203,Z7161,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3515,(R Z7276 u74 74),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u119 Z1187 119),Z4997,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1924,Z5722,Z1924,Z1924⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6650 u125 125),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u2 Z474 2),Z3704,(R Z7376 u125 125),(R u2 Z474 2)⟩,⟨(R Z1407 u89 89),Z5116,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2071 112),Z5860,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2827 119),(R Z6808 u68 68),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z669,Z3878,(R Z7581 u89 89),Z669⟩,⟨(R u96 Z1548 96),Z5274,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2230,(R Z6175 u74 74),Z2230,Z2230⟩,⟨(R Z3047 u115 115),(R Z7051 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4910,(R Z7702 u89 89),(R (R Z984 u81 81) u115 115)⟩,⟨(R u2 Z1727 2),Z5498,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2351 48),Z6402,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7189 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3557,Z7302,(R u70 Z289 70)⟩,⟨(R u32 Z1221 32),Z5016,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u70 Z1960 70),Z5748,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2673,(R Z6732 u68 68),Z2673,Z2673⟩⟩,⟨⟨Z550,Z3763,Z7424,Z550⟩,⟨(R u96 Z1440 96),Z5152,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2128,Z5934,Z2128,Z2128⟩,⟨(R u119 Z2869 119),(R Z6826 u68 68),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z735,Z4100,(R Z7632 u125 125),Z735⟩,⟨(R u32 Z1579 32),Z5330,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2255 48),(R Z6208 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,Z7102,Z3101,Z3101⟩⟩,⟨⟨(R Z1040 u68 68),Z4933,Z7733,(R Z1040 u68 68)⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨(R u112 Z2389 112),Z6464,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R Z7219 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z334,Z3616,Z7335,Z334⟩,⟨Z1307,Z5044,Z1307,Z1307⟩,⟨Z2004,Z5782,Z2004,Z2004⟩,⟨(R u113 Z2714 113),(R (R Z6754 u68 68) u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3826,Z7450,(R (R Z612 u68 68) u74 74)⟩,⟨Z1478,Z5195,Z1478,Z1478⟩,⟨Z2162,(R (R Z5985 u68 68) u89 89),Z2162,Z2162⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6843 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z767,Z4737,(R Z7651 u125 125),Z767⟩,⟨(R u32 Z1628 32),Z5374,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2300,Z6264,Z2300,Z2300⟩,⟨(R Z3130 u57 57),(R (R Z7127 u89 89) u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z1094 u81 81),Z4949,Z7773,(R Z1094 u81 81)⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨(R u112 Z2431 112),(R Z6524 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,(R (R Z7237 u74 74) u125 125),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7242 u74 74) u89 89),(R u65 Z28 65)⟩,⟨(R Z1119 u6 6),Z4958,Z7801,(R Z1119 u6 6)⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨(R u112 Z2436 112),Z6540,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z346,Z3632,Z7341,Z346⟩,⟨(R Z1329 u18 18),Z5055,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2014,Z5788,Z2014,Z2014⟩,⟨Z2736,(R (R Z6761 u68 68) u74 74),Z2736,Z2736⟩⟩,⟨⟨Z618,Z3831,Z7455,Z618⟩,⟨Z1483,Z5203,Z1483,Z1483⟩,⟨Z2170,(R Z5991 u68 68),Z2170,Z2170⟩,⟨Z2984,(R Z6849 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z774,Z4763,(R Z7659 u125 125),Z774⟩,⟨(R u32 Z1635 32),Z5381,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2308,Z6276,Z2308,Z2308⟩,⟨Z3165,(R Z7136 u125 125),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3465,(R Z7262 u74 74),(R u2 Z153 2)⟩,⟨Z1159,Z4982,Z1159,Z1159⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨(R u112 Z2476 112),Z6606,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u70 Z382 70),Z3670,Z7360,(R u70 Z382 70)⟩,⟨Z1377,Z5071,Z1377,Z1377⟩,⟨(R u48 Z2044 48),Z5837,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2780,(R Z6783 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z654,Z3864,Z7569,Z654⟩,⟨(R u32 Z1521 32),Z5258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2210,Z6124,Z2210,Z2210⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7037 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4871,(R Z7688 u89 89),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1655 96),Z5430,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2336,Z6320,Z2336,Z2336⟩,⟨Z3211,(R Z7176 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3524,(R Z7284 u74 74),(R u65 Z233 65)⟩,⟨(R u119 Z1193 119),Z5003,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1946 u6 6),Z5733,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2628,(R Z6670 u125 125),Z2628,Z2628⟩⟩,⟨⟨Z512,Z3719,Z7390,Z512⟩,⟨(R Z1412 u89 89),Z5137,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2084,Z5866,Z2084,Z2084⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6813 u68 68),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z681,Z3883,Z7592,Z681⟩,⟨(R u96 Z1559 96),Z5293,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,(R Z6186 u74 74),Z2236,Z2236⟩,⟨Z3054,Z7059,Z3054,Z3054⟩⟩,⟨⟨Z999,Z4922,(R Z7707 u89 89),Z999⟩,⟨(R (R Z1762 u66 66) u114 114),Z5506,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2362 48),Z6420,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7194 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3564,(R Z7321 u89 89),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1238 96),Z5021,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u70 Z1969 70),Z5754,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6738 u68 68),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z560,Z3771,(R Z7433 u125 125),Z560⟩,⟨(R u96 Z1451 96),Z5178,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2135,(R (R Z5961 u68 68) u74 74),Z2135,Z2135⟩,⟨(R u113 Z2921 113),(R (R Z6831 u68 68) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z740,Z4236,(R Z7637 u89 89),Z740⟩,⟨(R u96 Z1600 96),Z5342,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2269 112),(R Z6224 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,Z7109,Z3109,Z3109⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4938,Z7746,(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1817 u115 115),Z5582,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u48 Z2404 48),Z6482,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,(R Z7225 u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3437,(R (R (R Z7247 u74 74) u89 89) u125 125),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u70 Z1124 70),Z4968,(R Z7811 u125 125),(R u70 Z1124 70)⟩,⟨(R Z1868 u68 68),Z5683,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u48 Z2457 48),Z6560,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z350,Z3645,(R Z7345 u89 89),Z350⟩,⟨(R u82 Z1348 82),Z5059,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2018,Z5809,Z2018,Z2018⟩,⟨Z2750,(R Z6767 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z634,Z3848,Z7466,Z634⟩,⟨Z1488,Z5224,Z1488,Z1488⟩,⟨(R Z2184 u74 74),(R Z6004 u68 68),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2993 u114 114),(R Z6857 u68 68),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4782,Z7664,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5394,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2312,(R Z6290 u125 125),Z2312,Z2312⟩,⟨Z3175,Z7145,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3501,(R Z7266 u74 74),(R u2 Z157 2)⟩,⟨(R Z1173 u55 55),Z4988,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1911,Z5707,Z1911,Z1911⟩,⟨(R u112 Z2480 112),Z6624,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3677,Z7368,(R u65 Z447 65)⟩,⟨Z1385,Z5083,Z1385,Z1385⟩,⟨(R u48 Z2050 48),Z5852,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2785 u114 114),(R Z6787 u68 68),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z659,Z3870,Z7573,Z659⟩,⟨(R u32 Z1531 32),Z5262,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,Z6158,Z2223,Z2223⟩,⟨Z3032,(R (R Z7042 u74 74) u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4900,(R Z7692 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2344 u125 125),Z6330,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3234,(R Z7180 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3530,(R (R Z7292 u74 74) u125 125),(R u70 Z276 70)⟩,⟨(R u32 Z1206 32),Z5009,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1953,Z5741,Z1953,Z1953⟩,⟨Z2648,Z6684,Z2648,Z2648⟩⟩,⟨⟨Z531,Z3735,Z7411,Z531⟩,⟨(R u32 Z1420 32),Z5141,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5870,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2840,(R (R Z6818 u68 68) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z695 u6 6),Z4056,Z7603,(R Z695 u6 6)⟩,⟨Z1572,Z5305,Z1572,Z1572⟩,⟨Z2242,(R (R Z6192 u74 74) u89 89),Z2242,Z2242⟩,⟨Z3075,(R Z7067 u125 125),Z3075,Z3075⟩⟩,⟨⟨(R Z1015 u18 18),Z4926,(R (R Z7717 u89 89) u125 125),(R Z1015 u18 18)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5537,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2376 112),Z6440,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7199 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z309,Z3575,Z7327,Z309⟩,⟨(R u96 Z1245 96),Z5030,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1978,Z5760,Z1978,Z1978⟩,⟨(R u49 Z2687 49),(R Z6746 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z564,Z3794,(R Z7437 u89 89),Z564⟩,⟨(R u96 Z1458 96),Z5185,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2144,(R Z5968 u68 68),Z2144,Z2144⟩,⟨Z2946,(R (R Z6836 u68 68) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z746,Z4712,(R (R Z7642 u89 89) u125 125),Z746⟩,⟨(R u96 Z1604 96),Z5359,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),Z6234,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3119,(R Z7118 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4942,Z7756,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1826,Z5597,Z1826,Z1826⟩,⟨(R u48 Z2408 48),(R Z6492 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R Z7229 u74 74),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3446,(R Z7251 u74 74),(R u65 Z125 65)⟩,⟨(R u70 Z1131 70),Z4972,(R Z7831 u125 125),(R u70 Z1131 70)⟩,⟨Z1873,Z5694,Z1873,Z1873⟩,⟨(R u48 Z2463 48),Z6576,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z359,Z3654,(R Z7350 u89 89),Z359⟩,⟨Z1362,Z5063,Z1362,Z1362⟩,⟨(R u119 Z2022 119),Z5814,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2757 u50 50),(R Z6772 u68 68),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z645,Z3855,Z7476,Z645⟩,⟨(R Z1513 u89 89),Z5236,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2193,(R Z6020 u68 68),Z2193,Z2193⟩,⟨(R Z2998 u114 114),(R (R Z6862 u68 68) u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4846,Z7668,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5411,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2316,Z6304,Z2316,Z2316⟩,⟨Z3181,(R Z7151 u125 125),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z161,Z3510,(R (R Z7271 u74 74) u125 125),Z161⟩,⟨(R u119 Z1184 119),Z4994,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1920,Z5716,Z1920,Z1920⟩,⟨(R u112 Z2484 112),Z6636,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z471,Z3699,Z7372,Z471⟩,⟨Z1404,Z5103,Z1404,Z1404⟩,⟨(R u112 Z2065 112),Z5857,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2821 119),(R (R Z6792 u68 68) u125 125),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z666,Z3875,(R Z7578 u89 89),Z666⟩,⟨(R u32 Z1535 32),Z5266,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2227,(R Z6168 u125 125),Z2227,Z2227⟩,⟨Z3041,(R Z7046 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z968,Z4907,(R Z7697 u89 89),Z968⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨Z2348,Z6344,Z2348,Z2348⟩,⟨(R u119 Z3257 119),(R Z7185 u74 74),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3540,Z7297,(R u70 Z283 70)⟩,⟨(R u32 Z1216 32),Z5013,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u70 Z1957 70),Z5745,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6708 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3760,Z7421,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5145,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2119,Z5895,Z2119,Z2119⟩,⟨(R Z2865 u55 55),(R Z6822 u68 68),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u70 Z717 70),Z4076,Z7615,(R u70 Z717 70)⟩,⟨(R u32 Z1576 32),Z5309,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2249 48),(R Z6200 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,(R Z7081 u125 125),Z3081,Z3081⟩⟩,⟨⟨Z1024,Z4930,(R (R Z7726 u89 89) u125 125),Z1024⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),(R Z6452 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,(R (R Z7216 u74 74) u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3613,(R Z7332 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5035,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1992,Z5776,Z1992,Z1992⟩,⟨(R u49 Z2700 49),(R (R Z6751 u68 68) u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z588,Z3816,(R (R Z7443 u89 89) u125 125),Z588⟩,⟨Z1474,Z5189,Z1474,Z1474⟩,⟨Z2156,(R Z5981 u68 68),Z2156,Z2156⟩,⟨Z2965,(R Z6840 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z761,Z4732,Z7646,Z761⟩,⟨(R u96 Z1608 96),Z5371,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),(R Z6252 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u57 57),(R Z7122 u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z1090 u81 81),Z4946,Z7769,(R Z1090 u81 81)⟩,⟨Z1837,Z5645,Z1837,Z1837⟩,⟨(R u112 Z2428 112),(R Z6508 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,(R Z7233 u74 74),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3454,(R (R Z7256 u74 74) u125 125),(R u65 Z129 65)⟩,⟨(R u82 Z1139 82),Z4977,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5698,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2472 112),Z6592,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z375 u6 6),Z3663,Z7355,(R Z375 u6 6)⟩,⟨Z1372,Z5067,Z1372,Z1372⟩,⟨(R u48 Z2035 48),Z5827,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2769,(R (R Z6778 u68 68) u125 125),Z2769,Z2769⟩⟩,⟨⟨Z650,Z3860,(R Z7487 u125 125),Z650⟩,⟨(R (R Z1517 u89 89) u125 125),Z5253,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨Z2204,(R Z6104 u74 74),Z2204,Z2204⟩,⟨Z3009,(R (R Z6873 u68 68) u125 125),Z3009,Z3009⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4854,Z7676,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u96 Z1651 96),Z5416,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2328,Z6312,Z2328,Z2328⟩,⟨(R Z3205 u125 125),(R Z7162 u125 125),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3517,(R (R Z7277 u74 74) u125 125),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u119 Z1189 119),Z4999,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1927,Z5723,Z1927,Z1927⟩,⟨(R u113 Z2515 113),(R Z6652 u125 125),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3706,Z7378,Z475⟩,⟨(R Z1408 u89 89),Z5122,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2073 112),Z5862,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2828 119),(R Z6809 u68 68),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z670,Z3879,(R Z7583 u89 89),Z670⟩,⟨(R u96 Z1549 96),Z5280,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2231,(R Z6176 u74 74),Z2231,Z2231⟩,⟨(R Z3049 u115 115),(R (R Z7052 u74 74) u125 125),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z4911,(R Z7703 u89 89),(R (R Z985 u81 81) u115 115)⟩,⟨(R u2 Z1730 2),Z5499,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2352 48),Z6404,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7190 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3559,Z7304,(R u70 Z293 70)⟩,⟨(R u96 Z1229 96),Z5017,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u70 Z1963 70),Z5749,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2674,(R Z6733 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z551,Z3764,Z7425,Z551⟩,⟨(R u96 Z1444 96),Z5160,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2130,Z5943,Z2130,Z2130⟩,⟨(R u119 Z2870 119),(R Z6827 u68 68),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z736,Z4124,(R Z7633 u89 89),Z736⟩,⟨(R u32 Z1580 32),Z5334,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2259 48),(R Z6212 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,Z7105,Z3103,Z3103⟩⟩,⟨⟨Z1042,Z4934,Z7739,Z1042⟩,⟨Z1809,Z5558,Z1809,Z1809⟩,⟨(R u112 Z2390 112),Z6468,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R Z7220 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z336,Z3617,Z7336,Z336⟩,⟨Z1311,Z5046,Z1311,Z1311⟩,⟨(R u119 Z2006 119),Z5784,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6755 u68 68) u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z3827,Z7451,(R (R Z613 u68 68) u74 74)⟩,⟨Z1479,Z5196,Z1479,Z1479⟩,⟨Z2164,(R (R Z5987 u68 68) u89 89),Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6845 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z768,Z4743,Z7652,Z768⟩,⟨(R u32 Z1629 32),Z5375,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2303,Z6268,Z2303,Z2303⟩,⟨(R Z3131 u57 57),Z7128,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1095,Z4950,Z7774,Z1095⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R u112 Z2432 112),(R Z6528 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3425,(R (R Z7238 u74 74) u89 89),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39944 ok39944)
