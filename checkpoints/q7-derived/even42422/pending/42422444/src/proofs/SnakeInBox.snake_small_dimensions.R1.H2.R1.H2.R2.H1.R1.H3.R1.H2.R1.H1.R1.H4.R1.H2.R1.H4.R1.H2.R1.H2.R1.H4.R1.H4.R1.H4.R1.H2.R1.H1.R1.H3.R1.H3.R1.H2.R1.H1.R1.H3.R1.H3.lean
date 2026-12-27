import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s40228 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3162411) (lf 2113540) (lf 2113540)) (node (lf 819750800968704134) (lf 8043681221830785957916) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 7305586267904576503816) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 7748371185964799000602) (lf 1712289) (lf 1712289))) (node (node (lf 5167521797) (lf 3309929) (lf 5167521797) (lf 5167521797)) (node (lf 97318524477583) (lf 7379472340983537303592) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 6124985643284297842702) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 8707745998485074772004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248516) (lf 6346391609265000529936) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655833) (lf 725162012908371982) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 8781713106670514438158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 1071947978564812838) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069845) (lf 8043555118842196099096) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056831) (lf 909818394999078950) (lf 1056831) (lf 1056831)) (node (lf 121510733439131) (lf 8781695095570539806740) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 8781713144053909782610) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 6715389548831227346974) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 7305649318299359805448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 7453367395972985421850) (lf 15638257863) (lf 15638257863))) (node (node (lf 1216014782356914191) (lf 3482023) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3288670225) (lf 8043699245025388494892) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 7453178238191565750286) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368015970476) (lf 9224281854147646013476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419859607) (lf 6715389541134645952528) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622809) (lf 747686058761961492) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 693635714260353044) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710125068344) (lf 8707809066472044118084) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 1044943976006484038) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 693636813771980822) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 8043591150937750011934) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634058124478226456770) (lf 7305793433487435923464) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789404841) (lf 8707773014585280905242) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957263) (lf 3441021) (lf 5435957263) (lf 5435957263)) (node (lf 1523892) (lf 8043744288718243676218) (lf 1523892) (lf 1523892)) (node (lf 7583965201) (lf 9224110705267177717774) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 7305793449980110340134) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 7527091316375616405520) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107771) (lf 945844442500841494) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 8560036929110215540756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045110511911098) (lf 909835984165224518) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 270367) (lf 7379472334386467536924) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 115457378910290) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826911) (lf 8707610882799672016918) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 9740205152083120300036) (lf 3539287) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103365905588388) (lf 8043681222930297585694) (lf 103365905588388) (lf 103365905588388)) (node (lf 121509793849541) (lf 9224281838754483224584) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726091) (lf 1071941381495046170) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 7600743184681767469072) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163456660) (lf 725157614459142152) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1522266157846528083) (lf 882783600075374606) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107241) (lf 8560199068592405823526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1270064576834273307) (lf 6862891440528599253016) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341791) (lf 1071945232335880218) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 8707754996888236507156) (lf 14564270233) (lf 14564270233)) (node (lf 139104999932092) (lf 8707809069770579001418) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 99517145063557) (lf 6863008536317934354460) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023109831) (lf 5534689829625983565832) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826975) (lf 8707809041183276679190) (lf 1826975) (lf 1826975)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 8043708243428550230044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 6125012661583527231496) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 738675009069023258) (lf 1876163) (lf 1876163))) (node (node (lf 5167620101) (lf 3309933) (lf 5167620101) (lf 5167620101)) (node (lf 131404458745999) (lf 8043618178033072422952) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 8559955861018387841038) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 7453376408669798318116) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447000599) (lf 7526983229984559317008) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 882794047180668942) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785941) (lf 1125977980356427790) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 7748524331441874059332) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280084) (lf 7379517368183718068248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 1071947981584711718) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 1062930883705405460) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 9224444009022999085138) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 8855211861385427648542) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 8707601867903835865096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 7527091332868290822190) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 8781343811501069385742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 945846089486581796) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13745439023113) (lf 7600833256674315042832) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624193450011) (lf 945844442366623764) (lf 67624193450011) (lf 67624193450011)) (node (lf 119311441748119) (lf 7305649324896429572116) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712016057) (lf 8707908145663846449220) (lf 16712016057) (lf 16712016057))) (node (node (lf 86441664369572614550798350) (lf 7822131141761518780444) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 42336097181701) (lf 1126008769299300422) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241869853) (lf 7305649325995941199894) (lf 6241869853) (lf 6241869853)) (lf 3211535))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 19998916652) (lf 7379535385880762466334) (lf 19998916652) (lf 19998916652)) (node (lf 8634058124478159274122) (lf 8781532959386884407304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803273) (lf 8560235090792355086362) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864357) (lf 7600977402648716738632) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448465) (lf 7748380186566983991310) (lf 14027448465) (lf 14027448465)) (node (lf 16040911055) (lf 8707745999584586399782) (lf 16040911055) (lf 16040911055))) (node (node (lf 6789122479188201341064) (lf 7527172381168909221904) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107741) (lf 88520753315862) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 9224119715764967358484) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 945864781184254022) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319071) (lf 7895981168451274506268) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 129753177555052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054863) (lf 7748515298953851863062) (lf 6376054863) (lf 6376054863)) (lf 3490073))) (node (node (node (lf 6198790635083801870468) (lf 3539291) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129754989961380) (lf 8043708244528061857822) (lf 129754989961380) (lf 129754989961380)) (node (lf 130306960629957) (lf 945830696323792904) (lf 130306960629957) (lf 130306960629957)) (node (lf 1126030764565946570) (lf 7305658340891777351716) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 10182981059645553156100) (lf 5829873768000938803216) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639127) (lf 738678858701897736) (lf 12416639127) (lf 12416639127)) (node (lf 119860996235458) (lf 9224263827654508593166) (lf 119860996235458) (lf 119860996235458)) (node (lf 132507057856689) (lf 9224281855247157641254) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 882795697723179044) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978075) (lf 7748542319452104507412) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056415) (lf 8707908148962381332554) (lf 2056415) (lf 2056415))) (node (node (lf 1026919682362613892) (lf 7379535384781250838556) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 7231790284410349322248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 761937) (lf 8707908120375079010326) (lf 761937) (lf 761937)) (lf 3260709)))) (node (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 9150566931048665137180) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 7748326140072920563720) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7453232287984164061210) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006484530069508) (lf 3244399) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 1071961176731410574) (lf 7527055302971760164908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967751) (lf 6051207674188580175886) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 8781541981979301953572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047979033067543) (lf 8855148803294062952464) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 1044923633766301710) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573217476) (lf 6125012668180596998164) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2039991) (lf 9224263857341322543172) (lf 2039991) (lf 2039991))) (node (node (lf 990879889489084564) (lf 8043708241229526974488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548473) (lf 945863684692525124) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 1125981278891311124) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 1126027458379677800) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 7379481342685233922078) (lf 101716168319113) (lf 101716168319113)) (node (lf 181424653697099) (lf 7231871349203642138632) (lf 181424653697099) (lf 181424653697099)) (node (lf 1908841) (lf 7748524308352129875994) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686381) (lf 8043708253324154880046) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 7231862345302922264590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 1044925281288912932) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 48929945346057) (lf 9297933711458680799248) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845873339) (lf 88520619098132) (lf 16845873339) (lf 16845873339)) (node (lf 14967038163) (lf 8707601874500905631764) (lf 14967038163) (lf 14967038163)) (node (lf 68727731871803) (lf 8781713136357328388164) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 122608365592731) (lf 9150296715071022415900) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459212463588810756) (lf 1071967772794011722) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14832853205) (lf 8707601875600417259542) (lf 14832853205) (lf 14832853205)) (lf 3457297))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 40133852209157) (lf 40133852209157)) (node (lf 368677) (lf 7896044219945569435678) (lf 368677) (lf 368677)) (node (lf 5167996997) (lf 7748524298456525225992) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052579048063176) (lf 9224317877447106904090) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 936836693155233928) (lf 878304192522305566) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299797) (lf 8043744299713359953998) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948553) (lf 747675611254013966) (lf 16174948553) (lf 16174948553)) (node (lf 8855513644349823500462) (lf 7453376409769309945894) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7969822190145161560200) (lf 7896125277042280857616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 882794047985975322) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 8560172037099036901396) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 9224416980828165046342) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 6715398554930970476572) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 6051171642093026263048) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 7453376400973216923670) (lf 14967070927) (lf 14967070927)) (lf 3293467))) (node (node (node (lf 7379454317793767399558) (lf 3440993) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4228243495) (lf 8043735266125826129950) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472298815690) (lf 1044909888126124040) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129722466349) (lf 8707610890496253411364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626117) (lf 6862891436130552741904) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292327) (lf 909815644542287880) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 8560235084195285319694) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367650955440) (lf 945847188998209574) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 837756402579759242) (lf 7600770210677578252312) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292319) (lf 1044925284308811812) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 909808496374530068) (lf 67626072694859) (lf 67626072694859)) (node (lf 137454927200446) (lf 9224434997425697816650) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 1324087980348211239) (lf 7896044218846057807900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453701) (lf 8559955857719852957704) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 1062931983217033238) (lf 1827033) (lf 1827033)) (lf 3211559)))) (node (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 89464347826477860678582280) (lf 6862945487022662680606) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 693629117190586376) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 8781397861293667696666) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3375473) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719401) (lf 8043618180232095678508) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 6051225688587089690638) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 8560199067492894195748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532423) (lf 7379454313390888255504) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 1125988427059118094) (lf 12416622745) (lf 12416622745)) (node (lf 990909030104334484) (lf 7748326146669990330388) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1761463) (lf 8781560013969997512772) (lf 1761463) (lf 1761463))) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 107762944999492) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675210) (lf 7453178242589612261398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 1126030756914561134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 8855220868584682405918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113813212455051) (lf 8707610875103090622472) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361844068098120) (lf 891797396399898650) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7600842271574514024582) (lf 3219847) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8855234388183685070992) (lf 7896107283534492270646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 8560027918612425900046) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 9224434976534976888868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84626873552489231146975240) (lf 7600842263873569800208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004373065261210) (lf 747686058896179222) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430134423) (lf 7231871355800711905300) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 9224444001326417690692) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627843104918) (lf 8855193845887406506012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 1062964971585765458) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 7231871356900223533078) (lf 14832804045) (lf 14832804045)) (lf 3227925))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703013) (lf 9297996769550045495326) (lf 3288703013) (lf 3288703013)) (node (lf 6241755205) (lf 7748542312855034740744) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052579047833768) (lf 9224416956638909235226) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 15944596496389) (lf 6198790635077291409424) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622741) (lf 107762945105988) (lf 12416622741) (lf 12416622741)) (node (lf 50033618231379) (lf 7748515294555805351950) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946225) (lf 8781541983078813581350) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 50031738724379) (lf 8043744265628499492880) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 945844442769276954) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 9224254823753788719124) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 1071965570750857286) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1315079681179164676) (lf 7822203199355556839452) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179226167328839) (lf 7748272096877392019464) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827031) (lf 9224263832052555104278) (lf 1827031) (lf 1827031)) (lf 3522845))) (node (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 7449600047) (lf 9150566932148176764958) (lf 7449600047) (lf 7449600047)) (node (lf 44535523139655) (lf 1071931485890396168) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329504812) (lf 7305793448880598712356) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 810733705035423876) (lf 7895909104260166680592) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1499303) (lf 1071945231127920648) (lf 1499303) (lf 1499303)) (node (lf 64327672045637) (lf 9224317870850037137422) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007699) (lf 9224416963235979001894) (lf 1007699) (lf 1007699))) (node (node (lf 981886983952621706) (lf 6641584554839210524696) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564831) (lf 90170758955044) (lf 1564831) (lf 1564831)) (node (lf 104576584825608357357961242) (lf 8781596016378737475604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 8707908153360427843666) (lf 3162371) (lf 3162371))) (node (node (lf 161631833538599) (lf 9297996768450533867548) (lf 161631833538599) (lf 161631833538599)) (node (lf 57730333745221) (lf 9224038644374604775432) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810641) (lf 6125057707475405668378) (lf 1810641) (lf 1810641)) (lf 3424553))))) (node (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 7600977378459460927516) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 7453160220494521352200) (lf 119310502125765) (lf 119310502125765)) (node (lf 999920078052524192) (lf 8560027925209495666714) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 3020136465) (lf 3342697) (lf 3020136465) (lf 3020136465)) (node (lf 131403519221927) (lf 7527046293573482151976) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 7231790287708884205582) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 8781532974780047196196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 6420178585559972954128) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 725164211931660302) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 1062927585170522126) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 9224443984833743274022) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878299) (lf 7379481339386699038744) (lf 4093878299) (lf 4093878299)) (node (lf 499761) (lf 945847192018108454) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 1044916485195890708) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 1062964968565866578) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 6862963501421172195358) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 7453223270889304653832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 7748515301152875118618) (lf 15638257831) (lf 15638257831))) (node (node (lf 1216014783430656015) (lf 3506545) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703057) (lf 9298077842039919706156) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491847) (lf 7748326143371455447054) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298226494919463764140) (lf 8560235096289913225252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870386017198214) (lf 6862963493724590800912) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 882794047583322132) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656897046) (lf 9224065672569438814228) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 13872528070709319761976) (lf 8781596042767016542276) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52231030431771) (lf 7379409283991684235292) (lf 52231030431771) (lf 52231030431771)) (node (lf 1663171) (lf 1062958374515998790) (lf 1663171) (lf 1663171)) (node (lf 6241869909) (lf 9224065673668950442006) (lf 6241869909) (lf 6241869909)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3490121) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 6863008537417445982238) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8043708269824413548682) (lf 7453367386077380771848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608430249) (lf 8781559990880253329434) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (node (lf 1523894) (lf 8855419042361449857082) (lf 1523894) (lf 1523894)) (node (lf 14027448525) (lf 7231871352502177021966) (lf 14027448525) (lf 14027448525)) (node (lf 16040943823) (lf 7453367402570055188518) (lf 16040943823) (lf 16040943823))) (node (node (lf 119307280507029) (lf 7896026197850478526480) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 1044923634303172630) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 8707610881700160389140) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 9224281872839343685702) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 7527046286976412385308) (lf 270365) (lf 270365)) (node (lf 8412670172896167502018) (lf 1071984265468428392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 747680009300525078) (lf 6376087639) (lf 6376087639)) (lf 3408153))) (node (node (node (lf 9740205152083657170948) (lf 3359067) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965025444) (lf 7600977379558972555294) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 8560235080896750436360) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 9224443978236673507354) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182836931263069331460) (lf 7822104113566684741648) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1499191) (lf 725160912994074632) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 9224254820455253835790) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 8707773021182350671910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1270064576834289691) (lf 7526974227183351070744) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309023) (lf 88521021751322) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 8781541973183208931348) (lf 16711884953) (lf 16711884953)) (node (lf 1139548160517701820) (lf 8781596046065551425610) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 810742502202318980) (lf 7822239228152575868956) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486173319) (lf 5682263782215928414216) (lf 127007486173319) (lf 127007486173319)) (node (lf 778333) (lf 8781596017478249103382) (lf 778333) (lf 778333)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 7231817306008113594376) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 9224110711864247484442) (lf 1925351) (lf 1925351))) (node (node (lf 5167751197) (lf 3342701) (lf 5167751197) (lf 5167751197)) (node (lf 855780697969049742) (lf 9150666016837537234984) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 8781316789903305113614) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823917) (lf 7748524313849688014884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 7600770206279531741200) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 891801246435426318) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 5682272796012252938260) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 8707755023276515573828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386186389) (lf 8043618169236979400728) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564857) (lf 1125991177113255974) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 9224434967738883866644) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 1126015363751772242) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 9297933719155262193694) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8781388844198808289288) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 882790197145141274) (lf 1892551) (lf 1892551))) (node (node (lf 113810124955787) (lf 3408249) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686383) (lf 7600878309163263246382) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 693632415725469710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 201218144985166) (lf 9224317882944665042980) (lf 201218144985166) (lf 201218144985166))) (node (node (lf 31337759301653) (lf 7822194185559232315408) (lf 31337759301653) (lf 31337759301653)) (node (lf 8254873627) (lf 1044923634168954900) (lf 8254873627) (lf 8254873627)) (node (lf 14564384967) (lf 7453223277486374420500) (lf 14564384967) (lf 14564384967)) (node (lf 136904768684216) (lf 8781695121958818873412) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 86441664369572614550765582) (lf 7895918118056491204636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 945866983227408458) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 7453223278585886048278) (lf 8389369941) (lf 8389369941)) (lf 3244303))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 7527109338470707314718) (lf 19998916654) (lf 19998916654)) (node (lf 1679437) (lf 882780301540491272) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 8707809043382299934746) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114908697059465) (lf 878288799225069596) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 8855355999663247949896) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 8560036925811680657422) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 8781532975879558823974) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969714099905612644488) (lf 7600959357463881646096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107381) (lf 1125988427595989014) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 7305793440084505690132) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019293) (lf 9224317901636362715206) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319069) (lf 8043555121041219354652) (lf 1319069) (lf 1319069)) (node (lf 8412670172895966150788) (lf 1126029660020228204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 8560172038198548529174) (lf 6376054815) (lf 6376054815)) (lf 3522841))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877965025444) (lf 8855364983772758523934) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 9224317867551502254088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7453232293481722200100) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 6346382602065745772560) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515703) (lf 747686057956655112) (lf 1515703) (lf 1515703)) (node (lf 119861130453186) (lf 7748542316153569624078) (lf 119861130453186) (lf 119861130453186)) (node (lf 1085498367919587536) (lf 8560235097389424853030) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102815008776331) (lf 6420178589958019465240) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325087) (lf 891802896977936420) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905947) (lf 8560199058696801173524) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056383) (lf 1044946172009840714) (lf 2056383) (lf 2056383))) (node (node (lf 1026919682631049348) (lf 7527109337371195686940) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 7305577260705321746440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1056849) (lf 8781695096670051434518) (lf 1056849) (lf 1056849)) (lf 3309861)))) (node (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 57727112241161) (lf 9298140883638609985564) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 8559982879317617229832) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 7748380193164053757978) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530167812) (lf 3285391) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 8781505959783715618958) (lf 8855220876281263800364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 7748308128972945932302) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 891802893958037540) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252047979033116695) (lf 9297870661063897497616) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 1062938032275816462) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 7231817312605183361044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16711868599) (lf 7748542345840383574084) (lf 16711868599) (lf 16711868599))) (node (node (lf 990895282853224602) (lf 8855419023669752184856) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548465) (lf 1044942876494856260) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 6051225692985136201750) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 1071986461471785068) (lf 3449251) (lf 3449251)))) (node (node (node (lf 882795696851320965) (lf 3342661) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128105521160357) (lf 7600842271570151194654) (lf 128105521160357) (lf 128105521160357)) (node (lf 181425459003467) (lf 7305658325498614562824) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642313) (lf 8560181047596826542106) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879653521) (lf 9150512897748741242926) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 7305649321597894688782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 201218077605934) (lf 9224416962136467374116) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 31337759285257) (lf 6715398548333900709904) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325083) (lf 1125988427461771284) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631447) (lf 8781388850795878055956) (lf 122609976631447) (lf 122609976631447)) (node (lf 8255135803) (lf 1062957271984472132) (lf 8255135803) (lf 8255135803))) (node (node (lf 122606218043535) (lf 9297870667660967264284) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463857246212) (lf 111061479882826) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14832853197) (lf 8781388851895389683734) (lf 14832853197) (lf 14832853197)) (lf 3490065))) (node (node (node (lf 40134925950981) (lf 3457359) (lf 40134925950981) (lf 40134925950981)) (node (lf 7315234853) (lf 8043618172535514284062) (lf 7315234853) (lf 7315234853)) (node (lf 6241755211) (lf 8781541966586139164680) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052579048063144) (lf 8707908122574102265882) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 936845490254913678) (lf 927848737299611694) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 64324987297813) (lf 88519813898248) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 9224119712466432475150) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 7748524314949199642662) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 9298077826646756917264) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 891801247240732698) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 8707745989688981749780) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 8781713137456840015942) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 6862972507520915324956) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 6124958618387998687240) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827035) (lf 8707754997987748134934) (lf 1827035) (lf 1827035)) (lf 3326235))) (node (node (node (lf 7379454317793767399556) (lf 3473761) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154436111) (lf 9298113863140357341214) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464516) (lf 9224416946743304585224) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 8781397866791225835556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670533) (lf 7379400270195359711248) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292311) (lf 945844441561317384) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158293) (lf 8707809036785230168078) (lf 64327135158293) (lf 64327135158293)) (node (lf 1085497268139327664) (lf 9224317884044176670758) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 981871590655615114) (lf 8043492068447412797464) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564855) (lf 1062939682818326564) (lf 1564855) (lf 1564855)) (node (lf 50033349713947) (lf 9224281845351552991252) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 1071967769774112842) (lf 1056893) (lf 1056893))) (node (node (lf 1324087980348211239) (lf 8043618171436002656284) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 8707529810309797806088) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 9224434968838395494422) (lf 1827025) (lf 1827025)) (lf 3227943)))) (node (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 7600815249972386922526) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 9224065665972369047560) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070777794724) (lf 747682208323780634) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 43433863553039) (lf 3408241) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 7527172396562072010796) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 6125012664882062114830) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 8707773020082839044132) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782210711) (lf 7600815242275805528080) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 725162013311025172) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573102740) (lf 8559982885914686996500) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 15503909047) (lf 909834884653596740) (lf 15503909047) (lf 15503909047))) (node (node (lf 34636696870935) (lf 6420178592157042720796) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 1126007669787672644) (lf 1450145) (lf 1450145)) (node (lf 8191345281055680184474) (lf 7748326147769501958166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 9297942726354516951070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129207314784459) (lf 8781397851398063046664) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551554600) (lf 9224263834251578359834) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 12550856885) (lf 8043681238323460374586) (lf 12550856885) (lf 12550856885)) (node (lf 5436465169) (lf 8707601871202370748430) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058063) (lf 1071946879053185060) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252200188107210772) (lf 8043564121643404345360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 882794047717539862) (lf 4094124085) (lf 4094124085)) (node (lf 14967038151) (lf 7305658332095684329492) (lf 14967038151) (lf 14967038151)) (node (lf 16846250171) (lf 1126007667170377796) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104910) (lf 6420241642551826022428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 1071972170840522834) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 7305658333195195957270) (lf 16980353237) (lf 16980353237)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234853) (lf 7527172388865490616350) (lf 7315234853) (lf 7315234853)) (node (lf 7315497029) (lf 8560199052099731406856) (lf 7315497029) (lf 7315497029)) (node (lf 9150666052578913616040) (lf 8781713113267584204826) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 29139004497941) (lf 6346364587667236257808) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058213) (lf 108862456733766) (lf 12685058213) (lf 12685058213)) (node (lf 5839167571) (lf 8560172033800502018062) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991998988336) (lf 891803993469665318) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 945840592800858138) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 7453376399873705295892) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 9224444002425929318470) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1315079681447600132) (lf 8043564128240474112028) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118211393167559) (lf 8559928836122088685576) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 909809595886157846) (lf 14967038111) (lf 14967038111)) (lf 3359007))) (node (node (node (lf 111061010333835) (lf 3178857) (lf 111061010333835) (lf 111061010333835)) (node (lf 7449468943) (lf 9298140884738121613342) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139599) (lf 9224443968341068857352) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639378441399271468) (lf 7453367401470543560740) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954848893111279748) (lf 8043483056850111528976) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1499287) (lf 88519813791752) (lf 1499287) (lf 1499287)) (node (lf 51132995510293) (lf 8781695092272004923406) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 8781713119864653971494) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 8855193843688383250456) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 1125990077601628196) (lf 516157) (lf 516157)) (node (lf 104576584825608357357895706) (lf 945837293393559572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 8781695129655400267858) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 7527172387765978988572) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 5682272789415183171592) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 7231862351899992031258) (lf 1810593) (lf 1810593)) (lf 3457321))))) (node (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 7822338307344378200092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 7748308125674411048968) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 8707601877799440515098) (lf 1892581) (lf 1892581))) (node (node (lf 5167620113) (lf 3178861) (lf 5167620113) (lf 5167620113)) (node (lf 131403519221903) (lf 7379481348182792060968) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 7305577264003856629774) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 882795694703280164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650343447) (lf 6862900443329807499280) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 738678859104550926) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530389) (lf 9224434964440348983310) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 1125991174495961126) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361947) (lf 7600842268271616311320) (lf 6241361947) (lf 6241361947)) (node (lf 466993) (lf 1044926383820439590) (lf 466993) (lf 466993)) (node (lf 121510733373595) (lf 9224416953340374351892) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 9224435001823744327762) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 7527046288075924013086) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 7748371176069194350600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 8560172040397571784730) (lf 1958119) (lf 1958119))) (node (node (lf 1216014783430770703) (lf 3539313) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702701) (lf 8043744281021662281772) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 8559982882616152113166) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007367613317292) (lf 8707809048879858073636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419851398) (lf 7379472327789397770256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124059) (lf 891801246838079508) (lf 4094124059) (lf 4094124059)) (node (lf 119311441748167) (lf 6125057704176870785044) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 945863681672626244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 7526983236581629083676) (lf 34636696838159) (lf 34636696838159)) (node (lf 1728707) (lf 1071965573770756166) (lf 1728707) (lf 1728707)) (node (lf 6241869901) (lf 6125057705276382412822) (lf 6241869901) (lf 6241869901)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 3959808045) (lf 7379517371482252951582) (lf 3959808045) (lf 3959808045)) (node (lf 8634004080183119200394) (lf 7748515291257270468616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 909811794909413402) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398537) (lf 3506557) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 7305658328797149446158) (lf 14027448521) (lf 14027448521)) (node (lf 16040943791) (lf 7748515307749944885286) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 8043600150440423374864) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 1062938032812687382) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 8781397857995132813332) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 8707809067571555745862) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 7600833263271384809500) (lf 270361) (lf 270361)) (node (lf 7822338331541218279556) (lf 127554154299496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 9224119716864478986262) (lf 6376087631) (lf 6376087631)) (lf 3424537))) (node (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 129754184655012) (lf 8043699237328807100446) (lf 129754184655012) (lf 129754184655012)) (node (lf 130306960629963) (lf 8707809033486695284744) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943819) (lf 1125984577426194458) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046451145187332) (lf 7895891089861657165840) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1396149973103861782) (lf 725162012505718792) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 981902380739748034) (lf 7453376396575170412558) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507192074417) (lf 8781559997477323096102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102814874558603) (lf 7822122132363240767512) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 1125988427864424474) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 891794097865015316) (lf 1794139) (lf 1794139)) (node (lf 139104060407996) (lf 945866980207509578) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1026919682631073957) (lf 7896026204447548293148) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 6051198663690790535176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 778329) (lf 945838392905187350) (lf 778329) (lf 778329)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 8043744272225569259548) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 7305604282303086018568) (lf 119310502125705) (lf 119310502125705)) (node (lf 128658297356482) (lf 7231871359099246788634) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 1206988891270283268) (lf 3162479) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 1071961176731410598) (lf 9298239969427482083368) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405666967755) (lf 666610817961197582) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091597) (lf 8560181053094384680996) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252030385236410391) (lf 7895918111459421437968) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 909815644944941070) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 6124994653782087483412) (lf 119311307415701) (lf 119311307415701)) (node (lf 2040039) (lf 8781541999571487998020) (lf 2040039) (lf 2040039))) (node (node (lf 121506572230805) (lf 7527172385566955733016) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564849) (lf 891820489163980868) (lf 1564849) (lf 1564849)) (node (lf 138003676356811) (lf 1071938082960162836) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326211) (lf 1062977063193772136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 6715398556030482104350) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 738665113464373256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 9224254827052323602458) (lf 1892519) (lf 1892519))) (node (node (lf 113810124955783) (lf 3424633) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 8043618181331607306286) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 9224065669270903930894) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 201218144985134) (lf 8707908128071660404772) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 48929945346069) (lf 7895981161854204739600) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751533025091610) (lf 1062938032678469652) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441649815) (lf 7748371182666264117268) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1044942873474957380) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 8043492070646436053020) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953868503918762827780) (lf 1044946175029739594) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8389369933) (lf 7748371183765775745046) (lf 8389369933) (lf 8389369933)) (lf 3293455))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 5436448843) (lf 9224254817156718952456) (lf 5436448843) (lf 5436448843)) (node (lf 132506789159081) (lf 8781596019677272358938) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559503) (lf 878304192388087836) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661720085) (lf 9298077857433082495048) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948557) (lf 8707610878401625505806) (lf 16174948557) (lf 16174948557)) (node (lf 131407143362735) (lf 882796794214907942) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7969822190145161576596) (lf 7600977371862391160848) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 738678859909857306) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 7453367392674450538516) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019261) (lf 8707908146763358076998) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319065) (lf 8855211860285916020764) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 130852689182830) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 882787998121885718) (lf 6375989279) (lf 6375989279)) (lf 3244315))) (node (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 9150512888952648220702) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 8707908112678497615880) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 7748380198661611896868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 6420169578360718196752) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 882794046778015752) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 909805197839646734) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 8707809049979369701414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 120409073901723) (lf 6862900447727854010392) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564859) (lf 909817295487451172) (lf 1564859) (lf 1564859)) (node (lf 52232909840411) (lf 8707773011286746021908) (lf 52232909840411) (lf 52232909840411)) (node (lf 1958111) (lf 9224416983027188301898) (lf 1958111) (lf 1958111))) (node (node (lf 1368103) (lf 7600896313666168111132) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 7453151213295266594824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106390194915959185433296928) (lf 1044917584707518486) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326245)))) (node (node (node (node (lf 1409359877) (lf 3473723) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 6346436652957855711262) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 8707556831907562078216) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 8560036932408750424090) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3309935) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9297942734051098345516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967695) (lf 8559964868217642598414) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 9224263839749136498724) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 6346436645261274316816) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 1071945231530573838) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217428) (lf 7305604288900155785236) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1892567) (lf 8560199085085080240196) (lf 1892567) (lf 1892567))) (node (node (lf 990895282853224596) (lf 9298239960631389061144) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548449) (lf 1062957275004371012) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 7231817313704694988822) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 9224444023316650246252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 7822203200455068467230) (lf 128104447385737) (lf 128104447385737)) (node (lf 181425459019851) (lf 7453232278088559411208) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642281) (lf 8707755000186771390490) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 3539321) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686377) (lf 9298086850338686091310) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 7453223274187839537166) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 8781713118765142343716) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945329673) (lf 7379481334988652527632) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845889723) (lf 725164212468531222) (lf 16845889723) (lf 16845889723)) (node (lf 14430134471) (lf 738671710534139924) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 9224434994127162933316) (lf 16980598971) (lf 16980598971))) (node (node (lf 7010483411371519295630) (lf 6862945485923151052828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111747322053) (lf 1126010968322555978) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 738672810045767702) (lf 16980353243) (lf 16980353243)) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 22541666230281) (lf 22541666230281)) (node (lf 499757) (lf 8855274911780210950174) (lf 499757) (lf 499757)) (node (lf 7315497035) (lf 891787500795248648) (lf 7315497035) (lf 7315497035)) (node (lf 8855486620552901755048) (lf 8781695098869074690074) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 936845490254913672) (lf 5756068777307456864272) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11363716799950966136868) (lf 88520216551438) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948497) (lf 7305793436785970806798) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 8560181054193896308774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 32437673631771) (lf 7822347307946563190800) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 909815645750247450) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 8781532965983954173972) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1062958371496099910) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179225630408775) (lf 7231763262812585050120) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070879) (lf 8781541974282720559126) (lf 14967070879) (lf 14967070879)) (lf 3391773))) (node (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 7449468967) (lf 8043744273325080887326) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472298815684) (lf 1062924286635638792) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1639378441600868428) (lf 747687705881919524) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117110136348821) (lf 7600761199080276983824) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564855) (lf 1044923633363648520) (lf 1564855) (lf 1564855)) (node (lf 64327403610181) (lf 8781596013080202592270) (lf 64327403610181) (lf 64327403610181)) (node (lf 1007733) (lf 8707908129171172032550) (lf 1007733) (lf 1007733))) (node (node (lf 981886983952629915) (lf 6346436649659320827928) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 1071946878649925665) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694811) (lf 8560235087493820203028) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 9224444004624952574026) (lf 1056889) (lf 1056889))) (node (node (lf 161631296618535) (lf 8855274910680699322396) (lf 161631296618535) (lf 161631296618535)) (node (lf 40136939708425) (lf 8781316786604770230280) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1071939182471790614) (lf 1826977) (lf 1826977)) (lf 3309863)))) (node (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 8043537107742221467678) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 6125057697579801018376) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 9224119719063502241818) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 3441009) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 7600977387255553949740) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 7231817309306648477710) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298240007368016167084) (lf 8781559996377811468324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 819742003801809030) (lf 9297915697060171284496) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416524441) (lf 725164212334313492) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 8707556838504631844884) (lf 1761367) (lf 1761367)) (node (lf 136354878636214) (lf 9224281871739832057924) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 52228882915351) (lf 52228882915351)) (node (lf 855787295642878112) (lf 909835987185123398) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9224371956933029675162) (lf 8707556839604143472662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 6862999530218191224862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410282221707) (lf 747672312719130632) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 7748542322750639390746) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1140973577) (lf 3391869) (lf 1140973577) (lf 1140973577)) (node (lf 12483739828) (lf 8043699252721969889338) (lf 12483739828) (lf 12483739828)) (node (lf 5436448785) (lf 8781388847497343172622) (lf 5436448785) (lf 5436448785)) (node (lf 132507192058031) (lf 9224443983734231646244) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84628054252200188107210760) (lf 7822230214356251344912) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 891801246972297238) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 7453232284685629177876) (lf 122609976533143) (lf 122609976533143)) (node (lf 16846119099) (lf 8560199086184591867974) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843072142) (lf 6641602571436743295004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907571875973) (lf 115456506216481) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832803997) (lf 7453232285785140805654) (lf 14832803997) (lf 14832803997)) (lf 3326229))) (node (node (node (lf 9740061028098951421956) (lf 3359063) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130304007577765) (lf 7600959365160463040542) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 8781559980984648679432) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 1062934182240288794) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 6420151563962208682000) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058197) (lf 111061479989322) (lf 12685058197) (lf 12685058197)) (node (lf 6107603027) (lf 8707745986390446866446) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279995991730552880) (lf 9224263840848648126502) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1270046982769180699) (lf 6198808653873847435288) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341815) (lf 1044923634571608090) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 7748524305053594992660) (lf 14564368537) (lf 14564368537)) (node (lf 139105000063196) (lf 1126008766682005574) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 99517413531813) (lf 6862999529118679597084) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 639585921662042120) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827023) (lf 9224281846451064619030) (lf 1827023) (lf 1827023)) (lf 3408159))) (node (node (node (lf 1946296325) (lf 3211625) (lf 1946296325) (lf 1946296325)) (node (lf 61026049777679) (lf 9298239963929923944478) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 1125974681821544456) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057873101) (lf 7748515306650433257508) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087519273109) (lf 9150287701274697891856) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292327) (lf 1125988426656464904) (lf 12819292327) (lf 12819292327)) (node (lf 64327672045589) (lf 1044913186661007374) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131093) (lf 1062940779310055462) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378261) (lf 7527046284777389129752) (lf 1946378261) (lf 1946378261)) (node (lf 516153) (lf 882796797234806822) (lf 516153) (lf 516153)) (node (lf 121510733439179) (lf 9224317874148572020756) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 1044950570056351826) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 7600959364060951412764) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 6051207670890045292552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777873) (lf 7305649328194964455450) (lf 1777873) (lf 1777873)) (lf 3506473))))) (node (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 1035927981128999046) (lf 8043699236229295472668) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 6051225685288554807304) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 8781388854094412939290) (lf 1925349) (lf 1925349))) (node (node (lf 5167751185) (lf 3244397) (lf 5167751185) (lf 5167751185)) (node (lf 131403384938639) (lf 7600842277067709333544) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 7453151216593801478158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 9224254832549881741348) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47830836387863) (lf 7379409277394614468624) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 747686058359308302) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 1071934784425279502) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 7453376426261984362564) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 4093878293) (lf 8043564126041450856472) (lf 4093878293) (lf 4093878293)) (node (lf 1056817) (lf 1062940782329954342) (lf 1056817) (lf 1056817)) (node (lf 122610245066955) (lf 8781713109969049321492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 1071972167820623954) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289447) (lf 8043555122140730982430) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 8560027915313891016712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 8707745992987516633114) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702697) (lf 7379517380278345973806) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 8707556835206096961550) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 8781596025174830497828) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 7527046280379342618640) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 909815645347594260) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 7231862348601457147924) (lf 14564384979) (lf 14564384979)) (node (lf 16712016089) (lf 9224317900536851087428) (lf 16712016089) (lf 16712016089))) (node (node (lf 52228882882575) (lf 7600770212876601507868) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 108862456627270) (lf 1613893) (lf 1613893)) (node (lf 8389369947) (lf 7231862349700968775702) (lf 8389369947) (lf 8389369947)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 19998818348) (lf 8043600158137004769310) (lf 19998818348) (lf 19998818348)) (node (lf 8634058123378647646346) (lf 8560172030501967134728) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108474212521) (lf 9224281848650087874586) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638464533) (lf 9298140900131284402234) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948559) (lf 7453232281387094294542) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 8560172046994641551398) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119307280490633) (lf 8043618164838932889616) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107757) (lf 1071945232067444758) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 747678909788897300) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084829) (lf 8781596043866528170054) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270353) (lf 7822194192156302082076) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1126027460996972648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087583) (lf 7305793441184017317910) (lf 6376087583) (lf 6376087583)) (lf 3473689))) (node (node (node (lf 92919001391241) (lf 3473755) (lf 92919001391241) (lf 92919001391241)) (node (lf 129754989985965) (lf 8855355976573503766558) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323589) (lf 8781596009781667708936) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250187) (lf 7231871364596804927524) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981059645284720644) (lf 8043465042451602014224) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639143) (lf 725164211529007112) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 891790799330131982) (lf 117661972979906) (lf 117661972979906)) (node (lf 132507191877809) (lf 909818391979180070) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120407060603019) (lf 7895909108658213191704) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 747687708901818404) (lf 12819325111) (lf 12819325111)) (node (lf 51133398212635) (lf 9224263830953043476500) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 9224317903835385970762) (lf 2056431) (lf 2056431))) (node (node (lf 1026915284316102788) (lf 8043600157037493141532) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 6124985639985762959368) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 778321) (lf 9224317875248083648534) (lf 778321) (lf 778321)) (lf 3227941)))) (node (node (node (node (lf 106661890015364) (lf 3391797) (lf 106661890015364) (lf 106661890015364)) (node (lf 57727112241189) (lf 8855419025868775440412) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 7453178234893030866952) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 7305658335394219212826) (lf 15906709733) (lf 15906709733))) (node (node (lf 1207006483456327684) (lf 3211631) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 1071953480082833550) (lf 6715398563727063498796) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858300559) (lf 9224038647673139658766) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 8707755005684329529380) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047977422454807) (lf 8043492064049366286352) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 945844441963970574) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 6051225691885624573972) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040023) (lf 891820486144081988) (lf 2040023) (lf 2040023))) (node (node (lf 846764701413228692) (lf 7896107267041817853976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564833) (lf 909834887673495620) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 9224443974938138624020) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 1071984262448529512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 6862972508620426952734) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486237360290627659) (lf 9224110701968642834440) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 7453376403172240179226) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 7600959373956556062766) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 6125057700878335901710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648379043718479918) (lf 8781695104366632828964) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 31337759301641) (lf 8043555114444149587984) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107355) (lf 1071945231933227028) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 8560027921910960783380) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615675) (lf 9224416979728653418564) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 8855148809891132719132) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459208065542299652) (lf 1062960573539254346) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369885) (lf 8560027923010472411158) (lf 8389369885) (lf 8389369885)) (lf 3440913))) (node (node (node (lf 40133315338245) (lf 3342667) (lf 40133315338245) (lf 40133315338245)) (node (lf 401453) (lf 7822257243650597011486) (lf 401453) (lf 401453)) (node (lf 59928551710789) (lf 7453376393276635529224) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 945840591928442906) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559497) (lf 981891931620196380) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325524299813) (lf 8855365006862502707272) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432081) (lf 8781397854696597929998) (lf 14027432081) (lf 14027432081)) (node (lf 16040714415) (lf 9224254833649393369126) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576584) (lf 7822338300747308433424) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 747686059164614682) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 7748515297854340235284) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 1044943972986585158) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319057) (lf 9297933718055750565916) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 137449758998644) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 9224254824853300346902) (lf 14967070935) (lf 14967070935)) (lf 3277083))) (node (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719399) (lf 9298086841542593069086) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697860) (lf 8781695088973470040072) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 8560036937906308562980) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136316053) (lf 6715317483540607893520) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 891801246032773128) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 9224281842053018107918) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919390896) (lf 8781596026274342125606) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073868939) (lf 7379409281792660979736) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819292335) (lf 945846092506480676) (lf 12819292335) (lf 12819292335)) (node (lf 67626341195803) (lf 8781559987581718446100) (lf 67626341195803) (lf 67626341195803)) (node (lf 1958079) (lf 1062960570519355466) (lf 1958079) (lf 1958079))) (node (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 7748299118475156291592) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 9224416954439885979670) (lf 1827037) (lf 1827037)) (lf 3162407)))) (node (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 6420223629252828135454) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 8781343808202534502408) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 8707610884998695272474) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3342703) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 7527109346167288709164) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 675618017215954958) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307497500845) (lf 7748542328248197529636) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615985488007) (lf 6420223621556246741008) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622761) (lf 88520216444942) (lf 12416622761) (lf 12416622761)) (node (lf 972894631594852500) (lf 7453178241490100633620) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1892535) (lf 8707773037675025088580) (lf 1892535) (lf 1892535))) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 1071964474259128388) (lf 1515697) (lf 1515697)) (node (lf 138003407790235) (lf 7305604289999667413014) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 1126029657402933356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 8043564129339985739806) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410416455883) (lf 7748380183268449107976) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 8781541976481743814682) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174406) (lf 3187075) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686353) (lf 8043618185729653817398) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 7748371179367729233934) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 1062939679798427684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48932092846101) (lf 7527055287578597376016) (lf 48932092846101) (lf 48932092846101)) (node (lf 16845856923) (lf 738678859641421846) (lf 16845856923) (lf 16845856923)) (node (lf 118211661586583) (lf 9224110708565712601108) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 1071964471239229508) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191075032088930599054) (lf 8043537106642709839900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1044950573076250706) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853149) (lf 9224110709665224228886) (lf 14832853149) (lf 14832853149)) (lf 3178773))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 40133852274697) (lf 40133852274697)) (node (lf 892973) (lf 9150422816960100646942) (lf 892973) (lf 892973)) (node (lf 5436448837) (lf 9224263824355973709832) (lf 5436448837) (lf 5436448837)) (node (lf 9150634525732254580904) (lf 1044919783730774042) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 5829855753602429288464) (lf 1220629) (lf 1220629)) (node (lf 12416622757) (lf 88521021857818) (lf 12416622757) (lf 12416622757)) (node (lf 1728595) (lf 7453367389375915655182) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 8707755006783841157158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50029859676187) (lf 8043708236831480463376) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 945840589646340122) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 882786898610257940) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 9224434995226674561094) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1315075283132653572) (lf 7600842270470639566876) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179226167279687) (lf 7305550239107557474312) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967038159) (lf 891795197376643094) (lf 14967038159) (lf 14967038159)) (lf 3490077))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 4228243471) (lf 8855419026968287068190) (lf 4228243471) (lf 4228243471)) (node (lf 1695823) (lf 9224434961141814099976) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 9224119724561060380708) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 117110136283269) (lf 7822122127965194256400) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282290327) (lf 1062938031873163272) (lf 12282290327) (lf 12282290327)) (node (lf 64327403610133) (lf 945833994858676238) (lf 64327403610133) (lf 64327403610133)) (node (lf 958547) (lf 1044926380800540710) (lf 958547) (lf 958547))) (node (node (lf 981886983818403978) (lf 6420223625954293252120) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564847) (lf 1071946879925600292) (lf 1564847) (lf 1564847)) (node (lf 67626072629275) (lf 8707809040083765051412) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 1126010965705261130) (lf 1056881) (lf 1056881))) (node (node (lf 161631833489447) (lf 9150422815860589019164) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 666607519426314248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 1125982378402938902) (lf 1810649) (lf 1810649)) (lf 3326247)))) (node (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 6420241643651337650206) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 7231862342004387381256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908967) (lf 7305793443383040573466) (lf 1908967) (lf 1908967))) (node (node (lf 1215997190170869775) (lf 3457393) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3288702993) (lf 7822338316140471222316) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 7305604285601620901902) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855504637150434525356) (lf 909817292467552292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191877664902) (lf 6420241635954756255760) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622825) (lf 738678859507204116) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 8781343814799604269076) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 8560235113882099269700) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 945864784204152902) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029609626) (lf 8781343815899115896854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 7600869293167915466782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314800843) (lf 9224119709167897591816) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404873) (lf 8560199061995336056858) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 1491124) (lf 8043708259921224646714) (lf 1491124) (lf 1491124)) (node (lf 5436416017) (lf 738668411999256590) (lf 5436416017) (lf 5436416017)) (node (lf 16175194319) (lf 1125990074984333348) (lf 16175194319) (lf 16175194319))) (node (node (lf 84628054252200188107194376) (lf 7379517363785671557136) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 909815645481811990) (lf 4094124061) (lf 4094124061)) (node (lf 14430036119) (lf 7748380189865518874644) (lf 14430036119) (lf 14430036119)) (node (lf 138004481663163) (lf 8781560015069509140550) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 115459526393938) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 7748380190965030502422) (lf 14832738461) (lf 14832738461)) (lf 3211543))) (node (node (node (lf 9740205143287027277828) (lf 3424599) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304812884133) (lf 7896107270340352737310) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 909801899304763400) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 9224434971037418749978) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 7526956208386795044880) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148056213) (lf 137449759055994) (lf 12148056213) (lf 12148056213)) (node (lf 6107619411) (lf 8781532962685419290638) (lf 6107619411) (lf 6107619411)) (node (lf 111225898279994892218925104) (lf 7748542329347709157414) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270064574955225115) (lf 6346382606463792283672) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341807) (lf 1062938033081122842) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 8560181044298291658772) (lf 16711885001) (lf 16711885001)) (node (lf 139105000063164) (lf 8560235117180634153034) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 125905692598437) (lf 7822230220953321111580) (lf 125905692598437) (lf 125905692598437)) (node (lf 113812943986823) (lf 9224011622776840503304) (lf 113812943986823) (lf 113812943986823)) (node (lf 14966972575) (lf 8560235088593331830806) (lf 14966972575) (lf 14966972575)) (lf 3473695))) (node (node (node (lf 3020038149) (lf 3228009) (lf 3020038149) (lf 3020038149)) (node (lf 91277957943850287122137102) (lf 6420241649148895789096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 6051198666989325418510) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 8560172045895129923620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087250813060) (lf 6198817656675055681552) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 725160913396727822) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 9224416950041839468558) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 9224434977634488516646) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 7895981166252251250712) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 891803996489564198) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 8707908119275567382548) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 9224416987425234813010) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 7822320292945868685340) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485861384) (lf 7231799291609604079624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 7453223280784909303834) (lf 1777825) (lf 1777825)) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p40228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49409080370632054288bc3490ead1ed601586110f69442608a83132211445630a83c6a22718541e551118bde17cc238510f8aa6175c886c4c50c05442e01e80aea14f00b4853501d800240740ae47b1861a153c2f687b1027544262ab814c819300d4064822d00d9441e013800e8fef1fdc0fb43c9878a0f2430a8470a20b0bdc15f50ef8c42101487746a58d4a0ec2881c2ff024944060fd828a86170c2c10d50ff8c3a194a87ec8a30f6721dc3d940ed81da003a87dc3a10056101c1e34fab87423eaa820d0410dbd43e61958248a1ef101c0354fd580ea3f52868c3490b5e1d548688720a1eb184c879c61f0c1943c630c83c88ff722843fd47c5915e1f12410c821071143be3088650a1db184c30650eb8f8a22bc3d74811919220423e4c8770f91227e03b889e8eb31c243ac50e98bda1ec63e288af10e11e563ca87b08fb723243ed477f8efe20dc1ea50e7873e1854872c02f079542ce01790b2901f050409147b588320f1a3ccd01903b11e463cc87b485ab1e4440782d4913f00fc00746a5a032075a350c795113d196e35286070d41196632d86050cb11ffe3cc87fea1c708d40f350e1876a11d286fc079001d43760ee826aa1b70f5c86cc3b121af20ac41a50d581ae146a869c2a309821b7a3acc3450eb1434645588bd917e22f2867c025076620cc80281daa19b408c0fb50198fd620c643588308fdb00943f6901907651f2e3cc87caa1970cdc16150c980ea05e242cc00110b2224c3c250c7866e05c2862c62707d9430e0d68172a01b01843f7879b916e1e6a3fbc7f7201a0f5a860c53707d942fe02283eca17b01d40074fb185a63ec285dc5dd0c05064e2db8167032505ae1b5816b037542e6325872aa16f42dc1a0833d139d42de4df834713f10fb61d083eca143132c850508b898a003c845839f084105960b2800ea16b0c6415f46938d261832859c6110795216e42d85eca163072c0c9508986aa072c2de9088a15f072c1a78367073942b6273859aa1570c6418982bea15318640f450a78c2607a2852c09b013225aa851c2a504cd42861da8420a13f156428a509d84e607d47d1902894bb0e7c26285d12132297430184370ab20f2a84dc5f50739191e1da85b908d9190e32186470c1942662d885b30795425e58f839ca12b10dc255497192e2025c4c2481f903e0e22849c36f0585423636a86ae9017202c80683d4955f09cc0fa4a5d898a42343014a3194ba026c04c8a3094bb297404b8aaea1230e7c1e4508f86e20dac16147d783ba090a3cbc7d7065a1e5c40b508d880612aa845c3a107be003a844c0f5032922b63cc88788f271e4c4565087862e0c4415f5085895612c4841c6650c19216e43788bf10b521d63cb88750bd942060e585bd03251efe45c87be8f9b229c3e6507f8c220f2283ec62f0c190bc619a82f10585193e327872aa0f7197c34f446b8cce11aa83ccb7b073941de311860ca0eb183c3064149839a05220dac1c9036941ce1da8428a0e3197c306506f96420e72836c163100e0922835c66320ad201e3e78893100d41a62ae814ea0cf0b7c07c506588623f6c124506385f208220a7c1cd029d41860e4836b03691ea63d488b9108d417e052905da0a620e282dc66320a941667d08846a0af189c30650558c4a1832829c8a70f55414633283a30c4a1864306504f85be0afa826c3d5106e1dfc4238430a0970e8429a84eaa0930124007504786720b02409c8c9102540fe1d2903ea08b198c30643e587420f92819c2e320651f5645f87d4a0871ddc36e90418712227c4508822a07f142c274478782c61f3c3c3884b086940f62f68863119221b281dc39f080a0f9242ec8c910b9226644c88519192214281cc801110b22dc44250379fb610ca81ac2730fe2200c123477b848e20043bd88850cf540ce19182c2a063189438e502f8c561c723e0c8930f81401e80383d4907b21ac41e502d9fd210d2815d01704951e063c08000a05309cc1255027806a02c2812c1f503b2408e7f687eea043006c80fc161000240767f387cca037065c0b1478f8f1e202a80cc78f1065405e404878b80021e263c58788a02b10d4809cfdb049540463c787f6a01f1fdc1ec900d8f1e20fa805c8b90f51402601481e6a00f20f443587f49f6b00ac7da4849914e2122402c02503b51e0e40281d70f061f9a802c78f0fd91f8e3bd87e303b5400e0ed90019fda20027ffc17d0036024a7dbc0011f6e076a3dbc8b70f6d05860be816081ef03dc0074ffd806e003a7fdc03704813fe644988589fef09d41234ff584fa07e27f9c3f307a93fc60be801b01d13fbe01681009fdb22dc3f147a3916e1e8a7f5c4331fd300044248fe7914e1e02426c257049220243c5884d1fcb11542194fe3804a075a7f0cfd908693f7e2198fdd9f8e0eba7edc8091fb321ac4264fd7889e10ca3f8c77f0fe207d27eac041001d07ce3bf87f103e53f4e3bf87f11f833f041614fd188fe3f3e21a8fcd87b23f2e7d788469f9310cc1d98fc7908a20ae45b882a9f8b008c1d94fc3849a091a7e0c2e303f13efe12b82469f7b00f40074fbb83b23ee60008fb78fc622dc3bc4fb5806a003a7d9c44f07653ec601081da9f5f22e441b4fad914e20127d5c53709d53ea613a8fa79f3a3e960fc8fa390063e8645c87f09f3f11fc1ec4f9d84ea092a7cdc27503f1) (ReplayFast.packedGroup 6 0x95c548523785621bba917c623245d40f681e8578a46b133c036523385c607da3a8c7510b4e209a918c3f5182548be1118204a45b0fec8cc522b909210ca914c31704813f1601191b71f89489e2679124a44b008c27f8fb2a447095c04852218c2608d42078654a43f09d413d921f196600fc734521f808e010465751dfa3be213a90ec4310ce21aba90dc0191839486630283e8a42f1e3c44b52158c420fa2909c047008233228e9c41923a5483e29b90c107d61314907521180321e02907c3eb09d6102c8f8520d8f0247b44249190a417482c00c80151a4d482e60f802317c9482627484e70a4a47c2903cfb903ad48162d183b2a4070d5c3b248b9890222e2900c7e723ff3eb412448b991720f528fec611080a0f1a8fdc4ed23f346dc1d951f78a1213a28c8c3ef232147d62b291f38a3a13aa8f8c57f0b12180a8f7c0211a710bb631182eca3db46dc1d751eb907a0f62176c22905da081a8f4c0150f09479e36a863aa3cb1eb440451e3805601b28f0c04723853f767ee8430a3bf1e3c12351dd8056101c84851db861a209a8ecc40107d1475e310840507d14636106918ca3ab09ec12351d3805641fa8e8c4c3078d470e31091c2a39f11fc1e851cd802e1e2a8e5c7e1071147262b28434a38f09cc0fc51c59f4a091a8e1c40507d547068008246a37f0e7c308860ca37b0504013806ea3773f1c21851b9855a08e28dbc82b000146d61f784ed212146ce00d878aa36309cc12351af87ee0f5a8d5c0310c3209348d591ad8416079a8d5c44b0ce20f1c1f7863aa3530fec6064fcd89023f3421851a782520054088c1110f821e128d2c84f0861468e00a877ca3430cc4160519f8c322322455c8ab117a1d528cec3710379466e00a878aa333113c00c83aea32f02f4048519584a6463a8c9cbfd0032369a8c8d0a507d13f1622784f11f89463e10b918d802e075a8c5c2e3219546263c080011f5a3fb48c3c24903b64616191887ca3071e9c404518186b61d928bfc209040e09b41058783048d45f613686d30da145ee05e80130f021e940485179848e082c1368204a2ef18641e551178c3200c41e550d184ae115433d50a588ee10c24b8c3370581232601881ea917f01d47de48b9886222de1f7844b078d22be0e088a79f5e0f5a450c407112700ec035488788aa10c243ec2c5058121ee24083d890f31b6c43bc6a110d90f261cf83c890d71dcc86847b1838a1ec2421d0a512e120a63b991168eb31dd43ac47258eea1c92391c7750e4506260e181888e431dd439047538ee61d4a36fc7770dbd04fe0e2813e8277071409d4139838a04e209ec1c502791d563b987548eaf1dcc3ab46db8eee1b6a40cc82910311f6641487d8903721dc42147e190ee1f823bec81b0ef91f4e40d87d28f7b206c3de47a190361e823e8c86b0fa11e9e43587a68f3f21ac3cf48539142214a406c8a11019217e457885e908322bc4204865917e2192431c8c910c51f3e44987ce8f77224c3dd4873914e221a3d2c8a70f4921c645c887c8f3b22e43ce486f916e21ea2f6c8790bd921b643985ec904b21c42f6482390de17b23c6c86d0bd90e2641283888ef3208c1c440018ef200023bec78d000107063be8000835307040d440c7838e031a0d5c1c1035542562e89094a24b073c89250f1806243c288ac39f222945d61a690a2819300a40645113873e444a869c77721a543961cf90e4a183011486050b3873e42ca84cc39f213142862ac90a08327072c0c9416b839205aa323c4cb0c8d41fe1cf907e81ab073c06a40d1839e03421e3c39f078d034e0e780d28323072c0c8418f8396063a222c3a3088906f60e481bc837307240dc43c5873e0f121e5c39f0795139e1d284e689cb0e9427243c3873e0f0a1f5c3a107d50f9e1d083e687d30e841f444e9874a13a2275c3a509d511061d1844088930e8c2244151839a05420a5c1cd029505360e6814c88870e8c22144478746111a0dbc1c9036d06ee0e481ba8f6b0e7c3da5109839a4422407c037101d1fe645787f8915b1d0c3a04827871217b44568826903b0e241968813103945ce40e8388a1930e244148826896706b405844ad835a432214ac4b30be612b2147c28f071a0a528b8c199146545be15d80f8a2db3ebc3f2516b805e003a881c043220545a686b83d6a2cf3f2c21a47858f0a00028b2c20f03a9436686c83d4a2c700941d8516183ee0b8c15f515f87ee1fda1d5c3f307554576171851d22651eb643587aca2b7009c7fe5159842607da8abc0250765455601c800ea2a70f648a8cfaf1005453e1ec86af229b224441c514b88ee44e28a4d00703f122464538890a28f3e8441651458aee10d28a1c1f90f1300043c487f4a28300740eb513b807a44ea89fc17d203944f62909138a27706b4092513987b220de000883711721df289bc02b1ff9223e45c888ea26b11dc21a5133a01e07e2898c08313ad44be1f983aea25b08840f35037a06e0922895c937129a0274484493ba252243c04e893aa253026404d8a369fdf0b7c7f74acb959a2a6c3378acaa24f28c44a54fe783321eae052807380023f9c3d5407180e6000c0385125855e034a891c6af086244867ec8894884b0bcc161836b0239108e21185fd084942562619094a23f132c2d986028dbb1ddc36e511d8b761d820cac1cb0329446e1578266a233)) (q (ReplayFast.packedGroup 6 0x1c4015841ea7eb073c0e48041093602c29f9cb0f0b262c0a9f8c03b0bfe073c30081cd083e4f7403853ef87de01aa9f6cb190dea2c5a9f5cb650dea2d8a9f4c74516c5408e81181d6a7cf1cbc33d53e596a60fd457353e38a6a139a9f0c00b20a94f7e5da86f517654a062ff85f50c0217ec94084f1161d4f761cc839b048600e411d53db8f8a20829ecc44b23d94f5e1a48754a7ab18b410353d38e761dc29e8c79d03814f3e15d811ca79b0fec1f98aeea14f0c5c1878206816f0b7c85340b5816a002405b53cb82e216dc0ca53c9881e00ec1f453c780d201bc2699124a78b243408288e4a7870afc134c34b05850996132839304d14f063079256a77f120489c53bd872e0e4418781e903c6185c1334ff3890a3fca9ddc2a309821b72875c30d0a9e04f487580c6a7730c4415381fb04814ede1868720a76b17840de53b3806e0492830d3b5058641841b581bb0a664eca9dac371023606ec9d9c5d509d54ec62ac855107d5097e12f825d07394ebe2279122938327041f653ad86ae44729d5c66125354ea603b849b08894e9e1d083db22ee4a242dc90f0a74b18b430653a38cca128422247bd8f7a20ca9d0c12901c54e7e26386eaa73b081c1b7830f248d4bae9758894a7370de42f081baa7330dcc3b853978abe156c878539585561bca8bbd10f0bae43c42a88602a21b00c430c9177088e4a242ac85d10b6244329b4c5cf26d14e4e36a8678a72311441d7538f88a246ee8dd83b2a71b16fc0ca538b8b7a0652118c029046207a29c4c3fb075d1f4e3e9884ea69f011c9a75387817a01829c2c4d10de14d361ab934ca70700a4110937e850f00fc314828704114e062dc8602a6ff079c1a981e8a6fb14fc091537b8446188c0f38003040d4de602383eca6ef44b41108605040d11ce26184ae88df11cc2fc846ea6eb155439553738bba1dc23d0c7a110654dc61fa83aea50b18bc942536f8252018a9b6c59109d54dae26a82b701a54da62a9911ea6cf120c21a4315862a1caa9b2c4610806180a08dc3710236176c0de47a9890610d43d480a4a6c711dc05d80b2a6c30ab41a6839ca6bf13fc1d8535d966e2b949abc1cf039a00e49ab535b969e05f4590535780524d5a9acc17d15c54d5e1108068a0cf00b40e581cd20cd4d5601780faa6a7072c0e680faa6a30aec0b8534f8c5e0fa29a6c60b0c0a1a8c34e84cd0de14d2e01386150a16439484884e709d2105c2e7911ea693134437553478aa24d162eb8602a6871cf416153418b22111a99fc44f08611a9601286a4a52f01dc33384468c9f14e4273431f863e193a183c3070e121c824e0c0b70166176c08d837100ea06e2492c463252d23ce479808501162492479c9c1010e23ca99ec2130c7a4b240fb416b8bb605aa8c1c2572446460c123533b8ac61caa99cc61303c94cde2c884e8a66b187437086d0a66716f427453318b6616e4274532f8a124cb608080fb0632053a995c6e10d3d41d632f9074a65346dc1d85327889611dc2225325a60a29ea991c15713f11e66012879907614c8631d91ad0cf14c7e1108206a63b126c224531b8f82043298cc9ab020a259a98bca0714ca055455e5315952e270c0aa8a24a627095c8324a239332289c0ac8a22a623026404b91de939b19b44e6530f8062079a986c32b04954c2e00b917ea6134634983c0171f7112ce03a84b2a60b2b1c0aa8a12a607094c8c453018aee0cac80a52ff8a2a0f1297ec8851089098e12b91de83bf077c13152fb84560a32969c02125a54be601283aea5ef1e4c41252f5804a0fbc1d852f389de0ec2978c047040d4bbe2b28440a5db21cc33c524f806a493a975c7ad014947968f280a4a5d32944521810912d94b9e240904c959f1b5423f8acea5cb19cc12352e3808e0faa970c02f078d44b6014912ca5bf00ac1e352dda02610c296dc20f03e94b6617b811ca5af00c400752d58026405a969c2d303b14b4641c83d4a59f0ebc966c82b10014b2e1d2929aa593404444152c785c60b1415f52c58cba18328efd1df08614b0e0cc80a4a583082c7f152bf841e07da95ec27d03e94aee01d83eaa57300ec88352b79fc2202295ac44b09da445a959c0bd122d4ac63c481f6a55f09447f69140a55b11fc82652ab80261df2954c7a1107d4a9e8a88246a54b00c415d81eaa5470884950c03904094a7e00f929d87e60ebc86b83d4a537185c306529985c20b0294bc66108894a5615480d2a527002400280d301a20acc0375291832242c41aa80fea15b17dc2f8855d0aae42b2947c5bd069e42c2946c5b10b3d4a2e03b800ea51300c41e3528786b2099a942c04704114a0e2ac855107c94a065848602a4ff1654274527d906e0f5293dc3ef0ca93e9e16082bf06460b8c7d35279817202c493bc2a901a949d623f8430a4e747fc41c527188fe44e2937c5dd09512d0e5a1839ca4db155c0a8521d912221247d6848304f64874123526b889e49a61d9843324cf13b4932c56509d1498e80b8248a4c305f4049925f8f4a1e0292ec2df0581496e28e925989da139a92bc61d0c1949562ca84ea8bbf177c0dd51ad849a46b2929c47707b149461568266a49f0e9485e524d8f0a1f3c0af524b80ea05da924c1b90171491e1a982a50739491631383e8a4872d641ce5241a02e091a91fc4ef1a8d48f616d91a0a47700044158fb2a473) (q (ReplayFast.packedGroup 6 0x1afc4088a69016a28dc25d912906be2b54a2d454982fa15223a4c1c905ca0554a30874906020c34523871114f11d261728155039203143a4835d148e217453d81c90e2229e437d886a90bf0e6c1c7828c90bb0e542fd8764902318041cd88108e930b940aa81cf0392243c300839b0e920a6c1518a3714ee204636086ee8e930b940aa8749039e0724487833f28c217fc0df88210f8a1d3c5308811063e29e2408c2e502aa0724a3081cf121e06fc3a4833f10421f143a78a610ea629dc86488c7072a17ec3b282e5067e055406281c903960e541cd946314f620a43aa87090cde290486e8a228ea718041cd864d0de51d3e02b874d82fa04fa3a4c1c90eee1dd453b945d14f115a6333860c85cb072c1ca85fb05ca1d94509454980aa0a849ed813e88d7012c21342e58392072c4d68361039e23eca30860106820b94508846b0c6215a42a7830d0ee606fc86488b50df61c92235c30d0a9e15243b981cb039e23ec0df860107361bcc50782a3219222d439188c703960e6c30086f3141e1d0c06281c90bf618cc50087490ea61d5c38385ad14164c5c1da846b0e811d2646388b5018a1d2437d87548e93153c3a793b68a931dcc0e581cf11f606fc30085490c621c8c45a90c90ad30a7c14d82a31396276c50786c1246d15260628bcb0ee6072c0e788fb0bfe07240df86010bf60e6c3798bc7141e0a8c319866d2192280498b88b50a92282c1da85110a470b0c38c84ea864f198c3a042e586821dcc0e481cb135a0d840e788fb28c203140df860107360734388870f13ce0484082830116961d9c3778a0f054645cc40882e4818b07240e583950bf607343968763064e1c443878121018a1d24a30852302aa4c14506856913cd148e0e481cd024217ec1ca872d0ec629ec5238a750212148a3a4c1c9039a04842fd83950e5a1d8c5298ac715822adc2b4c10b0a472d143a28b48818b1cb42fa838f0ee217ec1ca8763039206fc0e685690aea15bc1c085cb12c21dcc06281570e8e4ba45288545104a217c29140c58ee607240e68121039e06fc0e589a111e227844f8810506020d8c2a28523168a218442e874d0f9645cc3c680c502790e060e481cb0e910c9e2fd83950e5a1d8c0e481cb064e0e043a4c15b02b21cc44d943818e5a17d41c78771039e072c4b683810e921d1c0ab88f1098212ec4fa86bf13d91d262e5854f061a17ec1ca872d0ec625843b9856f0ad2073c0df81cb0c020e6c97b88750c6222cc37987210e92209c454815711e20a8c4fa48a9839e072448282a314a90e062fd83950e5a1d8c4b085cb0bea0e3c3b886a711520e024b6c1c90396295c0ab89f692c307240e593229153073c0e5874702ae0d9447889d309821b044fa4747839e072448284c10976295435f8a4c8b9707240e581cd12c2055c4b6438186fe0df41c0856f0ad207240df81cb0c020e6c2a792f710ea18c445988a30de61c843a286db14aa055c4fa43278e5a17d41c787710d4e17ec1ca8763039e07240df8601073607342e586f311620c9c5298947158e262c5628ac30ee60d24186854f054613043a387cb2192066c09dc17d02750c9e0e781c9037e0c9c194946102aa29e453d890f115229da458c1cf037e072c0e689f31426284447d8969141e0c9c19488a98ee60c342a782a3098243243a3c8b5114a1c843a286da8b971cb42fa838f0ee217ec1ca87630392072c318945f064e0ca43a385cb0e9728440aa8a788b9751840e781bf03961dd4186854f0e4622a445888b510221a84864874b25ee51940aa85cd0b96067447d8a09141a0b9414d86cf0e322742a32c6a7039e072448793bb053629dc3608a368e971a9c0e781c90e96055448793bb097629dc35f8a688e971a9c0e781cb11f64eec25d8a0f0d7e28223a3c5fb072a1cb43b181c90396518c50987470e962f22a31c1550b5e29eaa30c1c9039607344b9815512d14bde3ba830d0a9e4bdc391545f8d4e073c0e481bf039607345298947158e27cc4c58ac50ee616bc186854f0e4622c445986a127762b0c35f8abf0b9a12ec43a545d8c020e6c32586f2a8b7031c3ca8778a8b3041418091cb03554c8e9918a58a8af2d54a2ac45516bd514e17c82c281c3008c07083b29a6b514c69a84f11d09514e27784f31a4d514619782c0a89f3094a26c6f71859512e21484d10996196aa24c25103ad511e01a90bca88b070c0e3808ca8870c6407794418aba0542a1fc0010f460232a1ec27b0d5d15262a487070e4150ee2db90b0a8730c6c395543788c6111aa1ad0c526d24912a19c3eb098a0fb2801d003049150c60cc810ca3cb4794125542f888e130c22443518ec20d4416d82c0a85b00ac1e2542b8b6611c2a14c6190a16439295dc40725754dc600c9370a84f120c8165425909e10d2a11c4ed0201430e00290c2a843164c275541f85820c3c161541d880642429a3c4c3266213ac9a384e8a837140c83f54198cca1122878c39f21e1505e19a941585ea0b0aa09c2511fe2076ca08c7bb0fd1503e49285d1088d503630f91bea817010405854098c4210143088654a80f096c8a054058df22ea2a01c6f7162d50062cb93ff8df22e6a9fec1cf03920e6c1c780b5016200fc14652d98392073402192d8a7f70fbc1058656a7f318042fd91bf0c1a183c23a5027839e072481353f78bfe073c30081cd00d2) (ReplayFast.packedGroup 6 0xe542fd83d1018a4eec451834910e903160d181df02b605641e885490616072c0e781c911d20b944d784c105461ddc0e6895b018a17fc1cc81bf072a17ec1cd86310ece1d8c5e589b30b4e0d04337882510ea288c3c9872b13620c3431a83070712265c4ce835d03ba267c17c823a8693169c1a445498396068c0ef815b039205642fd83950eca26cc1a085a70616073c47482e5135e13043bb80c50bea06fc300838f0ee20f443a088230cce22f43ab866d08e226921e8c1cb039207344ad85450a9e26ac38789b08617068c0ef815b039607240ac85f5072a17ec1c785c30ada15ac2e289ab134e1c940e581a303be05640ad81c9072a17ec185834106931d944d9430b83be068c0ad81590392072c2e289a70d9e266c1af86c30d4e07344ad85c313561c3c4d8830d0bca073c47482e5135e13041518777018a17fc0df860120860e2431886330f92268c1ed84270692012c5d4813f07a2006c41b42e58346077c0ac815b0392072c300839b0dde0b942e286bf134d0b960d181df02b605642a482e50392072c300839b0dde1bcc42e89b30682169c3b98631039e23a40e6895b018a06fc43a85ed104a23143fe87cb10821d5418589a300ae0ffc1d3854b13625174038832715f9152e0e481cd0396256c2ff85fb061a1c1c09f90d513510c2e2a481c9039618041cd86f310ba26cc31881cf11d207344ad8399072a1d443a989b1132e0c34384805505420c2c4ce813f03a2035c1704549839207340e5895b0a9a153c4d1875113610b960ef81c90346056c0ac81cb039e23a425d870b134d077e0e781c905ca24140ef84c1097629543858a4c83bf068c2e5854b12da153c18685490392072c17289a10b5206fc1ca85fb03be21d445987210eca1bec4b0426b8f961d320efc1a30a9625b40e481cb05ca234406283950bf60e6c2e1856d0ad617145288a4d0e16295413587f90d861b241a4876317962f1c4b0866f0c6a288c30681df14311fee0e483db093229243198bac86930e542fd83488ff317d41ca85fb071e1c963b887250f6317d430084a90a6a2eaa135c2e50392068c2e28a4d0e16170c52885cb0a9625b42a7830d039e24140e589a10bea0e5430085fb071e18c413587710e4622cc3e38a4907b649bc392c66706931d943a0426b8c620b940e48a550346172c2a5896d0a9e0c340e589a10b52073c48280c50d4e187442e93bb12c2226c1a488bd0e4a20a438387090cda19bc5278a3d149609ac511470b8c020e6c35f86ee8a9715240e482e503461ec42a5870b0b861c3c528454983920b941ca85fb0ee615222a5c1c905ca068c2e5854b0a9a293c52481c9039e24140e589a10c0217ec04290e114951d46300839b0ea11ec60e481cf120a18041cd84c1097e295452487518c921bca385c1a30392072c17289a10b52073c48285cb037e18041cd88750bda23143fe87cb0e162954379945d0c92286452483090e9d1c2e0d181c903960b944d085a9039e24142e580c50bfe0e641ca86010bf61b4c15187510eca1cac4b086310c3e20a4336866f1496288c3858a4f04d628f4182874f21c22922135c3950c0217ec1cd826b08ea184c0ee83b50ca91c2e0e481cf120a0e541cd870b147a09ac0e881dd14320154184821a8ea307240e589a1072a17ec9eb85498eca2962172c1cf0396068c0ab88f1018a0724300839b05ca27d437788110d7e274c05a80970ece2c62172c2e50346055c0e583950bf61d444b685490346172c2a7830d039e072c0ab88f109820a8c3bb82e50b8e06fc1ca85fb07364bdc4138635136a1d944b090b7068a43744ee4751839e072c0ab88f109820a8c3bb85c70b9607240df83950bf60734388870f13c204844f8810506022d142a2876516921d444b045498b4e1d944fc42e5839e072c0d1815711e2172c062837f033e066c1b2836313a62784408871113ea25b426090eb00aa01343c589b50fea07ec0f8885f0ece2e2a0d1c1c905ca294c0d18ac30a920d944088aac8a93072c17289f30392294c0d18ac310ba4c141a485af039a262c2a48ac50a9e0c343fc860107361bbc0e789470392294c0df88110d7e2ab455f829b0b9a12ec413472591561c920d1c1cd05ca262c2a48ac50ff2072c4f981cf128e072452981bf072a17ec09d8860830b0614413413b8546153c18683490f62068c0ce83890f9204ea3d8c3490b5e1304151854f061a209c0cd817d0f6115263fc82e5039a262c2a4830114211fe617281c914a6072c1ca85fb0ee621822a4c2e5142622d42a481cd1316072c4f981cf128e072452980c50bfe0e640df83950bf60e6c1c4881f10421f1c45e87f915761fec54480550eca1cac98286310c9216bc414821b15860744337826b15311fee1728a13116a15243fd4a138392294c1b18a118e222ada45ac1cb05ca27cc0e48a53072a17ec1a488618eca4c123fdc1cd1316072c4f981cf128e17fc0df83890f8e0c7c55d47c78f9215343a74549839e251c15082a31512517456142e58392518417281550a9215142a78a750e1e29e23a4c1c906ba1c44523454983920b940aa81cf121e0cfca3081bf0e92287402a82a10612218453b87770a920d74523871114f218d418482a100aa07240e583950736020c0be8a23027e09ac3e381d10ff60c2a2a4c3090a9121860e781c9121e06fc300839b0dde)))) (q (q (ReplayFast.packedGroup 6 0xdf60e5813b13e61aac1a08773062a07244d68361039a25a40e788fb037e15141948a0901321734a2c80c506f90ca639685f5071e072c291813b0ee21a9c46780bf0bfe0e6419486c3085a22c22a2c1cb027627cc1a08773039226b41b081cd12d202fc33581bf0eae231c8648301061a0df63a589e6862b072c09d89f3039226b41b081cd12d2073c47d8523017e19ac2ff81bf0bd617a425e84c109764c5c3838a090d221a3435590b706521d5c46390c906120c0418689b713ce19d43258314865317d41c781858e5a1afc3b8413b8a4602fc33581c9027651840aa85450ea206141be83290e9219d42a787430d56518c41488c704d6148c09d81550392073c48794610a8a1d440c2837d017e19ac194874328c61aac41488c50f8e298446186a106be28dc1ae8a470096015450e93b90c62193486987068e87148c09d81550392072c0e7890f017e020c51186990e851d4e0fd828c8ea3073c0e485230276055448780bf0eee1dcc3838a7b0d1a1d0a3a6c6c10e821dc22a2c1cf0392148c09d8155121e0a8c38380bf03960a7c51186910e8506160e4852302760554a3081850a8a153c53a870f0ce906160e4852302760554a30818506020c34523874b8e2219d23a1c08514c906160df813b067e1d0c86488c70ef21a840e781c90a46055448780bf0cd617d40e5838f030a178c041808514464c5c34c86910d561c1c3ab81a30e5a1a9c3b84743839e0724291813b02aa243c05f81cb097a130498b87070d22020c51147258c3e41d20c1c71b0c1904ee0e789470276020c54c413b839e251c05f813b0546060a09dc7430d56073c4a380bf0276060e56186910e4904ee3b98183039e251c0e6898b0392294c29180bf0cd617fc1cc81bf027619d43958a130c62434c45290c906021c443374743839e251c05f86990e4b021455e41838306148a390c2a309824102385c1cb039e23ec4f98523017e0a7c15189cb0d1e1c1a384c4c110ee434a383c1c90396283c0aa8a768d63197482a46758a4619d456246ab8a4607240e593248d273fc43db80008ceb07240e5874a8cdf148c0e481cb156e290c0ab89e08cdb107c03545e5817e197c3a0862d0af7197c349454b8c3a46fa291c1c9039605d45b18399072a0e6c1c786f70a46490a2a4c1cf039229a44ab8097156110b69e0872a869319749e043278942506209bc1cf039204da0efc39b071e0a2c314829083470a8c36d4137801a002c05841358546130443c40c58a9e476a060c813065902fe05f80c50392072c0ba8b5f039e0e5430085fb0736099c12b80c108e2515c49340c18392072c0ba80c5017e0e6c1ca826716be095c0e78923125e030439688eb067e16a40ef85c706c210ac2bd886910320cb2060c1cf072a17ec3b18b650e6224c205fc0c50392072c0ba81df16be073c0e680bf28aa2d5409a8005001201dc0608b0315ce095c22d8097013201ac5a8824707de43dc401877f16a504d6225838f088e110c333866526e5030603b80bd160502fe0e481cb02ea03145af82570c0217ec05f8471072a0e6c13381c9039605d406281df026a030412489bf101201f43c541358396272c03e8135026e490209ac1cb139601f45818097248103060ef85c706c210ac0e481cb02ea03145af80c1160606a43ee8865026a1dec09bc077039e072413680b5015e128401f8b6104ea2d3a09ac5a70e6215ea060c0c50392072c0ba81df16be025c1238801110a19ec39880c10cce2d92060c1c9039605d44568b64817f03140e481cb02ea077c5af8ad7037e0e541cd81cd04ce270c4be8aa1152e01f42d485c706c20cfc09a8b5503461cb494b857b160621a443280bf01821f648648823026e06220d1c3950bf61d8c5b28731154504d656b81bf262206a43ee87df0fb61f543ca8189060e12ec0d1878d048e04d440080c7110a0a8c33c43079fd210c2122c3fb16b9077e2fd83950eca09140ef81c9039605d40628b5f0e82199c12b83070cda07241ca86010bf60e6c238826714490c2e241827b23bd0c1e0e483950736099c51542458392072c0ba80c516ca2d7c9f481c9039605d40628b650bf60e543b18a7b0e6629620d1c26d039e072423b81a283bf03140e481cb02ea073c1ca86010bf60e6c0ef876316ca091437783071226204435f842d034628ea183c1c903be03140e5817516ca4fa45af424594aa29dc3988a7c83bf077c0e481cb02ea03145af830b048a09b44088a6b0d9e2d841a487430d621d0444a88970cce3f643c78b5525ca10c2122c30b03920914519870b1471091618581c9072a17ec1228307064e10b60e486bf10ba29ba122c1c9072a18041cd86ef048a29521a4cb5f16c207240e7860107361bbc48886ab111a22140428674848b09141338a28861703140e481cb02ea0c2c23b81cf03920d2440880b516062174489809b1475068e05a81a2869317ec1ca81c9064f1d9453e430b818a07240e581750c0217ec1cd8743060e1bbc53b87410cce2d54216847114cd0c1e3a1832683bf03140e481cb02ea073c300839b11d20c1c4d786ef10221afc0ef43078392072c4d689a102ea03145af86010bf621744d987310cda2d944d287410cce11c2172c041015d077e4cd80b5134e068e04d8b02818b1524353830b0396068c0ef815b039e07240ac88e905ca26bc2608777037e) (q (ReplayFast.packedGroup 6 0x72c04388f083a70c0433581cb0d221a3485b875712c1061606185230276055c0e5813d136a073c47884bb097e27b44f4864d03a504f605f85230186055c18081cf039623c42e381390b960c342a787750bea06fc1c782cd097627b40c281570396073c47881bf0b96171c18082cd097a27ac34689610d2242dc02a82a10cd608643ab819b11821f1409e43018396169c2d289610d1a27aa166c055054209ae0d0821b8bda1e440634219839e072c478866b037e17a425e89eb0d221a3485b89612192231c3ab413b839204ec50c81cf120a04e40618523017e17d41c78219097a13043a38a4b14aa1dc433e868d0e8108662e581c9039e241402a81cb134216a4468830d0a9e1dd433581bf072a17ec13588c7114a17b42b785c5105229344b087610306295439281d2830718d4869413b839223440e78905017e18041cd813b11520a6c51781830d821bc209dc0c30392072c4d085a911a2073c48281390a46172c186854f0eea02fc33581bf0276086431881830e1229520c1c5f5071e060a10cc1c911a2072c4d081cf120a17fc0df86010736086452a86f103a61a9c3a386c1149a1e342f68a2f10a21f2c135809b09121d3c02583cd084e292210cc66b0bea0e640df839b071e130409a85ed0d4e09ac3b8804b0cbe0904121862d253504ee0e488d10a46030c2e58139017e19ac2fa839907360e3c2f3856d0ad617142e18a4d14a204ec0e98a5504321dc43d887190e2a197c3a0929b0af608ec9ee929706fa082210cc1c9039626840e78905061a153c2ff86010d4e1fec0d188a3114a1f1c135846b1491074e300839b0d7e1bc209dc1c90bce234433585f5071e18c409d86df14aa060e370864120ea1dc209dc6310b960c342a7889d0f261c8a09cc523018604e40ac81c902ae073c4828a5711a202fc2ff839903961cac30f8083010a288c525868527f104e60618523017e19ac2ff8399039e072c0c1872b0276074c2e588f10272086426084bf13ea19244f44219839e072c47889b500aa0a8410c80c68273073c0e588f1136a01541508309039226841cc85ff0e5618c433581bf072a02540cc80970132067c4e989ed060227d43bb90d30e42228c45287c90ffe04e410d80d703a20b3417089dc8603187c2fa81cf0c020e6c1c781cd0c921b84038829309622b9429f92e28433073c0e588f1136a01541508309039226842e383990bfe1cac31881bf0bf607343d787b30f221f1442088a30dbe27d4324807113d22b4c2a683ff0bda04fc1d385a301ae146c4f741d3873217fc061872b0c62148c05f81cf0392072c1ca81cd02b623a44ad8301132e0c24150805503a626bc32486e100e2268c57c8afb0a9a12fc19487fd043608640e88385018e1ebc3e2813f01ae0b4c170899c870b07b40e481cb07360e3c04a827d0526266a194c1cb039e072447484bf039a256c2a685f50c021ecc40d80c707fa02541e684850962269a0e9c1c9039a072c29180c302b6256c0e788e900aa0a8418480bf0cd606fc3bb84c121a6228c45287ff043600743c287810f761e941e8801d0f920c2443a813f0b4a168c7f881d3012504ee29180c303060e642ff872b0c6202fc335813b063e0ca40e781c9037e072c2e588f1134227d44f485c70eee1304869854d00ae228c40d887507fe16942d18383803e47e2194c3990bfe030c39586310a4602fc33581cf039206fc0e581cd02b623a44ad89af13461ddc26090d30a9a015c45186a110360ffc00f877d10660c0443685a524090c0606181c90396170c38789aa830707240e5896d02b626c209dc5ff0732072c09d90b913ed04ee06185230bfe0e640e481cb02b642e44d840c38a4617fc1cc81cf039604ec4f988fb06020a8415189b70e0e030c85c8674818702fc09d83010a46072c4f981cf11f60a8c38380c3053e272c345867f070a07244d681cd12d2233c2a78329027a041408389e703062832194c13b06021c2c35581cb039e23ec14f89cb017e148c4f982a30e0e1a4450385ad097a0e0c1c381c9135a19ac0df87c30f8a22f441287570b9a0ca450441a183320684874813c8187072c0e780c311f50c060e5813b060202540e489ad039e23ec04b89db013228241bec39b071e1b3c148430186fa0e542fd83010e5a1d82180c1cd039604ec4b4837d039e23ec1808055136e015c500804b119e02fc2ff83990c020e6c18a865f0c860d862138241048618bc94d4315872a17ec3b043018396073c09d88fb062a031c3d981c9135a07344b483010cea43ac082810713ce1c64506430186fa072c09d89f3039226b41b088cf017e06fc180848707120cf44e586830d2a10b2243c1cb027627cc4678523017e1ddc56f87070cbe1a1c216c70d0c190c060e681cb027625a4180871113cd0df60e581c90a461aac1be85ad262e04ec4d681cf11f6233c2fa838f085a2824243809713b61b3c42f85e50ee1121e09d81cb085a2824355837d0b56282c0e485230b5a4c5c2f189f306821dcc18a89ad06c207344b481cf11f606fca2c89e70e2219d4186877907121e543f080c70356012c02b8107140228341ed90a0885b072c09d86ab06fa16ac50581c90a4616b498b85e313e60d043b98315135a0d840e68969039e23ec0df809928b2279c3888675061a1de43ca8853018e012c02b8a010c8e428421583cd090d) (ReplayFast.packedGroup 6 0x1124a1785dd0961192e1958f9c8c934e6438e4647808a102c29683ea8c8716c42dc84468c6b102c319c5d30c0517b61f983d68bd7049c03145298a52139a2f4c59106fa179e9a384488bcb16c430145e3a39213aa2e5c03b081e0faa2e3c5731fd5170e42784328a3314fc02283ea8a2f14642fb85168b5f040415f82c105d642ba2d6d1470761169e0e681cb01fa2bfa2d2c2e30e39168e1fa820d0f3115ee9b484488adb03e483481008ad721cc417454f889615361f791ec838b09d47d340c5838a03122a2c7770e11148e00d9412897b188490744bb80822702243c619274d11ae1cf9176885b10049b2429da21a11120e9c4c303a504fe14e813e870b1a9c1c243ff803a51221fec31127790f46231940e8713004c8cb42a18c2a0a821c3c5af27ad08fe3309436847b08fc1cb823c87031054a0d437f8cba4cd21bec66726810dee01c937686c7184c9bd43618c42488209dc36d02750d762ad9438868f01dc9fa43458c424f2219ec37927690cee31792e2863f157c18f432986424cea18ac39f272d0c3630c928885db010c176430980320fec1d84301863a0532166c3a120f90a8623190fa853f0afc135c2c304330d2c17041d38bf217f426292fe8347121413e913282d700240a0880f02d604720d0c2fb057d067e2da8760830b0a941454183853a1b7209fc6a90db904f6153836f220104ee39e85d30ee104e63159378826b1d145a540c38c5a1c7205fc5f50392072c1c780bf0cd6148c061813b02b2056c09c81350bc6179c2e289a7027a26cc1a0875711861a8409f87710cbe1d0209fc1cb039e072447486a70d7e068c4d7413d8392072c29180c30276056c0ac80bf027204d42e189ab0e2a073c47488cb062a197c2bd860d134a1a540438a2282730e542fd872d0ec20e0209ac1c90396148c09c80c3027605640e6815b12b6153c0e788e90eea02fc33585f5037e0e3c09f837b06ba0d7c4cf899b034204d44d98757118a21d425e84c1134a26bc33e874c826b02fc09c87750a46030c09d815902b607240e681cb12b6153c09f835d133e0d7c4cd81a106fe073c474866b037e0e6c1c7813d10da1a840cf89a5010e288c34789af026a060c0c2419f827a19ac0e481cb0d1a067c4d741a18392072c46583950bf6169c2d289b3134a0684365857b0ec106862fa838f0ee21c5c2bd419f8396073c0e488e907360e3c0c186db030b265c3538752827f07240e585230272030c09d8159039a056c4ad830d0a9e073c47488cb0eea02fc33585ff0bea06fc300838f027e22940c28a23067a0a7c0cf85e90b4e16942d189b3134a26a434689af0e421b6c31886330d4e268c3b883b50af618ac20f419f918e19ac0e481bf039617b43ab813d136506160e581cf039223a40df81850bda12f426089a50d2226ba0c2c1c90396067a09fc1390a46030c09d8159039207340e5815b12b60c340e788e90eea02fc0df8185144604fc0cfc5a70b4a26cc34c89a4827f148c0e581c9018604ec0ad81bf02721dd40ac81cf11d207344ad830d030a288c2a788cb017e19ac1cc839b027e26cc09e886d0d421a0c3478695135e0a8c3848183104e18c44cb833b133a0774306862d0475061619e829f219104fe09c8523018604ec0ac81c9039a072c0ad895b061a153c0e788e90eea02fc33581bf06821d5c86488c505460a7c43a89af144612f434889a4827b072c0e781c911d212f426089a50d1a26ba09dc1390a46030c2e5830d0a9e1dd405f81cf037e072c09d85c702ae23c409e89f50546130409f89bf030a09ac2d385a512c21a644f541858396030c291813b02ae04fc4df81cf11e204f44fa88cd0b8e04e42e5854f0eea02fc33585ff073206fc300839b0096015402b89b513d206144b086830d3227ac2d287090c620d820c2c0c30a4604ec0ab81cb0b96073c4788055136a012c09f89bf027a27d426082a30b8e04e4186854f0eea02fc3358399037e0e6c2d387090bda067c31890c904860d140ee89dc827f073c0e580c30a4604ec0ab88f10b9602fc0c285a70b4a168c4b089eb13de1a0409f8055034226d209fc0bf0a46030c0c2813b02ae072c2d289eb0b4627bc0e788f1027a27d409c85cb0cd604fc04a80970132274c1be89ec8343072c4f588cd039e23c402b81a10c8627a209fc1cf039623c426082a3061a153c2ff85fb018e1ebc3d987c5114604fc86980d70c66146c1da89e88343073c0e588f10bfe1804025805720e627a20c2c1cf0396030c291813b02ae23c409e89f509820a8c46685c70272172c186854f0eea02fc33585ff073206fc1ca86010bf60e6c16681350e1217b44da86a70c6218cc3c889e9030a25843b0865f0342012c1b041a18342031a0cfc1390a46030c2e5854f039e072c09d815711e204f44fa84c10eea171c0df85ed0f2202fc33587090c620c3416689b50546067c1b28363018e274c337804b2771061609c854f037e030c2e3877510ea231405f866b0bea0e3c1a387570e5a1dc209ec1cf0396030c291813b02ae23c42e381390b960c342a78775017e17d40df838f060204f44da81850bda21d43e588c5054226fc14f821913d61a340e990b70e5a209c1b287710d82274a150c301039e072c47885cb061a153c3358399072a0e6c34789610eb227740ee82e101ae04fc0258057048619344f44219839e))) (q (ReplayFast.packedGroup 6 0x447e205911ea5b709d468352b9a28e0c22951c47508854a2624c9244a4f71eec072526f80121112862c49921891b06311822b0d8148ae1d092b8a443053c2fb90b0a41f08d4864c02903d12ade003800b156d3ee603b849b00823ee244fc3a3113d42be85790c8a40f1b843285205a11a45341ea51db88fe1ffa8cbc2c51f6d43267d78fa107aa43240fa519188a247e2517c667145d226e333889aa2f3066413e88aca2ef0fcc10787f6a2e7154438e5101899a4402894c571089e40da886c65722030ad437750f7803e1df255bc623156d43ae1718fcea1d30fbc0e681cf00d64f92870c6c50411437624187fe8fe31fc40e050d78ae610d286ac6e10ca9434e2768ff0a193082c93d50b984e633d285bc06f00d60acc11d50af8da61aba850c24d0d3d3fd63c48ff4a1371e248e3507d80321e2a839c19902c541a61298790a0bf43340eb470d8e1a075a820c275149d408e19590289faf17643b84fcf83323da67b487849f8f0b8c0904fb987d215ec1f64a138332284c3c24fa79dce19947804f89803e1e2a7b4c7c102253d9e2fc85f30996167422142a5a6ae0a92794c6d52641354e37c8e0a958309d43c587f510122b022bdc347093615ec9d447a180460fec10983090f424dba5e0c6f9177b1bdc6c84adf8dee3632563c4ef158b007c4634ac384ea2b0612391ad03e92afe37c8ebc957b0cac53d4abb8aee10ca152d38325460884896820703d20a941b790a707392ade917822303d24e740f34ab1a14e491a340c6650d012ab63e38d7c9543221400047c58f8a3e2254ccde70dea379254bcf670dea3d92544c483149529ee80b8f9c94f33a4c3098f4e94ef15cc7e44a7589e20c248d1883294d7181429f871c94d3405c8144a678dea3d2a532c27d0149298623b912294b3006452bc3fb23d9295627f877e94a70fbc27683b093bf02144ef4a5184da0b8c9424a39a07219e243cca3910f1293e12982468f7b11443de4a4da67e3f1c7d94a4b84f63f9a51cc44f1471292613d824a948f14d41f64a4384a2400a520c7892579129625284930c0528f629d84a507d928e64188fd923224be251bc6f71cb928be2cb844694531f641d94a2384fa286250ec27b24812866975908c94271f3c0b1440d8a5610341f54a1186de0a2a505c44914161112507c71d06e64dca505c437269e4da409c4a098a560faa503c3f70252084c0314a01842607d24fcc6f71aad27de2b98fd693eb008c99449f388aa171a4f8c01f0b8d27be40c8e0093db204c74b49bf8dee26fa4f5c6ed26920adc15a806c93d3113c4f3c02309fe47e24f0c4812059277637b8e4493b71bdc72b49d386d606e24e5c20f240d270e2408fce9083210473e48b59386186430a8e9a905320a430988b493873c5c30b8e7a90db21b430886151f1926d64da86170c1e3ac24e0ce090c26395a4dfce9f0c263daa4dbc3f30ee926d675b86131f19216e4da861710b526d67b486131d35216e3078e988a0314045e08bbd10b526ce42792749363116c3decff10f7a0eca4d7c77d107e3fca4d0c01f133b0fcc8f6498b9d6e1854742496d84ae024a4b0c2570491255e75486171f05251e75486131ef9249e0108868924700741288fb692231c0c33b4905841e0ffa47dcd310c32354a478ce090c3238aa475c01d0036349a468c20f20464b6a467c2511f612336169852291971edc7f848c788b647e2462c25b1f61230600f801b1aa522f600f801b1ab122d641486170c323ca2432c8651d6122ce22d912e9163402c05048ada0be0f52455c24103c522a6242827d1fcd229601280231a49228e37a8d7c913b121413d819923c9226e2cb84488f87005c3e1488d84a6400a43cc2530fd620248bc8fe290ef1e2c40491b090eb121489c471f8e3e18f2436cf330c1e3cb2434c2d31f6d219630c8f2c90c30be498f485f824e039a42ec20b00d1216637b8e7490a3081410483110485210630a8ea4905320a430886151d5920a673f860f1d01209674186151d691c3638686789047135c3ae4821a8224b4a40fc6f71d25206e00a83f526bd1dde1fa84f10eed206637b8e0890271bdc74f481187ea0f52407c6f71ae11ffe2b9902c8ffb1bdc60c47fb8dee36d23fcc6f71d611f9e37b8e8486030c0403647e18a4222ba3efc14900d11f6e7a586f51e911f66976882e8fab0cac931474b85a61d2a3e5c3f521b11f2637a8f248f8f1bd46bd47c58dea3e1a3e1cfb923291ec6012821702520fec18487a100c51ebe00b802117d11e6617c871c8f2714841ec479184ea49023c6c6f30da11dfe8db830886eb0dd40dc477b889e48ac417477990b213823bbc3b121ae1dd629083d68ee7338437b8cd88ebb32fc37b8cb68eb3332437b8cd0829305240a6856100d91d4e1ce909b0bfe15023a8c5d125191d3e107820d17b51d361f988ae8e97094c7db47498632155c0a7474787f6085c3cc47438aa2146a391c22904051c8617c82028e1b21cc3f3470b85f6432a384c53b095d1c1e1fa91ec8dbf181429293b109cd1b76224942f26891b6e2f785f10a351b2e2fc85fd0a351b0601c82068d5717540db469586260532346c4e70d1a13aa347c1cd039603e2346c5b10a351a2e37184cb0cb11a1e2da875c8d0715cc219468189321124a1a84448c8b191438e467f85f20afa33ec27525b519d609480e48cdf) (q (ReplayFast.packedGroup 6 0x52b6a5694af296610c4424807d0f0152ce04294af8392072c4eb8097134d52b612681cf0392072c1ca839b1272242c47a827316fe52bc22582670c2e114404494ad16f952be0e481cb20ca0c8c0aa8171169d52b601883c707de49f2a3fc03700d5234e2fa860105ca12a49fe839b071e0a3412681cf0396234ca3f94af174a2e2458a848104e652b2a57d47f07360e3c14681cf03965284a578b0704ea52b2a57c39b071e0a340e781cb04f652b64eb80851271234e2fa860109522e745c08bb1161a121413e88d3295951fea3f8b0b06162e92a56c1cf0392072c0e68b9d17022c34242827d10ee275c4c289391466471406c804d020a2c9c578915b167d0b961ca839b05ca099a0f9c1f3100541ae1d0906a85cb2a1c1728a2d29570e84a564a2d8bea0e542fd838f295d0b96a5583a1150e0e541cd8a2d29660b92516d4ab07422a1c1ca839b145a52cc5c454b58742189ca584a2d950e419ca55824d296a28b2555d4b1155552de28a83caa96b2a1c1d08395073652ce31594b295570e541cd8266945b073c0e68b2f10ee008c00a8b9711422be2499caab1266026451654b384ce52c632e929aa817073c0e484a728150b960e781c907360e3c1468b1500ea0b92a57c3390b3e02faa56c65f0c564a6a42ecaff04ea091c4018fa11012073c0e6919b0f224f6c570801110b952ae1cd83a1072a18aca5594a50cbe099aa55c5f50d4e0e3c3b854a984ce529e32f929aa94b2a1c1ca839b2536099aa51c5f50bf6166c19b8598950f0e541cd82609277073c0e68985127201545434549839e072449d8548a94311fc2418b0aa56f4adc123549f9f5a4ef69de8248a93b09cc4684fb18646498a3f6cfb109fe1fb2960c025039e07348f6800107de3fb49608070a93712141ec5499858a1a3aa4bc6010bf611b2a4ac61f0ca9524610b821316cd0f8e2fa860107c618942584a318bea1804310861d0961169e22585a70d2f007c8f64685839e072451845a7872a0e6c13386972922169c1d386010bf611b434283a3224e524e315860ca92317ec30083a708da0e541cd82670d0a0e8c130861f2535169e22594910b4d4a2e1d1928a955f128414645a78bfe17ec1d3851b003e0e6c1ca82610b4e153401481cf039a01ac038803b046a47e43be84ff10662e9c8978bc48b4f4d5c0148399039e0e541cd838f039a41bc8f6878b07de1fd40358071006a082c0ee8aaf0b4d52461cd8395291f419c130548d89e247e2a45c5ff039617ec0e6851101f54f365c18a7b17754a260239288a24f4f3457a83f5174128c65189127126a02744835127839e072489354898aca0c8c05f548787ea4132a42c0af016a0104254548384ea47048c6547fa8fe2c54583948184ea11fc8ef547f89020c2c8ef8273171151f6286850f0c054df6022937ca41f184c907547b855a0902a3cc2350cad4a2e01a928aa8ef0db419c5475880e101412053978b721452936d26d272d51ce16b82be855f1864018822d055e01c2a38c3f321b551be2288fc8a8db1c4c329546b8c2608bc15754698aae053288cd1190aba0482134c2f904d219fa390c62d0e411d7e31682f928c116ee3af87650afe16ec274546780ee02e29bac67f06ba4dd427354658ab6139aa31c4850d65518610382a70411517e01c80470845155e2ab855d09cd4e662ae9398a8bb107c213802b2225516e15980d4a1c7184c87143718aa216ec30141b786e2048c0db5459837206eca2bc03d024540c68188770a8ab00dc08e50df8746437aa24c61f0cad50de0c780272101030606088baa86b18640f3416582ca4a3a3dcc7a50f714a1e1569286855f0abc0f3541b855e0acc0f15413857613ac27480f502ea05dc03a811aa82305d4a07c35527154fd601293e987e649f29f2c01b03814f6e13a81f4a7af0bac16c82be947328e412353c98f3e20c403183b1024e13b407f53c185fe010c103508181f2420407f53bd86460b029dcc6f71eed4ede310860ca76b469c8f482e30f760afc9d9c2c526894e9e30884110ca918ce2d88632a04b005c1069024844f0a0c1138202a73b033c11b841b00e14e66077814ca72f010c08e53838e8613a2854c03121514e0629884ea8dbb190c36e537b85ae0bac15f469d8c2e1a729bcc64f0a720bec0d093b326ef510c090536585ce010c9b282bea6df32fc6da81991c1148fe91f8ec51d9a13cc69c523fa6de48fc69f536f89fe13c477847bd89fe1ef29b4c47712494d96174831902394d1e02182f704014d16094801501cd4d06022852d02a20472903c60f240d4cee30786e1223b1a7c34d835b2239179e30585e7088d1b762a886dca66b0fdc93e53258b6215442e78602a6434c84848532388a210ca990c3cb26d213a298fc5d10c054c5e84883c70aa24e02982c27304f63bba2bac57514254bfe37c8d08a5ef1bdc68352ed84a221da975c235016d3d9e056817881e303c49c647bd80361ef24d8c01f1361281e2628f66916700545034777803e22ca2a2c0230eed071e0e38544897b011425e4569874615a2152c039054915ee03b857aa5d300549b748618c5a21822f4c6670bd12ade3098ab6947b010451e440d8c561032972c01f11d504fe25c813e87a319841e848a180562282517c079145d226e03c889a8c8f188432345cb8c42172a28cc62b0a314b8e1d180412515) (ReplayFast.packedGroup 6 0x138c1e5896b109a03645d98bb5171e095c3a2845b154525ae5d78b2d17922e54362c45113cd1ad631286b50ca10c7e346871d063e0f1a143c767129628b209bc2630c4a03642fa81c903960e542fd876705f228b4143894b0c1a52c40b987630b3204dc362872084c71894004800d0c1a1af413182f921c11af60e481cd0d79098e1cd838f001a416c51680750516036400290670bf6180431294b108e2079c00485ff0bea25ac23b84ab1592166428a80bf0796098c1918ab884c7263c52f8b8304c62ee2564c5ff07320e6c29a83eb28ea1a3254ac01b0ef9098e22a827304c5297e2fd83950ec603645c08baf17662ed413982570e8a2a524c7c5fb0c0211c42ff84d70a2a0f2c4c78baf171e116c52d498f931e10d4427877d0df222f24b5c0d9000a419c516807503ce00241cc839b12d60fb41f4853528ea17d42fd8599017e0c8c1cd838f0516036452f8ab9961a2c645898b0f1612095c8944a5f8bea17ec2cc89390a92296c4c78b29177e279c5c8498f8ae2263c5e54a5b97662c9c4f38b8e931f15c45998fc5173525ae1cd838f145a01d414580d9000a07ac83385fb0c0211c40f3820b0bfe17d41cc93ed131e27f428e896b0b3202fc15d871d0e56438c5778ae50a422bca4fec0d91272296c06c89fd1f9a4f7a4b5c5fb0c020014516847100ea17fc275868d02de0f1c16183ef05c60e6c1c7828b01b24fb449c896b14b72e045c38b7f0902095c54e496b81b225ac4fecba304e648e24b5c1f725ce3e844b5498f839e072449c80bd225524e60e781c91272263c4fe808b1202027448f49fd839e07240e588ed013a23a24c7c1c90396021c04c8085133124e6a598929839e072c494808b11e904de89681370a6a1b0c09c41378736180411186f30bf611c42ff85f5039e072c2558427061a240c09b88f3039e07244a48a5b01322b2209bc1cf03962c4c4798aca81b304dc3b38a2d129604dc06c862d1271252e2fa81c9039617ec00683a50b3205ca09bc98f01b22a1c2fa860107360e3c25481370522252c111872092972ae4001839b071e17d4300898f095204dc1488a8701b24d5c12685ff084e252c34289030c320f1c22589fd0616297a4fecaf127c22e724a5c5ff150e03649ab8601131e109c2fa84a9026e073c0e58b0d15c22c4458a8b0b29420fdc826894b010a27f255cc39b071e17d4300898f095204dc14880d90c5a418a52fcba515f22e4c5e1415787ee2b3a09bc0d90c5a2a1c0e781c9072a0e6c01f80b1026e055a4c7c0d9008e18b454382f9040e077433f49898daa28e2084c1c9039a04244c4896f0216263a084c1091572041c52241098212041452f54bb80ea431aa5cc07502e552a6586917b15e152965788129164d240e481912717194fbe5808ae1234e2bfa953d2a717554f865c98bac8407088c3118202a54f1bdc5d94b938bfe17d430083cd07ee12ac2138684955712a414680b482af01d4a548a2c81b32a1c83380d90c4a055c006893995562a1a481d12717260fdc576485d8732073c1cd81cd041609049f787f685cb0cdc2ca80be81b3055c172824d001221740e481cd01b2047c481851d17022e245bf887b04f64a9a06cc1cf039217d430084a907360e3c14680b5001221748d880d912722616139827b171124e60048005039e07240e68247130a24e451988031f5e0f541ec83ef00ae041c0358ae481b30e6c1c7828d039607345d2827b164a275c4c280d9143946c68d88b9d29422e928d8c481090a2ec27e1c1072271240e0e481cd023a0b8c8d888d39f46471a42ec1cf039217d430084a907360e3c14680b5160e217458a46cd962a071458346bd85f604720abc1571f86234c366800b27c2240c0e481cb02e20c8c2b28a87049a073c1ca839b206e092422588091fb2099c21a86170cba11dc05a87370d361af4a524737872a17ec39b876092071b34005890311a54f8600588d30392072c0b98903945a198c48146cd82ae234c0e781c9039602bc05886cd0d8e4f840b9876714594f862fa85fb29724f842cd54b98392072c0b894a327c30e94a524fc382ae234c1728a87039e07245ce8fc304da02d40578477006a2bc49f09067164d4f860058015266a2eb4309905b27bd3f0e0ab8b81150e3f0c40188091f4207d41059067164e073c0e6919b0f162bc4008803500d13f1e0e481cd1f5e3e841ec81f90a3a3f1a4b5d3e5164d061613981cf039207347d78fa1238e07d4171820b024225ac28e93e115e1055e0ab8b0d170209cc126824702ae2c345c0827305ca2e742fa860109560e3c0c288d3150e0e541cd88031f5e3e848e381f5041625ac5788213175a0dfc13353e187ae266e02d805911b925ae0e781c9039a00a4038806907de00dc1eb8b3f0212042c4b5415785ca17d430084ab071e06144698a87072a0e6c0ab899b04ce185c32e845116120e7c01893e0a95b0c8c0b853e1a7c2003a4cdca8705ca234c1c781850bea18042558157049a17eca568565206e0c8ca578a2d0b36198c4cd54af8392072c0b854ad849a07240e580bf0646092440481731fb228b458186630d062c3c4cdc3a512071894a524157849a073c0e481cb295a12045bf91b104e620247ec899b120623b4a5784330aca055c0b98b52a95f09340448876933709cc24081c9039607344218099133621dc06c90671649))))) (q (q (q (ReplayFast.packedGroup 6 0x6161cd8121073224dc96c8239071e0a2c46881851266036421f80bf0646073c0e6891516ce2ba44e68273017a2dac48b88dd00b624fc2028934922b073c0e481cb04a2092440488010f4e3fb448a8aeb04e6247c50f89bb010a4c4248ac2510bea073c0e48601039a02f43428389231e240446d8915013a09cc2258929170a016c255840511e524de0c281210732073c1cd81cd006e00ac4a4806908324b6411d48d1830a048449980d9039e0e6c1c78b0d16da4b64128801d05162e04139868511a22bc45d6802b083225220c2c1211266036421f80bf0646073c30085fb07360e3c23692d9051606144cf89d508ee28c449b8b8115e2286c5b6493788a224da518c1cf16fa2bb45b48a1b84e61a1249bc1cf14362d9c5748273017a24da50dc25120c9267e1cd8399047217ec300846d01b22b845828b07161a2c24128820d08a22a0a090d2d90242061601b86bc824324cc0c280d9087e17fc2fa81c9039618042fd839b071e267c0b98a2d0242419c1e684210d7a000c005803d051612ac23688f31206184c4e889d51435267e49980d9087e02fc1cc81c9073607340028009023a0aec0f581e30c260902090c1a1087e02fc1c7893320ce06142ff85f50732072430085fb0736073415d8121023a4d0428d803d09562e745858b5309d20a2c2a48573173d061649980d9087e02fc1cc81c9039607341cf80310c32079c0f5899f0446438c83382bb024204749a08009007a05cc51689d1030a0e161c28b53144305f459241858062186449980d903ce267c11190e3073e419c0e481cd03d610fc05f82bb023a00f40e5800902e628b44e88a1b0646061457889cd15d5286e5838ae115fe2c5450bc0151581274630e9044830b0e6c1c7893301b200c430c81e7133e088c0e481cd03d610fc05f90e30576047401e828b0012072c0b985f50c02419c0908399268212ac19189d117022c9c0c293e493a3073c0e58481139a4d6c05e88f4939b120413990291f8e200a4cfc93301b200c430c81eb03ce10fc05f81c9039a4f3c1cc839b00863fea4c2c93f29222e12499c60112661af4004843f017e0e3c1ca81c9039605cc19c8667089201142fa89778ece12c202bca85122e015c4bb4951946243b249dcb7f139a2baa48dc1cf039224fc48d8273122e026450b491b839e072449d891b012e286a49fc20d04262dc2499c1cf03920e6c1c7803d00ee442c05884a125b20a3221fc1cf03920e6c1c792d9157210fc01e807722162abc058443f83924de421f4689a02e4c3221fc1c9039a10fc28e82fb024110fe21f80030d791a1605e8251123d10fe96c8ab90392073449982e302420474a2a853f087e2bac009883716fe0e6c1c7828b001224fc34292530d111a16a4d8b88887f4b6455c81cd039224cc1719455024214fc08e839b071e0a2c004893f05860c8c21f8aef0d0a0f6423b868911d91a1641c8fad205110fe96c8ab9039a17fc0e4893305c65154090853f023a06841cd838f051624fc0e783950c0209cc05e8685126a1084213861f12a2503449b8661087e099c49c4685839e0e6c1c7828b039a23741cc83ef0d0a016c5228241122d24fe5708b0b002622bc57083ef131e0fd45228b0892670e6c1c792d905162ae40e481cd05f6068435e937d28aa0b0c004832312662c1c5708b0b002644e423b86891f522c52344c3a30c020e6c33286250c1a111436893f90d121bca499c39b071e0a2c2ff83950c0224cc21084270c3e50344a88661087e099c4ea493387360e3c145893f0d0a267c1e38a63086e18944c281cf039224ca4cfc39903960e541cd81cd0c2a186413382e101f60efc510899f13a22aa40458a8e9443073c0e589211282022c477499f8392072c04b899f01062882531c3a30c1a10ec1e34a458c3e18444a883c68d0b00241d1868512060f8c21f8a630c1924fe0e781c9127e2a9c04b8a4494c717fc1cc83950bf6184c288935305c11a161ca839b0d0a240c30f8951088a2754330826692a30e8c21d93f8925b23e4496808b12a127560e781c9039624e48958a631522020c4ea4a63812e026c5314ab98bea17ec55c859b0e1616625c9c565086610d423b89389627211c4278fa1159f1e3c565d1c7206640a2564c0230ef92ae60e4937891a7234c8144a9b804a07624fdc6150d4525260e781cd28fd246610b891891e7073c0e588f313f625240418a9a9547004c5714a5f83960734285935493fb008489c49d788c644524e7c623237d27361fb8b8491db23b4570498f95c20fdc58848ed890a2be21c2cb7f174a17d40e781cb0c020e6c1c78b0b09620a4c13e838511da02644eb496b89e22b8c1fd8b2a90bb2d442b98b8e8ec7101483f46b780f205c218fc1cf039a00ac034806b08322172143c51d115d098e4e689ce826f03642ff85f50392072c30085fb0c4a098c09b9067050e416c30694b1145a05cc2cc942b063e079c00180310d1a147429a86b70bea073c0e4860109561b1c05746b7839e07241cd838f01620a2c3b1431f8c02098c31282872962072c0e781c920b628b40b9942b0bea17ec2cc860d20ce04dc2ff839907360c7c00180290062078412082bf15921a34210851d0e26194435c86b7015e1d8e4fe93ec863f07242fa85fb039628b40b9859902e20c8c30080d9285615941ca876320ce17fc0f582bb063e) (q (ReplayFast.packedGroup 6 0x2d2c5a0859112aa02fa0eec323200504d6833808f8242023c58080db058a0e641ca82e1163604d40ee838315722aba0eec347024213b427984ff16822cec274803121e2445c945843b133d04d60908b1b0bfe073c0e586010bf62cfc09a8b3b0a3611b427f8451129e281404180d9153d04d60908b3f026a2cd406d82c503ba15942b98b4109d213b41c141dd82422cfc09a8b3516360e6406d839505c2023c58082c50c0217ec0ee8b4508e2115488b843309da232c42241dd8c320e7c0908b3f058a1ac44a981dd11ea07f24a9c0310c3203640f341fd873e17d40e781c90c0224ac51694a70c5e07f425480b4925717d41cc81cf039218041cd838f039a09044508aaa91eb04840188b1b21c62b948d1884f07064ad421941358732036c1ca82e1006218641cf81211636023c580839b030a2a4449590bd0aca0c8c0f3803f006a4f94426820b04822ce47d08b4506924f6c5a3408f948604d406d812107320e541708b1b0036254c27684f309fe2d0459d88f5222e2cd4225817d24be023a4a9c12101b60b141c18aaf11eb0e5406d8399074a0b8447a81350242073c30085fb050e0b9459f8b4b0ec212042418b3d168e189ca588b4508e211543a2895291eb036c16285ff0bf623d42768a430a2a271c1728382938f04844e3407380e6028a521d067024229cc59b801d232e036a47ac0db058a048447a8923166d25561918a4291eb048447a8a45049a04d4090801b12562cd40be943e9257048406c8287155d23d609a8121039e072c0e69067163624ac47a88e101ba2552495c121026a2a0c8338b1b0036073c0e481cb0c0217ec5438a8502fa24ac59a808b129e095c5a28a8f08da10dc49e4a8f8242118c3be91a5167d2a1e09a81cf039623dc8338a8582422c6c27984ff16822cec27383db21e12a0e09a80950242073c0e58a85150623dc8338b1b09e613fc5a08b3b09d2425488b4a83824204d40e781cd150e236c541892a950f180404a85f50956048409a81cf0392072c0459067163605f459a828700f22d040b984f3212a253a542c1350242073c0e581cd11ea23844aa8a8381ba29168338b1a826b04d4522906714e704841288b36948b048409a80db058a277c8338b3693bf00747db49c78dea2d2a349c01f232104d609080bd15ca025406d82c50bfe17d41cc81cf072a18042fd839b071e07341709357167204d4276851b0a2a228459e8383050e03641458b3f09562c4c240893908610e0e0908b1b00361a4a143c1c903962a1209ac121017a2b941cc80db072a0b8458d801b0052073c0e683831142474c8788b3d07de04d42798b41050e139a09ac39901b60e5417090f107de048459e8135167e120493e413587360e3c1cc8121072a2d0c06d82e1222e112c87883ef0c3207242fd877d08c620fc441888b0eca2d141ea8f2901322d1c3b3813514e50e0e09080bd15ca2c6c00d81cb167613fc1c1877d10660ecc0428919810e271a1c1c121163613fc1cc80db072a0b840e781cd03ba01c41f7932881b704842ff81c9039617ec1cd838f15062a9c5548b01070624640e889df0d1e146c06d8085017a26a49ae80970516276206dc1210bfe17ec58d851b01b5277e09085ff0bf600b40148b1b0a362a3a48cca8307062dc40908b3b08b62d14330844b15522c042ff8399039e072c1ca85fb07360e3c0e68b3713be03f42888a870d1e0014013837d15ca1d8405e86a30c1e2d0c121944b148a24624efc12107062a9c54185ff039617ec58d851b05a6277c06d4b7182422cec2288b3e870704845538a8307062cea557c6f716812aa60908a8316762a9c5578aa913ce2c6a557c12115062cec5538aa90bfe17ec28d8395071e114459f86f716822ae499b90469553048459d801f039e072434780050006009c0588ae508ee2aa42288b3f068e1f2c59e4aa9803e04841d9882d105e3ebc4248811167a0d1c2188b3e954f04845418b3b0396073427684ff01fa2c6a548c1c903962a9a541caa902422abc5418b1b00362a4427686929573164c0c24aaf82422abc58086f716822a0c58d839507360e3c1698b3705822aa430c803103d60ce406c82670b22118c94b4aaf82422a0c58d8aaf05a62cdc16082bf2152186401881eb06460b8c105824d15522cd40be801b024246cc000901d0fea1e8c04680bd012e4d740f88b38955f2a44276812115062c6c00d8aa90d271a4c59a4aa982421bdc5a082c106462a0c58d839507362aa459b8619006207ac06c82670b2601e411f4aa9919e09449004aa780ea05c2548c1210dee2d0415f871909cd2a3e57280bd01b52a162c9893d80f205ca471c3ef21e1036e0e781cb039a24f447b80db11c52a0e017868e94c704845a88b0914262cea028c1cf03920734483805111ad29160908399072a0e6c1c78ae516860fec59d4a318732073c1cd81cd048208ec01d802900d5287e0e781cd005610640354a1b8efa1594a1249cd8daa115489149bb8a16139a4cfc5ff0c02109ca0684209293419c571493fa78a01f498c4181a0ce28820bfc18102fe209a49bc0bd15fd24ce225830c80c34f44030491fa01a07da48bc2e32561245600e8b6a91bb2dbc8338b2891a31be457e46bd8006424221fc48321ad0486090803d0d7906160e481cb29710486090843f017e0c8c49b818515c22c14009825124c5) (ReplayFast.packedGroup 6 0x6a4333844508ee44e4512c6f7174d246602a809e842b246410a8a5b0efa1e044278fad144a2d542198565017e0c8c124906704a22d32512ca5b035228948fd927e944b246451281a894b7246410a81a908a22d541728a258bfe07240e585fb039a144407d8005218d246610a81a90bfe17ec48c845116aa146c5d9927f0dee2eaa48cc2150352246452d89e716c607240e594ba92fb0b245124963839607344be896294b707240e594bb1639246648c877d109e036452d8431086611dc2b289d5017e09b456ec323205525f60e781cd12fa020c46f491995fe279c58b464183320574a4489c687ff13b49a942c9839e07240e582c907f3269404189088593073c0e481cb0116021c474421581b217fc2fd82150a360b242ff85fb0a36073c0e58b271766296c0be84ff123223da164d0f7109e114499185650ae613a459489e7177d085687b884f0396073410a80fd058a419c4918b6d23222de42778b6f09d22db42b29322842b03640d485ff0bf613b42888ac5074a0854539863123f211445b68baf10b600b432f94a70c82079a10acac501b243dc419821523222db45d78bad005a185c1d8877f07e6079c1f78af1173a4d5c518421581b2023c7c487eb21ee20cc0df91570762114422b845915ba2ecc5d6825112460ffc1fc8a25059e0b2410a819d0336209a59dd0670a352ce61919452966f188c83a4b358c5a529a320c6410d3d2c6e16289de96032c6437c8b0e95cb15dc5094ab988a210cc87b884e955f01dc9d14aa9804e4a2a516c07727f923ce5d486f5174d0d96121872083f72e6c37a8b98835306a40fd890306ca28b45c788f3161206142b2894b839e07243be902b109e09b421a8477016923ce1b28a2d129606a448181fb11e528960e781c9039628944cc808512012a76128825716d252c45ca4a03813a40aa1b2c1a903f60d9458483a3120623ce815827b11e62e5a481c01b003a2c8c8338b6891e71e047d6824904a2095c5b48b950b9b185c3584365839e07241b2803f006a2df45768013205609b413a80b509422e5a1b2c0770bea073c0e4838f016212843b841a983f6073c0e4890301b228b44a588f303522c3403a8365217a02bc136824b101220047f68a030b9a2bc2501c01f005229cc5b645cd803e466c593906716da09440ed918d058a19fc5c043658bfe18040208035173a10845578af0835328b406c801f08a2498c0d48aa9129906a62288153003e073c0e484770352061405a856504da404c99141a9a0562b5404781cf039206fc0e68251049e0954582906715fe0d9404188df035224221b2c08f039206fc0e581cd134a258c0d4c3650b9a06a409591ca929b073c0e5894d153a020c5014aa988ee0c1a479c90301b2007c0fd85f50c020254543826d04e6275423b84ab095e189c4798451060d23ce06c85ff0c022e04023820504162aa45b69357245e2bc45d6842907f623ca554c25124020ffa547c1cb039a257c042897c9207007c0fd902b04da2a3c00f81fb0bea0e541c7890315522ae435b833900f21114332877095730e541c784d7050e0ce405f856527e61e2c80f880915fe0924833825116092aa652189d4920709b400f81fb15522ae4139890315c92bf65cf828716a5240e0fd801f0cca12645218a8f07461e2c404824904a2095c314890316e61c8417c834927ba0822481c5ff0c024d5c21088f312a2240a572c66507461e2c404824904a2095c5b38b870c2e415255cca8f27d92abe1fa88f2955309b454785f50c0212c4554827b04ea2aae5538b06955309b458a827317122a9e17c9284951f007c0fd85ff039e07243008077068e2a1c13680b5015e11dc250803f006a1084547827515f22e9454fc3f524f92a3e5bf8aeb07ea23cc1ea824d24e52a1e00f902a948709349314a1184f640aa47ac02701f51f8e0e781c9039a027404d88d683f70c8c05f86b70586290c1438a910aca07ec3f1801f27be3fa499147e381b20b8c04785ff07362da45848b8f20ce2c8c346801b0a3a1df48d3884f15da2e4c9ab8a1083f70c8c05f85650d6e23d4002800914860a1c54880d905860b041d285ff039e18041cd838f039a2a0c5848b8f003a09443f18433086a2e4c22a8477090228440fd8291172a2e349a78069069210a23f1c2c50fc62112542c65d20ad2a0e0128a7384a24622521c323017e23d42fa85fb0b3e255403b832305820b1405f8565011e4fac1958b19003e271c0be8b3320ce248c52148f58392072c191817111ea419c52182c1148b0b144914a4396f60cac5a648f5864607240e5817111ea25565a8832b173523d619182c30392072c0b888f505f225524e3c199249925565a7832b171523d600f808f064602fc0e481cb0d6e05c400087b70f021f342fa85fb0b3e0b0c17182c1058a159447a8b65166605f47f8815f01c613b40cc8129020e139c58c8afd0a6a409c8a58ba891eb1e2c3fa88f503f20cac4a7c27516c123d6332844509420cac465d1c716051ade05f85f50392072c2fd859d0d6e166221dc1c9039605ca1c1c02722a907f62768fc8826b202444493e70491036e1288246811f04845a48121026a2cfc04780db058a07240e583950c0217ec1cd86f50dee2d2c5a0906714be0b941308b37167611b459a8251003a11440ee9314826b048406d82c5026a2cdc00e86f50dee))) (q (ReplayFast.packedGroup 6 0xe640e781cb072a07345b586410f22217416493f100d6009c5928a21174e0b8412882d3137921761cc839b0592090a3c8c641089a0374006844b039e0734038866d95de29641648ba08c8317fc30082c9083d116601490e2889b06a4192844d08af183c3308453874643ca226c0dd003e003406e844b0efa20cc89791ed01ba1e043e6800d0896072c0e6912723f213b42268bb709e223d4595444d8352003404784e90aca10f421b8591204e2f1c588832b20e50c9606e800d089618042fd8b5308ea0b2400f899d16b90b260d4800d0cc20e8c30f93f883f74b4c58b419d839e072401a80ae81bb240c06e85650392072c0ce893d0353525c006419d801a18042fd846d16a2067423b80dd0aca02fc1ca838f0672199c224800500ee2c2410d817d1646419c5b48251035106762fd8601001a11b406e85650392072c3be883f03f60b245c8893d011e067458483470f262e320cec19d16a10b260fd85fb0c020034236828716a20b24584819d843605f40ce42c98bf61804006846d01ba15941a38b8d23e644e20fdc5fb0c020034236877d107e03742b2808f059207ec1a38b8d22721e4c28e84eb17210b2606e8565042b07240e5893c83f72c245b4878120a600047f6808f16a2086c0cc817d01422c8c04180bd15da009ca4c81da83530e540e68b1b2101037648180dd172217ec300800d08da0a1c0d48b8d068e298c19189550b2202fa0d4c1fb01ba2e442fd8601001a11b414384750cc216449b680bf0a3a0c8c53180772296112206ec00d039e072430085fb08da037412681a9068e2e34481878b0592202405a826d048d06a610a800d0bf6180423680dd1612112c126917b15da06a42264215801a0374225824d072a0e6c5a8890324c2523c59141a9872a0e6c1c78439087a15241309357051503762fd8601001a11b426b808f064a06a403c8077087a2d445848199042a03720d4c3250bf61804006846d011e135c09085ff0bea073c0e481cd03520d1c5c685410a42114c22b8aed059202c405a803f04da1df40e08b7d107e3e843f883d703f201649e242c98592023a22bc08f0bf61804006846d068e2e34290914b204d114e2fd8601001a11b41a385ff039e073400e801316d22bb401a90e30cd906a64818b09064a135c2268b51043605f40d4444d8bf61804006846d087610dc2fd8601001a11b444d93fe864b17ec300800d08da07240e58005064a50040b94325802200342258b51064a2c2410d817d1646009c0168aed16d209448bd43258006001400885fb0c020034236808f039e07241a380b1171a0b2623b913c848b3fa4217421589ae522a06ec1cb039226b40e689730bfe17ec591851301ba29c20d4d48b164506768338b22801b023c10a81a9001a28bc5a8819d16120664122839507360b242b280bf064609848338903227e2c8a164c215033a2c240d4800d145e2d44122824d1206086c531817d06462c8c83382c1232e2da20cec215001a06a40ce808e848b08540d4800d145e2d44047897d03322c240cec077068e2abc516837d171a11dc5c88521120644e20cdc96302ab0f8404280c58116236a006c00d0592159410a81cf0396091458480d91206023c5a8897d033606745c78ad90392252c3be878b06460c940aa884f10120b0c1f08433086a041c226845308ee02d41368247049e021c06288f90e2623f2164c215048a2c244818b8f001a17fc2fd80bf06460b2442e8b9109d21e2c404824904a22cec5b443e1839e072c0e6896312be021c46a42c9817e0c8c4a54245811e08540068b51033203644be400d835208545c781c903960e6c1c790c7066e003403a80d9017e2c24481877d0f16213c4048b9304da077c1488a9d048d086e04787850f9e190210ac01f042a086c1cd8395011e09140cc897d04c2099c30b87810f9a3e243fa82c90352199c1cc838f20ce15a41f084410aca41cc4e3832302fa0b0c1718a1d238e2cbc314906e87c30e6c1ca826104ce185c2b4808f0382402c0cc80950cce0e8c2fa860108ee25447f380a1017a0f8482d84b087c3073c0e68499059a0f74518827304f601c461d42458352085451786670746115c1be8591266e13ac0028009088213b43be8833039e073446383b116be0fbc874806b07c22b9c83a824488af06a410a8a2f071e0e541cc839b24861bdc5b1421b83520854517808f07320e541cd838f04362c0c03b8347155e28b41be8b5308ee44f4921421b8352085404781cf039206fc0e5839b071e07343c88005001201dc56a8aab167e2d0407d89e315fe0a2c0be88f712ca26a450289d9025a04a40ce845708b20a6c10d4b418bfe17ec28849e3811e07240e581cd01f62bfc0be89651352041417c89e2967f072c0e684ed250203ec57f4aab8cce04842fa8399039e072c300839b071e07342c8936d017e110428e8323155618b43b38291096208241ed82e3057601ac2b693ee955711dc5838a7b162a126489c8b0a8f2306a410a8667039e07241cd838f039a0df422284770f222c3c1a38aaf173e1df441f83d507de0fd41f98af3176e00d403892fb015d1e4610a81a90cce11141cd838f0f220d1c24c8291162a2aac52dca7b04ea07041918fd28f23085404781a90cce111c52d852116162abc5d281c11f422cf45bf879104ea0b2408581f8967b0be49a14a5b842a) (q (ReplayFast.packedGroup 6 0xd0e30a876481c302fc191804d024217fc2fa80e1176229ec5c080c385f2030c2a09285064b09b481540e18ae60384103c477009a40b2070c0bf001a04842ff85f50732073c0e485fb07360e3c0e6831f27fa02d40028009051a0be410380c30a8222848eb82430c32419c07094b681870be400685ff0732030c39d89cf0e550c7e04780bf064601342b98a1302420e641ca839b071e0a4458a8a7b160e0be4942875329422c2c2908ad083f711fc8a24131872a0e3c0fd838f0bea00341cf81310bf6167c1498770858f01349d0808e85271894841425988c6198434d421b8ae210ca098c38f072a04c40fdc339017d04c600686190bea0e641ca85fb071e167452f82e1208d04be1cd8601001a185430886f3072a17ec3b285ff07321cac30c808f039607345bc8bc9179a2f1457d86d5042e25ec4dc8a8d151604bc098886a835300340e781c9016a01dc0ce80af086e000c4cf83c6834b10cc5ce41138c560fa2085c5f5039e0724300948482132c9c2418b2e81bb023c0e48b81169e2e24241819904f628ca050c483086101360268011001a023c09085ff0bea073c0e481cb039a037400d801d00262c7c5748a5f1142287c5b789150a82002401a80a10a421a3c58281090332042c9a88b4c81bb0374833801b1545037600681cf039a106411a8070809b0044006808f039e073406e804d0036004c8338ae311424d5c5928b21022614740288b2f034e2bfc0d281050345044e00d801315c64d5c0e6800d039e2284008808f0212044c0838051034a069e0e6800d039e228401a93f7251624aa0d2cb2f164a17d40e781c90c020e6c1c781cd15fe0a4c258848510862382089c01b00262b8c9ab8b21039a00340e788a1164a0c7c01a805115fe068c597410b839e072c4f2807d1285042604781cf0392072c0e6810b127d037e7ec927480a3003430c839f0c4a18343328136809b037406f801b009a01444a440a1811e04842ff85f5079a14842a080a080a3044c00690f1061a186400881cf039a22840358009006a014452f8b2515fe069405084e3021211dc2408485164e50645974109801a0e7c2fa860102120f8c84241a5801a297c592851d079e042484a84ea8227073c0e481cb120e01f44d14109839e07240e589a700fa242a028c1cd001a073c450808f024217fc2fa85410142419c084404d83920734028804d009e25ba070c00d0c320e7c30085fb0ad2529c23840df81ba038406f40fd8bea0e3c161873d20610386006801b002603841da80fc82132c942908b2881fb14740e8800d011e073c0e6906709ce2b8c46e88a10a422c92070c1cf0392072c07088e901022692070c1cf0392022403e890881bf0fbc06e800d011e04842ff85f5039e07240e6801b002602848338ae311424d5c2a08b2516420f5c41c883b107e1f347d687c12022044c17182c30646037c58e816302ba1594044807d09d20ed448440dfa0ce003430c8011050e04dc5618b2e81bb0074006801b163e297c5b786f716f102860e781c90396243403e89aa80b7073c0e6807127ba01aa006c0a10c56003400f80dc801b037c00680e100b606a403c83a307320e6c8338243070608ea006c6010bfe037c20f81210bea06a402d82870a8200340e481cb00f2431c35b80dd0896023c0e781cd00e2449c08482bb034a03f427691b70759069607080df8c3e02860d480a1074600349fc85fb035207240e5805b00f205cc14385ff039a069428880fb0022000c01380de834b037400f81a90bf61804006847500b6028414383a30896069486f878b23da47e407087eb008e00ec306896b0c2e2edc5b78905170506960d4800d0392072c02d807902e610dc06e844b000603840c0c54d07d103860d4805b050e054c06e800d089647b48fc80e109e22edc1f98afc81c32cac1f98b2481bf00340d4843701ba112c2ff8601085247b41f49126814306a400686010bf6198423a405b83520e8c0068181064a198402d862127f1016e06f81a903020d1c06e80e11622007c10d817d1656016c050802707de07ea050c0dd27b2003202dc0dd011e037c0d48181068e0384588801f0f02414c0cc85ff039e072430081cd08522bd405e890711ae028402d847711fe4d3c51840e181be06a40068181068e03742258a5901c20fbc0d281fb15c2007c10d9359034a069a0fdc1cf039a224a0d3c0dd001a112c00f83ff23f1069606f80dd001a112c52c81a903020d1c0e581cd0022069457091f9043613b40be8ae3005a03f45228ae8834b004407083ef011e037c0c081cf039a01c40148027041628c49a7833b08ee14740d28fe714a23f3a0d2c00d035210dc0c0834701ba112c57f8b0503f61fac418915709da13a494040e1801a0374225869681bf03740d4800d003e023c0c0834716062b5c22581cf039206fc0e581cd0efa1e2c41987eb089a2b9c01d864100e201ac1058029004e2d3458e92f922ae0764960854709f60d0c16380df01c209644ad88d5034e069425f88268c83037400685a7803e153a226c18101ba00342258a5916ba18840d483250cc20e8c9fc4325801a18042fd84748303003430085fb030211d2164c12923d21eec071418185920034226832501ba112c33680dd003e00342d385ff039e18040e684590052107c03580351616060410d42c981ba003422683250b4e) (ReplayFast.packedGroup 6 0x16c1438079068e04f405e80fc827b016c0e481cb218e2c0207ec1cf039a016c473859701fa1be437b8bce81fb016c14386b70646072c0e681cf11aa00340268a4311b6095c0458bb908c6237a05fc0fd00b607240e594bb01fa02fc09e816f16521bdc598416f801a072c0e6802f01f203ec16284ed076e248c46e413d85ca016a05fc08f01ae03f402d804d001a04840e781c90396073486383372196002405f82e3234e04f445093ef21360be4575413d81b201340068b9d16162bbc3be8a1f27ee213c09e8b9281fb0134006839f0bea18040c280fd173a12ac585877d109e10d421991b101b2115449c8ba303be0e1207ec1cd001a073c450820714be023c1cc81c9072a0e6c1c780d9079e2c9c57180fd017e0c8c49b884d121e24bc4738b2d020a094430a8945254a425a07ec00d040e297c1e78b2715fe036402d839b071e03f40b783e328a60a2a1f1c04d1fd22e4a07ec00d14be036459381cd039e228402d839f0bea18041cd838f295e0c8c4268b2d0c2a0f8c023862f059a003c32e8031052212bc07e43e395fe0e641ca839b071e0a2c8378b931fb640a21e7c207079e2c340e6800d039e2284578808f14be529405e853511c90f3e047804d0efa213c1e78129040e036429a81cf039607344b388e5010625fa1e7c1cd001a073c450839f15c210cc21a848315f2189c22a8af7070b1854962418580b62a44191804d030a252c5ce418580b62a440c28075281604ea103c05b0bea17ec2cc8185040e17d42fd85991602073c0e688e7039225cc2fa86010132025c4c889870d9e12ba103c1cd001a073c09085f50bfe0e142a088a10bf6166402d81c9039605cc0c280d9000a081c06b935309da2c041db8af311ba02f4128892e876f01343bc42078bea17ec2cc81cd001a073c09085ff070a150445081c900b606140e581730012023ca52820723ae0edc2a48b00876f0e641cd838f05220a2c02882f904864f521d6c781109244d21c2c5f50bf616640e58a0d039e256406c8083154906a630a8463124a00141e341a780564a2a0cec481086104c64c28af515d2083c575412f8c4241d207ed1d710a1030e31091be80b700341cc83950262016c52f80c30a6a13ac07e82e10e7a0b0207ec00d073e14d4275862b01c3186406ec7390c19030e098805b0186003452f804d0bea0e641ca860101c2181c33180d9095204bc170803101fa079c39f820b05860b8c17c92b101b904be2fa813100b6030c30080e10cc612a402681cf03920e6c1c782bf0cfe0b8c14680dd0f1602d43fa91c70d9903f607081310e7602fa070c05b001a297c1cf8399072a0384275851d025e0b8430c87150c190386006805b009a04c4061819d167a1df4427878b0fea50342ff83990e5603f4171856501c21d9c0e781c907360e3c14680b501ba07e41398b0d162a528421a40dd839e07241cd838f051a02d406e8b06833b04c402d80c3001a297c1cc83950a3a138c09782e121e2445c1f7844b0aca01343be884f115e0692097c13100b603843b380c3009a023c0e781c907360e3c15f867f05c60a343c580b50fea1b347e788cb01b9038606185f50c021d9c25440c38bea18042c8866726da13a43b385350186110494b84b0818700341df87150ad1016e098804d001a073c0e6805b16b2030c333940d16ba1d9c0708b53114218ac57385690c3218543c58b4d16be1fac8ca40e1809a023c290913916c211dc2428a2d1605030e02d8b59011e04c40268b550ece2d840618b530a4249c2061c05b026217d42fd859b0ece02fc191804d205609b44a78aa7169d016e098804d024217fc2fa85fb00b603842cd80bf0ece0c8c06193cc81c3016c098800d011e0e640e781c907360734333940d176e0384450862b068e2bcc2b48b0f0c32066405e8b6f0486085c47f40e180b604c400686670ece2eec047804d073e0e6c1c78b9f01c24e945c1828d279a22a41918b0f035202fa070c12107360e641c783950ea60034333940d0ece2eec02685ff0c0a186430a872b16de2ee43cc90691705016e0988767001a04c40708667281a1cb40e781c907360e3c0d383ad051a016c1a38077035202bc0ce861927ba04ba02dc13101c2069c1d6839b071e0a340478565001a199ca06872d009a04842ff85f5073218041db85690c5612c402d8427048201241e783e3005e0e1429087e1227224ec4c7891b11d90f8e006839f078e10f400743cf801a17fc2fd90670a2a43c202dc04d0f0a3fe4006808f0056016c83383850a421f848da84e080b70034015804d011e016c1f787e1174a296c5bf43b7801a073c2fa83990c020e6c0e6861904760f3c450802b00b64fdc25883b724dd0f3e1cc839b001a186411d812e875b0034333940d024217fc2fa839907360e3c31682f90e561c742a0834705224a120d3c00d02620384333940d039e1cb41cc839b039a0eb42b48619034e2284121812f8dee04ba0d3c00d281a17fc1cc872b075a04841ca839b071e1d4c3cc80bf0646069a1d6c0bf064618b431581a7834e0134006808f039e07345e18ba50a421f8489c83ef07ee11dc57c844900560c7e004806a834f0134006808f14f62dfc3f0889d12762c1c01581a681c3023c09885f5039e072430085fb07360e3c2cd80bf06461d9c070862d0c560a3425480b5063e2c345d8889d1739)))) (q (q (ReplayFast.packedGroup 6 0x16c143804d0f1620240458087001a0144231804d011e1df441f878b1012016c04c889b08ee1e4a04cc6f912c22f2a045c9611771021e02d81c9039602fc2b28172810b15947f5405180b6013400685f50c0204c409e8051010a0a1c52f80d909562c3457f816f29422c543c587eb162e233c58280fd026d0216585805b009a023c09085ff0bea2c3c2a085210efa213c0428a2f160102160e580d9161a05540838433010e02144e44051827a04c402d800d024217fc2fa83950c020e6c0458079050e066c2a085650132099c130892500a212c204cc0bf009a023c4be810701323f0c0d2408b811e17d40e7860107360e3c06c84ab12fa05bc4ea809905160314082810701161c64490408b820e25f404780c5020a073c04587191281022e0e781cb01160be44774107811e25f40628107039e072c496413d8262016c02681c903960f3405f856502ea0c8c09e81df20560f3405f8565033603644be804d011e1df4427878b101217d4300826d012e02744ea80c5095e041c0e481cb00b60f3405f856502ea0c8c0e6800d039e2284047824904a20854a52906716d908561e680bf001a0e640e781cb072a0e6c1c785710862022c47c83db061a1d9c83c41df827a04c410a81de818b073c0e68963018a0f8210ac3cd017e159482541df879a02fc2b2819b01b225f40e481cb00b605d419181cd001a073c450804d011e17d43008af3017a280c9e8816f205612bc13682730c4e2e0c9428047040a082c02e812902e62ca4002916e827b0f3405f85650336073400681cf114204c45708155027a2c3a0cdc21500b505560e481cb00b615940ba8b0d0ae20cdc58c413d80b6003404781cf039a0a1c52f80d915fe04a40cd41318392072c02d807502e604c409e94a3026215940068a5f02aa00d409e832301b2073c0e6819b011e01344a594a4834b258c0438a8e82df072c4a68929010e02144e2415580b604f41918075009a073c0e48325015d04f6548805a8263016c5178aaf071e17d43b8410b8876016a07ec619001902fe05f80fd00b607240e58131021601e409e410b817e03f4026877d109e042c0e781cd034a03642258154826302fc07e851d00b62e7c92a88f2821702fc07e808f020e016c0a9804d001a0e541cd810b15fa1e047d6813104ce118c51794048263016c14380bf01fa00340e4897d08c62e8c12b8249144e0c8c2cb86b68217023c05f810701fa013406c8b9d12fa1df422585c281fb147402d804d001a023c0e781cb039a228407e800500f20364085833b027211dc098810712fa112c1da80fb048a5292098c51d021604e423b833b07de016c07e807901b2073400681cf114201340e5813111aa236c3be81c1109e1e7402f808b085e2bc2098c5f50c02016c03a8079027212bc23b80d9001a00248e181cd039e22841cc839b02de090c0e6800d039e228430085fb02620f84a5a847082df17d4300805b00ea01e4257862f00121b3c1024131809a021404182452951042e02d80fd00f20364006851d0012470c00281cd039e22841cc81cb07360904a1a813107ba016c03c80d9011e073c0e481cb020e0ef207ec51d011e05bc08380fd03be0b940e6800d039e22842fa860107360e3c06c828d021612bc21b83e307320e6c120800d286a0f3a172c0fd039a00340e788a1073207240e5839b0c4e03641ff8241077650d409883bc83bf14741a382e5001a072c0e7808f020e0734450851d00b607241f1844d03be05ca226c60107361bc41cc8241001a072c02d81c9072a05cc0b883cf0c321cdca1a825904cd0f3e1cd83990482073c0e481cb072a0f3a1f1c1cd001a073c45083990392072c1ca839b000600c48e18243079f04c413083bd91fe265c0418a1481fb003402391e101fa43141a3862f008e073400681cf11420e7c1cd838f05221132103d09f079503f609c833b008e17d4300820701fa12ba103c139001a478419d862f008e07340e788a1097e00341cf85ff077905be0e6800d039e228428e839f0bfe17d4300816f040e0f3c257862707fe0f8c023833b097e0ef6363908b077a183225fc0470c4e073400681cf11420e7c1cd844da5ae21421f1c0d907c50ffe006839f0c0217ec30884052386000c1e3834908e10f8e0e6800d039e22841cc81cb073609041f183bb801a016c0e481cb00060fac0b981710776139ca5143cf81b2073400681cf1142147409c83cf09ce10dc1ff800307760f9a21bc62120750ffe0068399039e072c1cd81cd04820f8ea1a813107bb257446c808312e90f3e0e481cb00b605c4a518172840f05bc28e805b0392072c172820702e10ede30283dd078d0b96006860107360e3c31384990cca24941f28139080a0a2c3c64207827600340e581cf072a0e6c0e6823f11ce25a413380831301077e3088621080a0f9421b83c6830b1864987416f839e0724020851d0736502c0578347071e0a3419d80fd80b600341cf85f50392072c2fd90c7217a05cc2cc83bb09cd02fe02d8153017e03f457e81cb00f2072409ed0c7280903f602d80bf00f20a1c00681cf011e07344508347027a05bc07e80bd0252016c006808f039e07240e583950736073486386b7030a2ca446e802f01f2419c12882bb04c224840828900830b00340e581cd076e1be42769355166505be02d81c903962bcc86388d081fb) (q (ReplayFast.packedGroup 6 0x14d41f583e500061d8c12784ea84c3184c130907691930e849db41cd86ce07ac0f4831103990a9630c82a49153156c8b948a18a7a125c1f340a78c464a8401c839f083200ac3da806d099e4554053929491330a041004893a8d2157434a90b490d7116c12b867a90bb008c9af48518062186446481e7058a082c9a292e909da238a421d1c323ae101441dc5d70675202e27484e70afa149c09b45298a0a14a22edc59308ba118403c850b0a0604dc40585db2841202e0bc8173069e4e323f1d1d5090a202a3e5c45b26e10a2e153823907160a2a3e0c48308a210c23c8d0a900de4e64878478d88c6372219dc02f078e4244261832683bf4d3c19d84c303bd1e0e95480628a93442c2a480b88ef31de41f992308ef346a47194765806e46f23a9c037004e05042694751a19a0762269c06f00d2134c20f474982e60dac0bb473f8a3a49641d841fd89ce15940fe4737808a0fa2398c44f25cd1c360cb81728dbb083c54d46cf907a20c41ea9327075d0b962c982e509d519b629b866c8d9b16048fb46c78a164f8a085c10b09d51afe285927e8d6f4a4407d46978e9203ea172c6070b2601e4172468f87e645a43bb46818ba2161424781368cdb13ac022810a8c9b13ac172c2e509d112e61f0906126f104fe25c86a9027e22642444647807643ec20392188c83174425746358a0e13a2319c4410886181c00283ca8c070d9c0e642a3a77643f41514601856a19349c245ff882a41fa0ddc5d5037517ee12882571c090c861908563029d0dae1b581bc8beb430c45f45e98b72179e26581368547130415145e5a60a33222e1c20928c2429c161834b86960da40984371803a096c22a86d50e19081601880470c5e081497890a9286a0dbc1b84155924a185411f815513ad16a628181368b37095c86887310491153623f827520291526264945a8a8f187430790d48a27189c8604511898a04da27dc53b07d912fe69282131a5d12f61078be68957102409b4491892204da252c20d002e1fc20dbc1b70375121e12b8d3088f734d473e8ea909fe34b2235c6bf26e511360128fb288773c6c2b98e2a885f094c72e42a38546031a216c02f0a160032207c5952196504c4b843ff8c5e04e4a1985d1026d0d66002814101f20d64a1b424f8ba216c4281824f026e05548e84051823e04942ae805087c700f40d6811e87c34de429c80c502da13aa0d2c621008a43047d58537034a191c2e883b72866160409b43dd8baa176c27543cf8282047a1e0cc6f0ece31ca1dec4c308220f1a1ddc5d7078e130c1a343b789ce1d4427543b58f0609221cec3a520e90e6e207803b00d90e6613991e4801b003427341f5a01e07d21cac0070c190e3e00c87ca801b00349904371801a2ac21a3c00d262d0c9e006947c862700341b842e5801a1b72163c00d0bcd0a760069324850f003488c4277801a447a130c00d156d097e0068a0a849f00342524245801a17a2121c00d0c6909060068680842b003412f41df801a121a0e7c00d2695073600693608397003423541c9801a10b20dfc00d053906be0069246834b003425e419d801a48220cdc00d23e105be006910e82ab003452e413d801a42ea09bc00d0c0504c6006839c82570fcc8b383d482430c2400c91b682270034319410b801a18141f685d12866139c36f85e4820f11740858005088903f600680fd0216475c21b8009020d042e200845d088a0f1c004921882130034020807707ce041e9928448820b0034231861522260f0c0028003080a100c20083d10d0208fc30185b50d361a8c158938481fb00141e0844481b3007ca3840c585f60b0a05fc077064d023e01894350c260c3434894948117097415a9434810f22447d6848504f650f412386d32141020e03b83d080bb01d40d7927880b7003431585b10a2614d4a19931f07d901461898150809b003401584070a6e0f9c1f58605076e42447d593310986140c98f400d80b60134047808700ea020c045800d0a424efca01400d8116020c026805b010e01d4006805d14be1df4427805108960674587408b817e022c006805d14be28945cf40bf810601343be884f00a2026622590a4811700340288087039a072c002805d01f60ed400481128107016c0438079001a017452f92a680bb016c043807500f20364026800d011e073c0e6808b01062c3404c8b9d11422bc4a5280bd11b60704128879d16da017410589528133016c043807900ea022c0418b0d001a17ec028860108e218541cf804d0bea072c1cd838f079a1e0425590530d620a445d891b104f6287489880a28107013402d808700ea1df4427878b101200342fd80510c0201e4238861501b2112c0e781c90396073421984310aca05d4191824904960954128824f01322c144648953058a082c0418ae11142528409b8b14810701340e0879d0f0a1eec0478129058e020c02e40998b8a003404781cf039206fc0e581cd08f6120413b809d01361f8c474812b025204b42d4882715b62284569408b801a17ec028860100b6021c03c84710c2a01d4225839f009a2c9c57f877d109e10c42408109150a2c92043c08b0646021a045d4af00b5021e2fd80510c02022c238804d010e1df4427844b02161594219800d0c2a01341e6839f20561ac42fa860109524ff45d8827b1619022e02d81c9039652b4006805108c6) (ReplayFast.packedGroup 6 0xe443043118622180a4c3c4a7130d17a62ac85e8944f18ac51e440d80761032512c2532615090e204824292ab176438e46a38c56187c2114601830a00c430c9113061a4eb432d86a30cba18023c1c3f704261e0c8d7481d806e00f4273906126ed1c7e01181290e3d0c0e1cf916a859f4a2c1d1800f252601aa14cc02504a61fac4048fe303b60924123830305320b3c1af881c91ab188446a429d92aa0a72377ce2d0dea38aa15bc2b70ddd26b612889ac9443116c8c14a1f84ea337a2b1c52b026d0de61bc85630e22516250ac393051928361288932890f094424344a584e61292505c19b09d5259e01a806e8faf0da40d744bf855a1f5a25ec4bd12ce12fa378c2b10de128164ae8c47041e30c2501c25707112796315853507c9278e20b90f10aba01aa4ecc84f0f1e21147f68253230d275609d80c491b319fc17c862d0b8522663b39476856701141d080c50c562364306428187ea0f5a0c5c2f7008601d40d6936502e20b0c199813111320a0415980ae82e3062c197817085fb0bf417781308d2f1a5c27349c9804e493a4e3c019138b0fd439fc77d115e20cc39f49bd808218ac52349b98cce164422049ad84ae32ea4d5c4630c2a275c2ac83ca934b1854231892507a226924d4c497091604dc2ad880a934f01dc0208240934b439497084c5064d268e038899f86324e6243fc87f2356448a4cec24d08b1265e1fa899188fe49f2452c8a523de399a4c7c8870026115405e88450f46488a4c3c041248926164199005105a3e844c0c1f712ff4b1c54d497d87e6479a4bac81b20324b4a164c0150591023e11a8419011d25ce29f902e92674f6c7d18ff68677125c245802f064e0cec0e483ca91ab101446a4087890a001433089d708c60fbc04392d086eb0fbc49940b181620dd4059496f874a1ac24b5c27b23aa485c84649698f4620ac04983b302f6508a4b3c20d042e35023d9c7b3018d2596220844500f2167218fc005063d258e73e895f8df23a1a15ac2b50475257660f8e7f0426399a25ecbf1097a2f924adce671cde0fcc73446f398922fd427f8c7881e30d5407844d589aa0adc379861d0ddd256602182f7129125562f985fd0a81254e333844092a3117409b494f87e62172491c92324b92536107875092970b0c38e86250275174600180050ba2175405c4735808a1cd24a4c5c3057d2516172842c9287161c2f985ef0c9a13ac33085d72545041e245810692831c741b68fd68697518410490a7069524fe308842c927b0b748d0493b8c2600b40e6493980ee091249bc05109cd24be27584e9125b14bc495c507026d24a6017861912470b7c490c1cd057d246e87884cb08e1245617c90ca921f00843be490d823605e2485c0310ec513ee31584fa92130fcc39f85ec920f123c22248d58c220fac1f483bd0c222352482c62b25750f4e1fa801907a610d428e8565076213b427249038282515247ec55309cd23e62fa84ad069e065247ac58b27011c7e9e8805e89471c7c38e44918946124241dc03b257620ec1f447bda6fe099a0f9c27303e640a23ccc2c1057e0c8c17188d28ebf0b7c0d047358a7e431234ecc2f0dea30b2337cc570dea315221fc2df0cfd0f065fc86f517ed0dde37a8bf8866308bc0f342bd85ea04c2155c3a513a10a9e00f801b00262fa2141c283188a00546a74283804600645f7415785f2055a130c2611e761be479242618dea1bdc79341ff9e221bd4787415785ce514c0ab828306960afa0abc62d057a0ddc17381570ee23f5c2f882f90f320d8c3954157a8a604ec1bb83310e760a040ab875f0012011c3374157857a0ddca298331054e0614155873b0e6a1a7414083370646055c1e08003008e07fc0f1904f058a09846738c85193e33543de8ce484c307fc8278047030a09847868f531eb23cfc4f48d628783514c1bb875f066109860c2826d008e00e413089030d66120c7839211189d09867d68a4882af514c1bb833105560af439d87350d3a0a9c0c2826105020cdc9cd872d02760c8c136843f09d613a49bc875f0cfe1474276803928be0b7c0ab83c1090a1acc8a683d887830f0478c8f3108aa3f321e0c0d9078237ac9da8d8082af0f3414a81571a02337c3478cfa82af23d466e8cd719b6055c5ea48f581b22f6c64493b5192910fe21f88f511f232ac37b8ca291f323e447e4903912e1e3c52448fd9c86240c72d48f591ea23e447e8f631f02240e240844f25b923f647e88ff8dee3dca47ec4810ae6405247cc4850ee523d647a8ced0dee33aa47ac8f511ef4bdc67a48f588fe1dce35988970f1e092a21fc18511ea1dcc0c2824b1006223c21f8f131e461204359443f849620247ec81850dee3c6c21f8f3691eb388c479c6f71c5523be2428a4a857b0ddc173821522ea06bc17c82bc86630cc4098828d05cf0b9ca3948ed85ae06ba115c83d1fb21e2c00888b8814f08ac05348b1817a22c40e048e9832e147409248e780ee4c72472c009000a42441e2860508720fa2471d3d7007219fc31682f90ebe0b0c1a5820891c3000c46fc62b0a6a13ac46ec4e711b70fb4a1985d10b624ec409b48d98c560fb42ee836d0d864f4a2b0c5350d1911b62b0855d0bfa17dc1e4846c91af04c43028215269a07aa46ac5d7068d2346308802b0b96474c87d83450aa216e42eb83bd026d232e20286210c22))) (q (ReplayFast.packedGroup 6 0x301411e8de50d0e02f41098745123904e608784990c4e19ac232878d217e14b429e410f8932189c4d3810f150a0fe42df846308be336478f8643027243141f28ec500760fbc6228429002602f4109855f0b4a247a321c10f0b7e14ac29d85e88b7f043c1fc8767093219942228441001243142e789650b62041413043f98b7e0fe22f4c4650bd116fe2df866509320024a0c84450b0e15f422f81370a4a139a2dfc4990c4e199494185bf0012506422286430b0e17a622f81368b7f1264313866507d2431429784e30bd21102087c10f02bb1264332815d088a00241fcc5352189057624c86270a6a43141f28009099650642c385e91015043e3b38b430932189c4d38a1307f21f24a0c800900f20fa486284cb0a3a2d447118cd91e4e11d40cc832b0b7e16e412b8249100620243df87d1021e0574093817d01f6353a3e4c3f90932189c33285b31202163c3e48931820e2a423e4c7670f923c9a489c4cd08e924061fc86ab8b661d9c339c5d30b390fe65098767093219944d38445088201e42b283f91c46336479381990656095c83643f9893219942208767088a002486285cf12ca16d42d885b70bf2040c03c89a70d561af4323911701a209941fc8c6b17b23044634819904ae28aa1fcc3f919f2328c67889ad196e0cac338c013042e0ed21fcc26507f206647288e4f0bf602f43a2893087f319cc33883f88ce702f448046718ce219cc537891314fa026c9ca8a3a94271d9c24c8665134e3e147908cf3169e1114220864700f215946328e4b0026284a5a7c4991e42189c5a783e9218a2d462ec81c8969f3c8423084990cca041c31380092832174c548c1c9152204da3c6c78d1bc127e64fc8d4e969b00746924b4b8dee312a5a4c25704a23ada5a3d2cf1f7d2d1600e8013183d2a6e012801918491cde106895c8c77084c31d4331866204c22f3c20d153514f639b90bf0a7a179a5a1c005000609020eac25323820752542c60f07462a1235ec499080a18445a186bd23ad2d0e332849901f92d061398a008547202440087a7110a02441518678843f09d47d28ff6843b087410f8130930f10144c34b3f80ee118c4d5823f0796426428a41d784a211440eb80da967b0ecc867882f058a527a0ebc01d101220043d388311fda024497c805903ad29c60048a70967742449cb83c693a70f744e94b33a10e2bca0eac25303a90ffe02383fe92ff083c4bf92be9663161c2be85a909cd29ae17d8a6a965f00ec0854b2d94862cae8b691ae965300e446c46ff8dfe18f2593c269167a51da251c51d09452c5e0138b16964b11dc4f24b2385c6417a535d37d065229aa4c2c20f004a26064c08985164320fc4844a2f84a64afc7d182488b771c6416143578b760d5c8d040f1800a0cdc4b88a2f0b2e03c40bb4b1f8a3a44ea58ec2dd28a12c6e27482c3058205dca09940e96330b941494753890a454c524460980f20912294c51d0aca270a0b2c5290ea503fe00480050c120b7c07f82c102ca03e258bc609288d2c5616182c10236504ca084a138656284a588c5912095042e29a810a96131bd4436487d8efa213c21a91f5227107663c5902b0fd60c8c43e81d8936b00040e08fed1f422c240ec486d936a2a0c4364b0f8aca4082586c27316171e2c3fa8add83f20b8c56e82c293034044802898096134b1c0fb454180860bdc2a04b078df23e5a402c251100a0b149de434b807e0d2a582c02516071e043be8849160320cc93545418c0a25221bfc55d133e1a5415f40ed863203b40a842ed899e0342114c6070c160bb411487290e3a255432b85530a8102661bf80990cba183c9954aff87f64e1a57ec2730fe12bee57d8e8d0c1e3a3a57dc6170c263d3257cc48304f6405204ecf690efa20fc1ec809d22852bde12b8a3892db1814546474188aa05f400d896c861f0b0c3a082c106ae0c3c0984af5a85e111c2328136893f127c09b4af3846e04c2578c6f91d652bbe201852507d52bb610993da95d71bd47554ae98dee3aea515c74514552b9e1079034893b127409b4ae38dee386a570cf830dea3e12504c40314112b6e67b86f519f12b669a4939f07d12b5e00d878495ab3b1437b8ecc95a7262c30b8f32939709444e54ad19cf2185c78545c788aa006c2e34ab79e261bdc78d4ab1890625aa555d30714852a9e33e8fa32081277e12d89de954b47a43dd93449337066451a49838dee3cda49ac6572202194202bd10d0ca1015602b899b126a01544c14a1f954a287c6614aa584e609ec76546978d2e0402551c57d026d2a7622d91ec952314ac1f24a8f8c562a360238a8b8cfe29c617c85c294c7005c106875094bf1b9487f4a5d845e04c22efc559022502ae05585de924316cc888859e87ff16c49d883fe8623248416040b7805a184c16f925d016e0afc18881ea94a3074c8ec4a4788a229621d5c3f30756291692d83d69487085c00b81d88f2300ac3c84549807a152235ac6070d69207640e82be8e0f006438348b1802622c2084c49b021101762f9805c947b197499d46018c02467a41dc4071075278e01589e287ff011c1ff4a31803e4e3a516c2e726e912fe18b84be854b00ac15248a1808a2282421c61110850ef630883bc879f00dc1e741058cc2041212cc61504b1013601d804c811700c4045429387460a4a430c61d240d089e31182268c07) (q (ReplayFast.packedGroup 6 0x32643b38a491c0d28ae5098dfd145614748d7883f2022382437a8e0b0ece2bb47034a2b942637f470486f51c164db46ff87671c0e285623f827513f5284e2c2862b0a6a412c6fc84e711b615940208c991c121bd4705936d1bfe2c4c9b38a078ece381a2d6c251003a400a180c1f707e616b2035c30100d52816128801d24c5280e128821e836f403c0fb411f836e047a4fdc3f7200e28021dac45504ae450400e87eb076a1e9c7ec89a98126056421945c385f218b402185c3220924ae1ee928c91db424c47646df8bbe13aa305c61520f6180224bc66113f5122e200848b020e182c24b46478056191c203803b0dbe0f6c2459109059d202e61b8c63041e309234fc80b0b0e13a2268c369142a0ce2263c92b071a0ce224ec36d0ee112363328441091a12720d4c4c709a206a211fc02f1376142c0b783c4833f18543308259047e067c34f449f8c2a123a24bc607078d04f6262813c891f198488e435b891e127a0cfc35b033d0f6e32386df092e00bc24583db064e0f12339c27b04ea331a201c4030ce5182e0018005088a182c1f441b38a6600f40d9805091fb156447e45f18bde17c428a49078afa18d2403c507027204dc34d84ea888f19942228447091a04e236fd0fb0c0a4aea201c50308060f0c1e280030dbd19ce4038107120e04e424b8672900f14bc2738807080224c427548078c0e182c40383ea934f00f402845a98b7216a2259c03d0965262627584e70b1616a24b2c02b249d155609b855528c9257605980b5007a254684781b88f931b543e449318a0604e2496c6d504ea2bda495c35304cd247e31589a9141d247601b806e8c671544495452f8a4a14bc230891d120e181c319491d8a4a122c496813909d118ce297852508c2241c30586330802201c8ec46338a5e1494230892d027218ca483c10702721102480c25704a23a92065c02b006a104c065806a9143133c2648646900f000c1e343c98056101c29683c526620f22261c5f90bfa130a3ecc25320691f2650092c90c75130e28a84c28af7094c1da44c3880242441e18003098514b6200803b23ba50b430284c389864762084c667020e010403b88e709363ee49d4857b0212173c2cb86050a5a477435e45638a76158a3c6c621080a184402b4737882604da288c4610a0e26e428883c68e6b12c44dc46bd8162035493b838d24911aae13a898888c311844a845e98bd2198457a86ab08891aee195930d100e41ca355c48b02711a5634a90b502991a6e2e785d708811a2e03b89068d0f1a6c35d860c8ce718d409b467188ce104c01591148c874ea42d988e68a5b011424d88a108ba0f9c29681368b7f104c1e344dd909e20cc21984dd1f65169e93a8fcb1f3d163e4278b0083fb14d40fe904a81df00bc01d840723ba03bc85b43ff8c5e139c1ff84ea8b0b18b4825853507fe139a2bad011159d0b1e03c8593058d043e39a810e89331264502454f8fea280224cc95d0e6e085c763410f8932043c2df941884ef1be4716410f821e153c24c8665218a09dc00484450ba611842ba454f821e169a0c0c01b003a004c5f2410f8302043c3b384990cca01e42c78585088a15d42a7459d9b722ffc1098dca8aeb126431386651261153e26b82608303269c3b3810f0302090637b92fe8303007c2a784990cca060403c84450896090401d810f0ece189c1d180010f461bdc37c94b11f2e280c63e454f821e1be400f810f0ece1bdc5398ebe8303043c3b381810a9e154e37b8e648a9f1be40874181803e06021fcc6f71a1109de08784d70ece12643138665218a0f94004803b140e506422285b30b3a11d454283f88303043c3b384990cca269c0c084450012431428e86f70df237dc6848fcf05c609da0c0c4990c4e112c2a785b3283200240c0454f821e135c3b384990c4e153c2f8859d283200241f485532189153e08784d70ece12642a786732831153e24c862700120fa486284cb0bb204da0aec32b0ae9043e087849902ba506400f86650882189c004854f07d116fe03c8009218a169e38c82768a7b007c22d8b4684ef4f0c295425f803e3a9412f82570b4905760ae8079001209dc862852b8e320a2e44c82c284ef057400490c50e324f0a12fc45b1d490576087852b0a7a16fc24c8665088a16cc120803b04be05741d38627134e169c2c7827708ea0f9426686d105161c3c34545bf8a7a199431383a321d9169e24c86650d5611122d2c7d9075d14f629584990cca1114225825f021e057431389a7074614f47758cf11ef216944048273149e40a475183230c1a49744a389e71ae91696087815d048200ec83e8c628a7b0574120803b0ece14f42afcc6b0dea31a229ec10f0cca1264222844b14b114ae31384990cca111408783a7048200ec542845f07f217a429585a707c91196500917d0c750fe62f885cf08520f92176c019228e4e22087c15d021d04e62c38aa2821f043c3b384990cca04e42228441001243142e789650b620bb408287351b910bb639a84990cca04e42208767088a002486285cf12ca16c403c810f1bce37246f08d9b0d7a191c88b82570656377c60286711b5904e608784990c4e04e486283e5217e00246e494190ba6072209cc139021e1d9c5a184990cca269c39a8de7192637243c681070d7a2d446ef9289248a17641a38dbf001200ec30c941905da) (ReplayFast.packedGroup 6 0x38440678e210a16140c3da84191a2e224c01082d30ea2082c03884cf1255033e30f8e3d013a20741718dff1c8a168c10084e709d61b7470885b1074e00940678d1711261b6c34686cb05a64a342aa841d0ea20e743b3820b0cb20ade15b8070819f38f404e881d05d60bd41718e450402139c27586dd1c22141441082c505820c8c37a8e471416106c49e8af31c7a02742738505004e282c49e8131019e234c36f48219c7a027427385051c8a0804410841b1257282c50048219c7a027440e82e31bfe009427384eb0dba3844722875104161414100802705d60bd42d186f51c8e282c49e8131273a033c4cf806d006a1e64650481d89d6139c16185d302761d9c94645a389d6139c4ea93790ece24aa100ce3d013a13ac36e8dff181e08042d18d988dbb0be459382c28b4738f404e84e709da02ac7178e11041a39142d18e210a16345c16988212689168e10683630b4620b41628fa122c1080627381a105f6207410045d5804a0c021bdc4e709d616c420d88fd026e1a342ea83ce80df00dc1d2876500de42b4346436387ea458a100d4430245027604e82f9013a14740558e2f1c7a0afc16182c50dba0b9c16f8e451a2e080c71f83631c421864018800d09da080460791af106a1edc9a28a028403088401c837b0fae08021b1c0ab1c5e14741f99169129d080e10187d706c51b766ff82bf058a027428e80ab1c5e1b7471f8b2d1652303a36ece4505860c8c15f809d0c460d2c6508a010a3a02ac71787670ea6390a34ac4ed21b519462db859e813b1b743288e3f015638bc708851d1c7a14e429385311b322d4c6ff8b4f16aa388430c842d001a345c34a86330f06303c0658ca1003602725aac0ab1c5e2d3c72283f30bda20d4415885d1a2e0b7c18886170d1e39025a9ce3d0a3a38443288e3f0dba02ac717820f22ee4afc3fb8e210fde0fdc7f68c0f1c8a4b4c68b81cf280e39025a7c0290062303c71083fb04261fda36ec6511c7e02ac7178e110a3a38f417182bf05860c8c36e8e21169e186401882df001a345c28185390a62366434a8633049e18947218783181e032c3a98ca08f0700540948782849f0e94127860c969f38f432882e31c220afc28e8e3f015638bc36e8e211bfe083c72282c50586237481f8d1700423eea46ec73d14011b7616285ed106a3fb441586dd1bfe0b7c722894f1a2d194670888dd1c42187c71e8611085a345c5a780ab1c5e14745a98dff00620c4400682db05ae14e42988d990c660ef4208830d099a133c9d38651003608bc389809d02620b0c650908f06d202d25a9c611085a345c722802105a6298c3a88c0f0416474c3da84190caa13345a8c5310c652d3e1718979849e503246ece1112f22372501c5391b3125e630f8a030c26391428e80ab1c5e25e438980b71a2e2d3c416881b10ba303c1f79478969f3ebc7d083d727f607da501c2e312f3391471e82bf05be345c27f802305ae4f0c0558e2f0a3a14e429386950dea436c72383ef07ea505c6078131005208d4a35807091bb38444bc8dff1c8a280c46e8e4294031bd472349799bfe0b8c15f82c3058a0c8c2d648dd8dea1d9c72346df80da00d4650424fa7860476161873b28ed02ae71e88dd0c5638f45008e21015600c430c853509ce13ac12783e508021b7a055c11d1c7a28047108e110a6a4aec6ff823d1c7a2804710811d0a6a391471f92bb181e084c27384eb0fd213b4285850311b6366468b814b000604a416980ab12f1280671e8a0111bb23741ff4a01823a38f470888dd0c5628025a1d2b922b1280671f84e709d613b446d803b0082303c650897584e60c2246ec5351c790c26184914714011fa629b804511ba3eaa08ece3d023a232c710411d9c7a04742c28e10823b0e9c71e811d1bfe184c46480b70a6a412c27387e58db6179e39c928c8a271b6c946411d9c7a06946cc81ed0c4214d482585cb09ce303c27685b111b6083408e80410a0a32842898e43257a1fbc7f685e7058a1e62289c3a50692124472089e507de094c352411d9a2e384471e811d0f761f94289919b0fe91f9617184e7057e13b49d94513841a07da08ece11041a0472055cd17041a012c1629443015636649a287bb023b1fa49698e448157391468b820d1c7a0e9496987e51f5e3e845a1800f084a047405593db1c86144c717897503ee388417186f50246391c28e8663235e152c71f411da46604725a1c03d097124be0cd892e8f930fec3e44b019c121bd43b38e0a95eb27bc6034a9d803e2a72567c3f30e612a465978c071c0618443078dfb1c0a00645488dff1547113c0fe4a91938214d49b68a2b8dea382a478c3a70c2223c470186f713de38045978c0688cb11dc2324737880e239491545bf882e1cda18fc035193104ae38c934281bb27bc60380dd1bfa0e9482d8e07025614742938531063e13a42768a2b0b7e37fc28880d91bf516fe4f78c070a3a13b4515847f0b4e112c2df8a311bf516fe2df86329457004401594711bf50c7e2b285911fa237fa095c3a520b6381c27584e726da15944ea8dff08fe04ac6fd842d0056140c34a800f1416104c1e384cf063d03761d28b2f0c5603748254a1393de2ca460349ef93de28ac6fc82f90586284c28e8b2709d5284e5158df9142637f48d788391f5a28ec542ce0b14fb1bd47044a3b85f20b0c19188d9007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c40c81f90dbe18441cf905b0dee38e4730842f03a907e646886f70e65051620c814483af042c2a981d70c8a17cc0378611085a168c4bc82e305d651a40fc877300424624129842f0dea397a3b9cd230dea34820fcc611070a1dcc010878b0fea202456581f903ee09d4105820d1952305c015841912cd23ce4a082c28c8b232c2f94553950a075e308839f00de416c36f81d70aa61914308842d00de1dcc01085fb23111dce68a88f31a3d19167268e4b123a38c22a9c8d1119630447268e4b041a1dca0ebc6df0c220e7c82d8e011c0e38144658dfd061e11fc42388868217075c085853f8df2154a28cc3231f81075e0eb810b0ddd075e08581d70be50ace17d853f0a32191415941d783ae042c4ee8a8493671df44d949dd804a01bc5818980937b306c37a8c189303397c37a8e5c92ff2c1471a4429818a0bec4a041d782162a1421481d70be60094335897f12de23744de820f130126f65848e5892ff01bc46d892b1299236e72c8e550bd638ca0ebc5f30a6a075a214c10b150a10a430788db12de17ca46dc06f11b601bc46e88f3129b398c37a8e6091e709d4187847f1006211c21a824b0aca0c8c275915d0585237671d86f51c71236e7288e4d0bd638c2214c3a10c1e1ac421485f39ca21bd472744298a6a207427383b705c613b44de89e507de458c416882f1f423eb40fc8acb04ea32a20ebc4eb09ce0edc94688db13ca4a0c2f9803b0851042e08581d711e5137616281a083af075c08588190dee009472b81c100023e847f6897e83af042c40c806f03ae137451b430f84ea11fc41041d78cbe183c464806f0dee38e43b3830f1cc1042e08581d71c4623747004301841e0094180870512992376724892b09eb1d9c72641d7821601bc27a81d711ba389470f87671c52178e107827508fe19f40fa87f50a3a3f642f148dd80de042c27a81d70ece237410780251256260471b45a38a72168a495c275041e00940ec48dd80de395471982511405155623f93f483af01bc08584f50a6a075c597904b11ba302c00b855491bb009429a904b165e155640e82e30e7a0b041628a63129a304a0ebc3a5208a183432f81d71c4e38945538e2883af14d44ee81d7081a00eca198a0a89eb37ec70184f51c0a113c2aa8dfd07e6186c1d29045255a381a2aac53509ce13ac27688db0076048460344f5874a197c30682991bfa0fcc5808e07089b09d423f83d5229220e4171855485332cbc57a410b8e5a01bc0858e231c022d5c5ad8e4f089a38c414c87671c9a0c3e307865f04ea11fc4108803108e092c7fb8431086a0c8c126844b0aca41eca0b86e9061d11365ad8b570e5a01bc1d090750533392c227829910623f6422692f9267e10cc27a84f9096e171481e410b80de0e74495810b11ba01bc5828e1f04a601bc50187671c51280e13a8ff7238a200c1718faf103a267e28e8f9e91bb389c3b38e3500de396c228899e83ab11fc13a88dd1fed042e037892b0a6a172c0ea810b0082280c4ee8c0b193a24a612982731252293a501c5350b960e743b381d683ab14d42e5839d12560e9482281d713ba38a41298275238a0b8c0ea49dd804a2a8a0ebce271cb6305413a81d692570e743188dfb12562a446fe89dd140d2806191884c93bb3814227899f8bf65202495c39d1c0a113c1d290451c0e09d44958dfd08fe49d441088469257113c29a85cb03fa00646034929a0024632491c2532611247613a847f149e23764018821911e42ba3f2cd1525a638e21c2c39f07090eee015803b2576101c1dd83e88f3f10bc3c4c01d0f072c8c0ee477384ea4f6c7d18a4e8ea340047fb4733885e4c2460c46df873e185483845eb84ea11fc2f587330d66448421a45eb88fe09d43b945e78f124f6a2efd2bf182517562e2813e8aab0b0c7d68323049514ee22889a089bb113c012877d09b9146e22792750b4e211428e882b0a36139a0eec2bf05860b140ee451b89da11320eacc0b1bf63834713820d04ea0afc16281d480df277403741df83be0c3220ec123041617aa1cdc92924b90d1e015862b080e00ec1a3414580561d9448e814516750dee2908782868f0fac528853b068d0d8629f8a6b05650d162fe8470819f00a411a834506c20e6c054936a815718342e985e6813b483c8e9899f06f501be067809d1c7a139c27585d500524dec2d1881d05ea1074449806f0c320c4416d8131055e104c2ef406f883a345c71e809d103a0bd4067937b00de38fc2ea8e4509ce13ac2d880ab1c5e388436d851b129e4a3447e882d247a1d9c7d781311c863fcc0648ca0883b033c71e8e45013a13ac46e925c80df033c71e85d5013a139c27585b10c264bac11a806f11260dec36d86cb0a36155420e944886f708d43da8419011e44442d484cf00e101be11a802909ce00dc03787b50832023c88892350b5101be275837b00dd175671e809d09ce13b427580ab1c5e303c2d1881d0dba36641718e110baa38fc5a191591c421fd4285879f1166345a2eace3d013a168c6cc80cf181e139c27583a50c26187c05b860d1a2e1f9406786131c7a027427384ed00620c4420dc2c5154908060168922819f37fc04e80ab1c5e38f427384eb09da1b747088e45103a0b8c0678e3f041e4afc3f78fed25a6345c28585d51c41033e71e809d103a0b8c6ff8e450b46080427384eb0dba) (ReplayFast.packedGroup 6 0xc0437b862b1c710c060ee80a70c5638c20fec01d04a2461a0eec0dd014e18b40fe81dd014e1894315810b01ba01bc46e85e31299077606e8a848217177c32280dd81ba177c053860500de0c7c3168625021607741808e0d1c3210b423f852d1a210c0630285e31c5210b468f802114e507767128e55085a11fc2968d1a821701bc05386250c5a0c7c06e80250d82042c03780250c4a1554730830105c609440ee410b9c3211fc08546c181ba009403780a70c4a0c7c2ef88f11ca914b6010887c889b0094128845116790c7e06e85df014e1814316862b0c4a383c7198e37041e24ac33e8e1f0fde10b47f687e4833b14b40ce40dd814e03743168df881bb01bc2ef8e03014e18143158dfd0c4a381c2268a1507de0fcc6038dfb00560f1c225927501ba2c4c18f45fb88fe28c427681f88bbf187c053458f8aea177c41f891c83f3139c0fc84e884ef20f47ec88b8814f029c2c742098a16139c81f81f98a3a15947e840ab8aca40fa053c06f04ee1bfc2fd80ab0d821b7c17c8767151a029c399874b0ffa14844a0803911c6082413681f904a6293c8bf880300423ebc7cf8d1e83f3396c0fc8d1c9283305460b84550b4d1ff617c8d9d17f6094c01c88e322fe0084685474b802e25043a587e107ee394a399c2f91c6a094c399803911c645fc0108d14814f1b7c05387330ffa1d9c00b89410a4207047d78f9f0dee39824a0c74b1b391cce71a874b18191b0603782770dbe1bfc05587331c960be43b38a8d0e96304401c820904da1b023a5c01726051cce13b80ab05f21d9c46c867f282e09a4161803f0e7a40fc1708397210e0a4439046ff81561bfc13b4113808e044a37fc2f912f21bfa360ce311c9639345278a2508fe200c608888f014e423472445fb8b8602aa24ac2d315490da6595918e84ef01bc2fd83690156125470f8dfb04ee25643b38d951c52148423f8a8b227200e439945fb8bf602ac012832585f20afc16182c506463eec10583250e4117ee1b48d530bf60da405582f912b21d9c54582c31b26381c01f83230a421d4c64c45fb81560da43608a8d0bf51b06360802501561d2c5458047260638d23a5c0ab0d820be454582bf001600e402382c520ea30345558e328d8337f424aca8d01550da624a8e23015638041b48e4900de1b0471883f3004a17cc3b389911c991b06700874b1c9617cc32f82cd92da0b321b4c5f300de0be43608c110ece39340128369132e38c21b4c3a10e9641d4725436585f2236413482c300720ce41c5838d06d20d9224ac4950b1d24768fa8f9e91e311fc43e458f81560be4134947705851256055849505f21d9c46c881d058638a42c2803f0a3a0c8c70f875319391256055806f0b1e12542c2802505f2236440e82c3007214743bc873d09d213b48b190db106238cc60682171c71125603780ab0b1e16141d290750929236e23f88799f3e146e8fa8434892b01bc17c876711b225fc40e82c3092a00fc28e83230a361d4c653458f8b1e1bfe5098e028b1f0e9483a8e0514761e3c00f858e842f085c3f588810dfe290a3cfc57f23ed1d2e02388788e67005c6054495960a396a085c65100dd02ae055810b03fb387437a8e1a8217042c0558ae2821702ac6fc810b1c2607f436f8e171c26094c3998e0f1c3601bca0b85a3124e3444285903f27ae24f427385650b1215fc098851d0a4e270c0dc81371fa2326c0668e19050a125405a47338dbe385c29a92bb0f8630220fec0ab1bf2042c706802500de07f4707865108fe1d9c70c465187e60eee1ea90d9107213b442491c909d107f603781d588a207f2085c0ab1c2a042c5718e12821702ac6fc806f074a0754604810b1c1a1844465893f0f6a416c7078d110896386401089b283ab0e7470b8df9002e042c706893f1c361d2c688410b873a2c1470b40ab81560754085806f077614fc36f89db0ca21ccc58046518e6619447014733841e1bdc3cf46519bfa381470386d504ea11fc357914f112a0fae26f8fe0877702ac29f83eb02160eec0ea80ab00de23c430a89db041e1d9c37b8e5d06e239821f5c0ab03aa0fac08545fb8df238ea1f5c3eb0a7e276c36f87fd0dee1f0c72e45d38daa25ea1f5caf51c050a66017850b207e193c27386970a6219420cdc51d137504f629a904b09ce174c94641138a6a2bbc1f5943307da066c31a813c8157075408580ab02260a6472485f3041e1b7c3998e4a8533075408582990bf6191446d820f00de24744c0894d05160b8c0fb87ef04a628bc7f6918522c90a2e9e1828a923b083c1b88e5f0bd638d246dc02b0c2a19c400685070a06235609b87898ba64e022fdc06f02160a640ea86450bf625341c289810f8626f2322ce590dea395a2fdc6a711b6178c46e429983aa042c36f82990bf61914107873384a61e22322c7671ca917ee3b38e5a8bbf120427acb1308690a6636f806f0532394c2f18e3485330a640378e3304a6280a089c10b03aa02ac03781130be613d436f8e4b1c920a661078370822701bc29a904b25762074273856505c6140c2e98113251a100439e89e5058211dc162843514c6211c7d085de815738040558dfd1c120a645154553a3ea21ea14cc06f0dbe2c0470385fb140502ae701839f0a6a0a6482580ab09cd075e128930883ab075c085806f03aa14fa217c04111a907e623f89fc83ab)) (q (ReplayFast.packedGroup 6 0xf9e03183e701e1100e8f5851881e3018c2c880f10806018c07887fd0c8e32cc4638d2881e3191c0788e790c8e25e2078cb1100c5029600f847a80c70294323859700c603c47004117803e1d32052c6470b2e029408b8e008807100c297875109c9226e28e8751229626e240cc5910ecb14e4275473581e2045a0d1c1a320661d4a229c66708a5165e39a80f10b2d1cd608b85978e6a191c40c40f18b2e226c03b83a301e20cdc7b390bc846f08dc3b242cf806e00bc20c81410f6a1174167411780f2165c44d81170bba432c19b919d02f11eae13987aa822f01e42cb83a301e2432c19b800f022e05e23f3cb0d19551cd626b8062873312143a988e907311b3e00f8cb08b0714742f643cf8c5615a2084ccb3021e32f2031c64700c602940848e7d034e309400980d194b61632031c0a501a2018a151c01b1a65034600886472516004ca264063814a034408480010f361e2c3fa877d107e0a8c3238519079e07240d387671856084c1fb91af22b2018c3f0851d05c6049ca2b8db28547199c15187350cce191c3c58519132225fa151c64700ee0e8c0d3864511d61e2c28c81c88213042406880a500ee191c333801f05463a8c23dc3f312da2682151c1090c8e007c1d380d1014a025433383a30c6213bc753861d155e128405f83490896160c752890108ea1b8c368826d168e3efc1fa82a288830fd436743cf8ece3aba084c0d1014a01dc32386670746007c3be878b0a32042432289672899042641983a715d22abc225847b0765034605286470882034474581091cf903460528441079e110432380d102121f9a068c64701a21d9c74840d18c8e110473c8e8d0c8e069c610801301a10f3e3238667079e272c73c8e91034e30844c0c01314b51fe613a8adc8883191c2208e8b0bcf199c19444418882191c27785e7021e2ba22f3c5e700ee0e8c748801f155e112c52b8c210c8a523469445e79d1a043c75744ef803e296a220c6470cce0f3c74586470cce0f3c31883a321e61bdc53c43cf8c423ee2068c2130bcd029632380d1014a13bc1e78ea3196e11043fc858d8ece3a9a220c6471d46110412b88768883191c73e8ea504e626044eb83ef08c6199c57e927d042611dc61284410b0616342df4981800a00ac4928c2508ee27ea4bdc48514450f3e1e786470eb90f3e06880a5161a191c1e787f9111f1bdc3b38eba8ff3146403fc48504e620f43d683d5014601fc4998ff70c6e200c447943c879f191c3fc41c98ece3a0a07ecff3107a1462052c0d10c8e0e8c07e897b1cfa32dc308827313a20724753883d0f5a46cc242891d1a5a0f6405180a51b5a147405e8197079e30924bdc0fd01a2191c333897b281a32c24bdc6670c8e25ec4c089918a961f9a4c0c6670c8e25fea068e8292f709cc24286b38d660a862ba889681fb191c1d180fd196e09cc7c481c98c8e0e8c4048fbf1d4a0d2428c8ea681fb25cc7c48519197a0d2465f8ac71975034607e864703da199c27782a11d4639f465b8e8b020e043c139828f1d4e25ec0e282d90392309411e80d104264aca4bdc6471a5a231e8d9849a854313bc07e88c70542191c3ae8b0d0026043c323897b1d0625fc615497b83da191c0e282d90fce51340e4c1c90c0a03ba150c64712f632e46588c7f0036043c65e82752366179c40482131f7e2f441508cba92f707b4087828f0c8e199c58688eb020e09cc4bd497f8c5607224bdc10f0302006c1508d2f1a66099469884870dd61b5454948c78c8e207a277c647003e2c343ae40fd8c8e199c4c084ef118e39f407e8e8a918f199c40f87e701fb00bc30880fd0ec513be32383a312f625fc31883a3021e3a4c4e8801f09de231c57d497b803e25ea4bfc64712f2007c3c58809074618844bf907509de3aec5a48ff69303191c3338981137a26444e5c667021e18748df8e78937b23ac06189b3803634a24c8c64703da199c1d1878b1012264431091bf143e3efc83a8e80932320243fa8acb19652606323801f074625ec1d3897908f625fe1d1862120ea1bdc4638eb692f732dc74582730f16188483a88091f7e3a924bcccb312e73e2424d496da64e49f24b3ca9f08ee11144a0c44b0e0d24ae52d8c66923b09cc28c84850f5a4b0a3d7c0250f5d239e19a82c28a3320243fa82750a323e72059c26d01652396093808d017601c245cc01d13951ff62c8903e8ea311743a847e585f605aa3a8cb5126d91d2e1f791148e6b50345a24647803a29ca1bfc37f1f6d190e28e84ed28e1126e40487f515950f9e2c884e909da13ac28e913923f211dc22589b886ff0b144b443298c563ee207ec33b01f9072601d86670746041c468840700560fa400782cf0872239419483db0c8e25cc1bf41098cce239c2c6864309364ea4020810903920f9a399c6f719f91bfe37b8f8e8d8301dc4d28b3e8c8b00d488345e38c8a178a34dd3310e6919f62c884eb09d21544333864d000a118c34d85108c8b0b140e245e3803a09443a881da8aab007497644df803a0c06128949c83eb077405381f506021bdc3128e608603189472641f583ba177c05385550dee07d43168e1a83eb01bc05385df060207742aa81f50bc50fae23f913909be40b20fac6f708fe395c10782750cfa07d41f587f48bc7029c2ef81dd1032155670085550c5a384a2aace49063f083c5064301814e) (q (ReplayFast.packedGroup 6 0x14d427383a10c1a0804365804d07c9056e27f8aa4821b21dc8d68afc821707a494381ea81bb042c32380dd03aa296c65e40dd83aa069408681f1034a0eec215810b02b603720f8c42b0776191c2d18db2821b10ac08581a5077603740ea864703321e2c3c081c10fea414c3df83b90a6a207446f82e3007604346158273123207c21dcc48314c907563b381a58856294c521842b027a0ee429a857f03aa0694658457f88560ee42bf86c3146d294e1dc8a530c35295e37a8cbe94a70ee4465857f146f338c37a8ce0877310ac1dc8a37148714d4825862b027a162c32484e70c820f942818a0f0e560e2c9b94a37885628dc36181d5147528de1dc842b0972042c3618a3703aa0c046e54a3788560ee4361810b0afe28da361c13d0a6a06960d2842d0d8528de29a84e709da237c01d81ed09320c046238f2d146e12546a84a378a6a139c31593d70a0a1cac38e82e304e607c495787ee87730ee44658a3714773a1437a8e86946f14d4215862b2096159451b83b70efa20cc4474a37875a12aa4a4cf370dea3ce2405c4e71292141441784911f5a12ac98685de8c3732fc37a8cc08bbb0edc44743b98aaa042a0d2c5352096139c09e85810a060ee4405410b8b0a17743b3853509ce13b4825856502160dfc8c881a4821710ac08585dd2096159429a84e70276140c505902d08022c9209dc767209618ac1d086410e7204ec306925d0c3528c636a93ae9293189c273888f123f1414248464989ce4f5c282872b0c911b0e31384eb09ce0f942d8850309210f9627584e707ca16c42c592830d8604da3d4c27b0f51223e2738a5307c9177625c842b027a18ac2ee853511be412c27380090aca162c816847713ca4a0c27286c388021a32336c4ed083517760ea86c71d9e1bd47664537910e11547df809b244501362ee86c3095d011629b866d009a495421680448aff14d482584e70aca13b4816877d08ee20cc97a89e48217042c215840b91960ffe1d090f50c26188410085610c821c9c20586b4819f0e8401d8029019e003a121c04707fe252428e90ea821718c408585350c4213ac2b2857f205a11dc12183e48a23140c28848078a06201a343c10f123d197632e86868bdf007c57f449f8bde223a0c6c5f703190f9e0e883e685df118c24f419f88c6067a114c2ef04510de63878378862717bc18946c18c2a1b0233ec6150cf928be29f85f2822718bc08948ed91da0b024a5c94b09d5286e1f085a2892f118c24b4a098c5a29c24cbc3a5001d264600f8b4489c718ac504429d89c60a72245c45d091525a631693c08bc3007c4b441c380324f220bfc1c302fd0de62f08378810f185404348418032265a2dec4ff01d116d6204840b09c9069676594271985042e2c2810b1df21bd477b410b8b0a10ac0d285bd195e39dc6d288410b6a042a2dec42b034a18842c285b5021614d427383b709da10dc1f285bd07de46dc8b145bd9b723b3c4208cc28b6b16d423b8535143613aa2dac5350957188427384eb07ca15642c5858109550c4e2da831309d106360c6932e89cb04dc2c084e50b7a1d22447c58126661d22420c32b15c903be52d80810c8e223a068c21322bd020632387671d4e03bc65b848304fa034424d87ad1fb2028c04080a081df034432387671d4e264431881ed0082007c13a81c50036004c73e8d2d184a101c077860510820fa436a845514c1034632380d09457004c61249918c8e264473e801f0c8e3a2c4c88e7d144b0fcc4e6c45123d926463238e8b0ece3a9c23f83a70c8e296c13a8991139a21024c8c64708fe006c28c87ab132234b2511c78b10122582249c49323b123e69ed92c923cd217e29c864f024613b442f42d991fa109a077c2d901dd03ce07988f89427032c09b4a079f620312501c07512d91d2e225874a93fb317c37b8c5881e722fc07985f491f317d42de88f893bb296c48249db88a248324e5c51d05c626f623f82752265264641e844b07aa0fbc97047ab8f5649d243cc47f0a3220f47ec887891d7277c3828ac4889b113493388ea92ff1df442784512646499c8fc47f98f161fd43fc8f468f07094c3c149798082470a4b6c39f1f69259e1288fdb1fed241637b8c7891d74c8c474c845109e3fb43c781fc9087010442141c984b6116c0e448c797d610b4628489b9e8e24fc6b1470d8aca1c320bcd3cb02f116262908fcc877749541b1c3370b750ace31082b2837711fc86b411f87ea005c3be88af1066147492c836280a311fc1dd4045808a3eac29b858909ce047c0289441071606ea41dc6150859202e24889e482b7120c0ad46418a6a412c2b084e70bfa1904941405b80b614d448245298a1640fc29484e6881b120443e419d8a16067202dc03b209614d4206805b09cd1f9630f839c891b11fc24685188f573f6428c475191a23d223a6c39f018a1f9489b45978dee3e4a246cfd921ad056e139902d0f56056c815447b8cc6152a1e1c6150785100e23b888687cf07b4106880a86ff18ac36f4347868e18ac41d41c986fe0002097c3a1025d03c669480231cf1018e031893901e207241f380630ffa164432384eb09d2147428185070ea226e4246847708060a8a1f3c063039203c42c884eb113613a20e4c0630b22191c1f384eb0a3a1b3c07881c9003e0f9e07880630b22191c275851d07ce32c40e4c1a30391) (ReplayFast.packedGroup 6 0x3a1231dc21307ee1df493e87f111061aa431d45bd9cd619042de46738df239b2320c7350bb918de1ad84428b7b16f432086368c930fdc4574641927217722f4c53913aa13aa2dec5bd0bd218de42c8e6c8bd3002412285dd9cee172e37a8e748b7b39a47398caf090a37e473785cb1cda16f42ee8c1d0bd23694317c7931072414c13d92c28bd332bc3a680c51a4a0c8c00d8a108bbb004c99a45cb9cd232bc2428e6f097236940cc85bd11623074015899704f628640438e708b7b39a44ad8e67003e49f22dac45b04e6095c29e8a390c6e40d229bc77d0f16000442788090f4614da2d8ce750c2e3bf22c2c17d0b7915860508fd90275156e04086471d4514d636a8af68a5f007c9c8452584ea1f2224cc4991cfe3a0447c8e82808b011402088de89cb05f416444c98aee0cac81044ab8aee0cac42644938aee0cac0b040e1803e0382176c2ed22b10ffe008800e87bf11dc1f792148487007c4bf41d9849a214209ec01f28dd044e11690088213010424940e188a23f7a026d25f0e81011602680450226043c315853507be412c273857d0b0e1a1c32492830ac1015630988c8809b2c44022c13d008a1afc026805501c21392026c13d00aa042430986210099042609e8109008a25cc0eacf1d0dea3c6a09ec0e100a904260228a8f1d863b8429a88df09ce00ec27681211869015602a8113008a075402a81130c8e042402a80450c5614d427288cb0d8e1d9c95d8e991a563a74611801504262902084c0550226191c0844113891614bc59884ea821301540228e6b0226139202dc32b149101561e68055027a016c0848cb10a6a161446f83df09ce32bc01d921f197213b41848bd080b707640f68055021e0a3c09e805b0c5614d446f904b07be139c004803b0afa161c276823d0e9e1a1c4f2928307de17a44d682650d4a287c53f41d9827a015429a858511be0f7c2738cc30076332c276812117a504f602a824300aa04f40ec83ff0956043c52d857f1c0d12ae1ff805503b2018c09e810f14b63af21ffc05503b2018c087862b0a6a237c82583df0076161c32487ae83b304f402a83ff16222a3c0ec8e6687ff0ffc46f446b803e3a1a09ec055027a0f7e58886210a6a412c273857d0d0e27949418524827b04f4012805b03b20152121c593209507ce1958a1083b318ac29a904b0efa15f44198687111d06962c980790c9904f6547805b00aa06940878a1f027a1a2446f904b0076164c60584a51c19069608780170042237c01d8be90c5614d482585870c9104f676783011e5d016e5888055808a015431387e9027a32d46d58e7b0ece3a845478e6b034a14d482584e70b9615942d88c2304e6006435d880b00b607720d2ca8f1cd639ec74c853511be139c01d84ed12ea308a09ec04503aa011402a8767151e04f40d2802503b21324121805b8c4e14d446f904b00b6139c255858107be1244454855b05c60bd4175846b0cb2082c11c81f307260c8c94c44c98c4e00943be8535106617720ecc3a10692011426441a587420d247618f170a6a172c4948c42827b1d9c31387e90b6a009409e81a504e60c0446f803b18b608340ec41a59b7a3b8429a88e111be412c273803b09da30d43a387b1058a34f416093d7034916d67618f15075a0c02264d3031dc5090e366853509ce247c25540558972011412183bb00aa12be75083218dea3a7a02ac2430776011435f804500aa237c01d8c5d151e12947724055951e011402a8dbd11be00ec2528c0280ab090c1dd8a8f103a011402a88df0076129437a8c5e80ab011412183bb151e18bc315853511be412c004803b0b1630d449784ab0b6a190450784af09924f5c190828f0ce601548dc8684925f139c27686491dc21ec469e481d808a3ba431588e111be412c13e803b18c2409416282bf0582190417581a48c5f3b0c46f803b094a310a121c04503ba191c74e8cb51b5639ec1218e6b0a6a237c40e803b05c6308c00c8ff4848718bc1d682428d7f33bc37a8cec8aff09cc3444525881204e21d6c01f003a39ea0eac647196901160ea842b008a13920cec01b0d7d0116022842b01c1037600d857e808b075421584e503aa03740088045033a14940c041d581ba0044215892f075a189c53281d500b60a9a0eac7e904024dec8258b2f03aa04f208dc11b05850eb6215892f14ca0eb208dc11b02e9299621580e1125f0374497899094c70afc9e182e107160ce2289c4eb0a26139a497c03b11bd2286741801918551afe0098bf48a4b1e7c35f850b207e139c34b86b70a4a50ec1e4c391029d067602280dd002210ac01d819d080e0f24281806b1142140c4974a61803634e2529ce83004634ca521c01d1ccd1dc600f8c31002a34e2272c13d0c5614d446587e911be412c27380090b02162c28184e5080227942488771141e0e2c39547af8f5e482a48cce87002e313243bc01f002630c2367c01f0036320a361c01d0d9d168e2d18bd1004a2f522d1c017003232c22bfc01317c1102e0098c3e87ff011c01d921b1ccd0f962bb86ba83e31864216413b8fea202456140dd885603740f880e18a6a18ac1d084eb01c218ac1d094a707fe04ea1dcc1e928f607aa0f8c0dd085607c41d6c40b148507c606e842b0c4e1fa429a88e126f6237c825803b0aca04f40ea83ad07c9075616f925d034b05a42b6404d827a)))) (q (q (ReplayFast.packedGroup 6 0x2cea190c18114b5086630f8429034203143948218832b06542de83210c2206541cf861f0bd218342b486610bae34cc75a8e071d7a46cc12b880921f1175e30f839f0c22183433085690bae1b1c1c181a703021d1e52d8d251ce246cc12b880921f239da363ccaf18fe32ec361c2750611175e1c185d71cee24746db45d784f6121402d832b100622744108da4870737e43438d0e86430f34215804300f9065603c8593014a13a42758b1b0a0e176c1978195088605cc2eb85e906d5010e19086c306ca00bc44f83a300f21cd418189a50706010c3e486c70e8e3af46608c2f1b6e1f46242801322791f2675886f71d451d1e37c86c68e7b1214a1e46c79d4e3a9465b8c25090a09ec1fb92048d871b0c1b2c2f911b20d941618009007e199c39e8769089250bc25846c38e6a190e31682f90cfe23cc9e1863786360b82190c321085a2514285802f0a82241c35b85572156238c0a74321864216f646c85bd001209122dec2f9093f298c161432180f20b1c2c980a512b213a42758b1b093e176c19781950886175c3a442a189d2190c275427d88c618540158671100e0f2a03ec07d04fa3a2207bc3a30972193c0d08077007a03da13ec7c91cd101f6150807d06421d9c75040ab87ee02aa03ec27d10b201f213ec27d00fb01f43638e6e80fb01f415a45838c9a04e41ffc5050d3d0ad673a86f50ece39da03ec07d056a018c1ff446580c628ea1ffca3b07e61b0c51d40ab88ca0f5204fc51d0c9101f61ff80630476160c0d385bd1c16330424d827309721eb43e88db703321e2c04f801b00fa34dc055815e8b7b1bd47048cbf065609cc25c88d31b6a0b8c35d82c30156298a2c1c063047a160c61783f7042616f46608077017e2abc25089250b0e11841328eb911fa095c54045bd80c6126c41e91af0a3a139c28591b31a6d160e37a8c2d042627bc195909d197e02fc557845d12621a7a24cc011132d0ffe0318665034a08ea150c07f0542204a1a1c48524f90c268d988091f7d0a862de807f04fb018c0e7c6f70df23afa07ec063011103c637c8cc081131be4617407f8b7a01fc04480f101f9055613a830915da13b43fa84e7107a160a07ec3bb095d03c603f85bd0112164c27484ed01fa3a34748827502aa029473c8309184227240788a5a82ab164c03c938107c213a4659874921121e6207ec59309d6147403180fd02aa073c75781a31971073e30d81a31d061d1c2f6415580f2164c27584e9128a176c58d8443065e175c9c584b90e9103f62c984eb0a3a13a427680a502aa39fc75780fd184e0fd400c90da82ab02942c984eb0a3a13a427681551d0651c4008928b1141055605280790b26193433084e909da018c07e827502aa0c2434e4155983e0fdc24c40fd80f20e9401a83ff14b502962c984e909d6154403c85070bb618da044ce8b1d2e3a8c7538089196e029407e8e7c814b32dc242827d13f6309403c802b02aa3a94150908c81133a8c0448e7d07e601e413a853d1d4a1984052408980f2069c612821307ee09d447c89fb26d23a9203fc5bd00fe3a2474e8e9700de022465a891d097236aa044ce891d3202243668e7a81130e9c74e8e990112308c1fb82130a3223e48cd88b5085a34aa044c3a71d3a3a6401a802b1d3e09d428c86f523663a84695842d0f3e24f40e788b5068642c44f5826504ae14d452d808904c501fe2de807f0f93018c342ce950c771bd4749407f8b7a01fc15ac06304773aac0b2c6f51d5101fe2de8063075618ec11d8063150a0ad40b2863b00c61a14015899700fe142c81f89070b0e10f42df942c80ff01fc3438d3680ff296c28c86f500fe32fa342c63b02ca018c3428275198230bc24289fa8d0b1f2428584e70a721a123e4c181157918ee0b282b5074601dc0d3800f002218ec7578c2b07ee084c93e80610fe202ce23b80bb016518ee15a807702ca0c0c31d8d2f0d0f46cc28c463b87460ad403b800f02ca069c31d41658d0e05947418eaf0d9b0fcc361c01f0e7d05960b2823b9c0632e448e84b91b5d059603181651d0e11ac3d841658d9a1b0c0b284b9055905961f9823b0f920594972873e8f9303f464846c382060ab41f986c301fa32623a3c83d09351b0e55e87c90d851b3657a84b9055a1b341f987c90d861cfa366cc910d9a2ff2343c2b5074601dc3438eaf1d060fcc3a346878d0e1b1e03186c68d0f018c3438e8707e60e8c15a80770e8f003c008873e8d0f0e8c15a8077001e004455e8a7c8c77004431d8686856b018c0048003056a1fa40aa83ab00c61b1c0318747006e1a146608e0b1b6e3ae40cc897a8d0b1a1437a8cbf123a38223f4c0630756018c363803500c61a743a7c0130c751a1637a8db4856b1a143a782b5184e380c7578cb9006e24746d742b5856a018c1d5cebd0dea3aea15ac747006e1fa4156cdfb1b4e2474658423b87e6018c105908704760ad41c68393055a0ce416082c305c607dc3fb87f50fde147441e883110de139c1d58ff312fa4eb4225865b19751fa61f980630e8e00dc3f48cc11c161f246db47e9806e295c1f9848504fa22b437a936e8f9312148bc47b187e61cfa3a7c04b0e8f12e402446cd890a09f44fd468580c61a14363ceb30dea3ac2342c0350d0a30ac74188a10d4b0fdc39f4685806a1a14343c0630d391a1601a80630c76006448c86418dea) (q (ReplayFast.packedGroup 6 0x10d42b284ad06460cdc12582751cda15c473b4033801e11fc21580431cfa307c01981f503761ffc4238faf1f420f5402993db051900ce021800f013e00cc044ce671cfa1c2c0628e87064615c42a64033835a11fc0198991227100ce28e9102801f010c019800f011203b474b8c23028636aa076c0ed184a2a6c70083f5068632dc4478e6d00c62af475540ed81fa03b400c91930b4618bc60340ed81da062c3f0862f02470fd45e840ed81da301a07ec88f01fa00641fa87e1101503b61fa87e11b25022673d8e7d0112399c031895e811339f44478088801f00cc021800f1cf6308c00c83f5068622bc0e08cb50a3a1e7401e82cb14b639aa007c00f009e066c02780ed0b8603f607e8c1c81db0fd400c85c324fa121452d8cae809f258c031828c801f0e8c03b803d001e00440278c070b8630743c5806304ea20249868c2e809f013c1d18077007a003c00883cd07ea170c03e88af0a3a068417d861f024a048c38e837901d90b2e17f841d12d1013e1d18077007a003c0088dfb0f162024027828d8b86399a027c0630c963a1a019c9ed008600cc027418ba326062a0cdcc25196e2a6c096418b97fa3244096c3f50685022660f8cb10fa2369a027c73504761cd40278089025a050e00c83f50fc104b639a80eb8df236da027c73512bd00ce39a80430066013c075812d01123092096c019153d03ae24280ea809f307c65885c31cce013c52d40eb81e232da04fcc1f1962121413d807280670e8c45f818b008600cc04f803d035a519c25982a9051a0ccc84940b985c62c7a04fc3a3117e004423b91390a3a0f8c07581430d02430a021c7ad0336010c74e809f017236cc41b81dd165204b4739426f84e628ca096c02b074e04b4151850b085a139c81f88250aca21340bfc3230b7504b61d3877d109e04b4699842d207e20942b28fe4825b21f423c847d161609c413780010f6e1e043d28ebb16ea2ddc1d3817d0e82209400684ed1fe20394162830505a204b416088270646159c81040b98f5a010c50d409f8f5a066c0218e9d185621bc0ee8a1b113e39cc0098db30fee15943be89e1205a2c2c4278cbd08ee11f423c826d04de09c4219844b017205fc699850b127e139c04f8eae82ff3aec00087b703821e745bb812911663abc30883cb09da4ed49a280e50a3e0b2c0bf40b9800a000c2e889510171227e0098db30fee15944f08cbd111f00fc46c486f8f5a066c41bc3bb07551fde27484eb207e13b428e93b51a6518ce20886328f5b066c3d68ea68fd32ba475347ad83362ba2359c5311311066e35987ad10f2066c10486431a49066e594819a8f5b066c3598043079a2ca4735807d0a3224fc8d98d2a8f0f32bc2f58cc08c87006c478419b8d66010c0cd8643041211fc3c3851d09d6159421a884f03021df23c3cf9f030220da321cc230c86077450d8dab11b20be4161803f0646227465a4643879a1e1a0cdc6b30086066c32181f90412286c3fb856509d614743f487ad00ea0c8c58a47f788fe10d442787f1183a468c69247f188fe10d44238fa10a9a40cc7cd47e983f20f3428e829d0f5a1f261918b1a8f5b07e42768f9f10723eb41258275183a36949da8d248c871acc1dd819b0412190a0cdc6b300860f34611819b0f0f39ac03e893f0fd234aa3aec531026d066e35980430776236433f82690c5a0be401f88f3058632d418d832305c2066c3a9473b802a1b1a359c7ad08fe010c39d875d0d6607d45948e6d04ea21bc98086110ab63aaa359c47f140632dc13d87870d6639b23aec47f16521d740fa81bb0ae6211c4258faf0f9e1e4c2468da505f603141918163032e240c3e4475d8fe2280c42c87fb0a42068c3ae47f180560e7c01b88bf07330bec062870b06461fdc2a683990ae2330239dc7ad00861cec61287f11cda2854751861110df11fc28c87ab107a112c1ea83ef078e20860088a5a8fe3170c6d6878703ea0be446c82c3007e0c8c44e8cb68f0f3aa448a8aea8317062c3f8473b8f5a11fc021873b0f0e21bc0fa81bb0ae61ffc4238fd11f5e3e8429083d517fa20846d2486f90b21fec29089bd2316073a405ca5b1b491e1e23f880b03ea15cc7e8851d0f0e0314246832315f232ba410c05327b51e1e01e82fb018a049419181970f0d20760d18cc08fef32bc3fb8e7690171c2c0e7473b8f5a11fc02185c3101607d40dd8573108e3f447d7852107aa2ff41fb82f91b5e0b0c9e194770e76273a405c915039d1fde2b88af88fe30bdc0d6913b26ca49b23d6c0430f5a3a5a317c4850c5d028e82e80a28f5b010c409404f890a09d42ba849b107e1eb41ea804f01451fa600a8a5a80e7004c05e80728f93058469246c7860e22dc93e467388aa006c18345d7a5aa25822dec0130c910d96242913c84d7142c8734043879a09ac02182f906ca273c16193c30cce51da021c043079a10ac03e861f0c2215a449f822884d7010c39a89450453073c11d4195930230b2021c5bd032a0e7c1e680430c220be433f93a5045209aa2dec19508560e7c1e6807d0c2216f430f860d0ad219842eb84290ce639dc69b86c31d7119ce36382750ce51b1e37c8d2d1c02309400a86888b7b0f34215807d0c2206541cf87350c3e183433085bd0baf2afc75345bd885216f473b8981185d16f621483210ce510a630f8611005610643da89350e4e) (ReplayFast.packedGroup 6 0x18ac0778e67114a048c228946f237615cc23b81f506c60fb2077c03b11b102a601d88d91cd501ae03580530f5e296a035c05301861a9c0c5816301522a3c7338123183a0484035812f1cdd02a602980c30d4e062c0b1862b01521ebc1d081711cce048c60e8121247639bc83a8e7081532a3c73540538d4e058c061805301de02a2050c49b1fb20282077c02b080e00ec31592bb14a21c241f440a98d4e058c0bf805303160dfc061832100d732bc7358c1d1ce2120c4c740538d4e058c020816b0c56138c029840700560fa403580a912d9014e35381630082138c315816b03160dfc0bf80c30296086456c823700a61a9c0b1816b018605fc0c5837f0082138c0a582190c562b6411b885904ea06040778d2f06123ab211bc23d1cd634ac6d58c231d323a6c09482130ba50866315810912f21e343948713053d05fe353817e820f06643d440c38d4e062c0b1873500c6179c0618219195e39b46fc828f024609ec0b58da5067a066428b8a3481871a9c0b1818b0bce199c08380c300c60864657828f04f60dfc73786a71ce21bac13286d504ae2a4a10cc6a702c6062c33382cc83e739f40cdc02314b5062e0e78d2d02fe1a1c736417f951e058a0b8c04111b105ae159836082c7003c0a1c81f1d1504b62e182f9165236a415f841b184104962bb93230fa60582091cd2509e2399a08bcd29002a3082088c1290222496c55240f5803634aa079c451255903b61d280e68173156c74b40539d460204736404f803634da021c92507a2067c0d484b0801f010c1e6800f009e014c1dd8e070bd236cc05c8cbd20c206640768e9d052a12042068a531142238c739828f04dd03b603182451ce6002446c40b99d06007c49c8e9d12fe3a0a044c57509ea20fc2a9405b907e213c41983d280a70eac027c00f00860f34027842b08fe02e414a805300b60eec0ee906110f203cc13d8089051e45c46d240898086003c02780b900a6016c079842b0776077443c808901da007c54440ed83f213b423f801f0ca229346d780ed1b6103ce43c8caf11e22ca42d140899b4e399c6588b391139016e05c8053009e003c021805b01121e1c2c785ca80b7016c2fd827b03f213b423f842b1b4e3a1c1f281dd1652236433f82f9183e002416282c3154a0c8c6938af923ca03d4386405b99622ca400f805b17a103b6311839c811339dc04491f50fe102e6027847f001e010c44788791cce007c43e405b87ea0142029c04f085602e2027c043009e014c1d6805b196a04b46118a5b165239aa02dca5b111e39aa029c04f003e013c00783a501e6014c031933726da13b428e80ed195e045c5628cb9166e32ea029c0f3001e014c02d8123028604942428163149605ac28e84eb0dba296c6fc416b83462ca46fc4163828607cc6c9412599322af45948cae824701e42c983bb09d61474092861a80b7014c079804f001e016c9b6851d024603b60bf875280b703b40a1805b02c612145258a9f180d058e4e28bd080b72ff46c98c91090a016c8a888108287382c66088ef1b6d03b603c859309d213ac276851d01da04963a98323121a0b0a076c0ed17a1048e09188ae81e7014c027800f074a010c1e68077127203cc0928645165201f41c184570e8d0496007804f111e296c4e28c1c81e701dc1d283cd05ca0b1c2c981a509d213ac33084ed0a3a03cc3228b1b11260cbc1998b2900fa2ccc86d86cb07de0adc32a40f38b2613ac28e84e909da24e407986f521b60fd461640fd87660f642258477088503ce61780ed87ea436a04fc4eb013e13a2073c0771f7902e650d800e813f147434a404f801e010c73d8053013e0044027928b19622ca473382ad0346164c8f9404f9cf6013c51d409f9cf6369c04f8cb1127228ea04fc485149637ec03c859309d614743e4875280ff147443a40538bd2003a027c939013d00ce1d2859301e613a2007c7e9001e010c0198e7d165213bc73640338066003c021804f00a611fc07e87fa80a7014c29086f7165201fc0088e9f0df24a2c04480631ce9022640e8e7680ff296c73a40539b562ca46d2806301d5013e6d38521009e39ec37c8fd11f3e3a1c2b9883f1bf6404486582e31f362ca4733404f9b4e14845948e67034632c4410928a8067010c0198e7d009e170c73680531d2e11fc28c87ab107a0f541d48a5a80a739b413a8e0100c6007c3448eaa809f00cc0218e7d009e170c7368053196e2c4c3e0405388fe014c41c87f31f3e02e47cd404f8066003c01b83cd1d2e437c39a80270b86086403f4033806610ac00780430b86013c0fa81bb0ae6211442581a105f603143db87cf058a0c8c24681631cce065c48194551a4a229409384f101cd013e021800f0066170c01b80890732050423f8037079a06b403a804f00a60f8c0b889031072147421282e9239e04c41f7823712b502262e180890e161be469b802307d5013e0a081ad07c6272c4814033808600cc2e18e6b04ea031419183ad205500ce00783a300860f3402785c305f6031403e803301da009c8ad928b02d503b622b81a1058a170c10c80631bf23494738923f136100ce01b90df0e6a009c10c400f801e010c7418c2b07ea2284753877d10664bcc75d400f8086003c01980ed08fe21046128bfd01fb007c89e40ed88fe39f46d38991227900ce019800f1082513a029cfad1092))) (q (ReplayFast.packedGroup 6 0x124421b40a9805e02a2212c619027611fc41e8fd908621d2c1ea441d88ce104488a441b846a106401a8790881b0b8c312821307ee128c8d741458c3208d40a243ed805e4b8a055c8711f423ebc7a18f6d015631821f2c6650a950e0e22581be867700bc3b1850f09160cec1c143e3808a130a1e9c01d14550b4616882be81eb007407a40618026018213ec66104f90f4600e846a877f007c52142a3803a0a8a1d6c01d136508f6007823c81cf0e8c07340f781ee286a189c5f906250d1e022834687570114909439d9cda0e66447800a862f009459e413584ae04d20e7c555008d057637b8f9081432b244194047808e05740508cb7008a0bdc6594165910a43420aec0470c3503ae02283a501d502864118047808e073c18b8e8b014205fc0878e970c4e34b41d0800b1cda05747558663208a156c04091bf0c1e251c73e89e91d49057602381cf02c902860238317039e3a2c0058e6d01420572134c01f13b502860318e970ab604bc75282691cfa113c050858c84d3018c74b855b005e11ec8fe8ea7089602820e7c1cf001621620e7c317103e073c37b89731d09073e0e7806310260e640e7800b0dee3aec134837f0906213c4438eb687331d9c0e743838ac610da192cfbf207221aa18bc15d05ef1d9c00742698aea39d20aec0470451028e40880bd014502a619385ff026d011e02280a9001639a40ae827304d20a3c02342698ece0576054815c84770e9433286250c1a08ec34f85fd08ba111a11dc503077e111a054c00f04d2199421580a9008a002c11d42b788c61b8451e819f000a444a15aca95109d0a2e30a896e84d3003c3b38269011212ba134c00b056a003a11dc54b00f9089e9c0874882bb011434240f18a0a1ada075c34900f902a6022800b01d6003c748828f04f602a474a8047801e0114748800b1cd2018c7448483052a135c2f494170776011c0da91711bf903ae3b3800b0bba126c0758f891d0d03ae37a8f891d090226240808880b715d41b1400b80160c9402d8cb7151e32cc007876701e1016e0058325008a32cc00787670c35002e17c8a8f064a002c007823d05860c8c4718c211d22004c508400b80160c943b381cf0475002e0058325008a016c0078e91047a10b481f85411d26135c02380450aca09ec0758dfd03321aec3d48e950b223a22075c04507761bd474a405b85160c941dd80450d0a0c941dd82b7095e002c33f82f905860ccc13482d10a3a18a417b400b81d60c940058cb7196201146598b29138e2f42005c0eb064a016c0058e7d008a39e2023cdad008a36a2005c00b003e0be419280eb00b6011c1618323008a0572005c05b0015011e5478e8a801703ac19288d9008e3a2c46c804707063a24594801f1842002c5818e8f0d62291c57d405b864a016c00787671475016e192805b0516003a02dc32501d6089c24082f916520b0c00f8323062e4fa402d4317803e0be416182270902003c316878b27d220241cc8ea2844f003c145800f1652089c58c8c2507ea2ca461282f905860c8c00f902b04da1c841058060844f3a5c59489c7184503ae192882301d6003c1d5800f05f223641618047003e0c8c0aeca111d2103ae3b3895f01d60574145801f0efa20fc4db822685170be41454227803e1e2c40482f905860c8c9e182bf0ece0ccc125826d0e420c5c098822715e10e66113839881d71d9c2e180ea82bb0e740ae83ab951e39e20aec76705f2236459482bf05864f0c0238c21003e0c8c74a815d1bfa000481583330f3609b4390820b062e04c411385ef1d190e762e18a8f1b5108ee192823a87330c8c1978333049604c41368722872f33a437a8ce686f3338c3d88cfe86bb008464642d189ce0d744a5426985f209a433f8629281a24fc308822705c20b4484387290d72194a17bc67f141225644e1856506f213a20b6c2f7058613ac0b691028087011433080430c2a118c0029113091e06a4403438385f20b0c13482b71131062e0c582be86f34e048448748864b0074192418b85860b14191888c813309640d4818a80b7003c3be926320560c1c427805b049a09b42278c27013230a21b1c83316410d8622a9312864312044c741c98332120413d87a92586159482984eb1072267a013c02703910c16240888685ff4db42ec851085fb12144b542e98ce200ac4eb89ab08c6062ca2e875b213d0b4617e872302610ade17282b6859b19943308f9285971f2c2b5886a84d7118c13542b7874618a484142b38a421922156c60708590aa663483f51e490a7e63983f51e5d0a462bb8160851b1b84258426f88b609ec29a4061817a01820e4c01d0391027e2c9809e847b014c7484217a39a0fdc10b4237a3363142112c47f0d8d08669c992fd24e907ce23f88868317125c378825882ff014c75341718dee3d720b1c6f718f904b622d870682471984224412182524c6c8f441178656175a061c3f307ea316a029c053008a1a9c00780c31cd226cc52d40c38d4e003c029804501860eec6fe82f1111e32cc830827b02423a2414a84830b8636a454481990022045c519803905220aa41cb82250fbd04860228d29266e13b409640ef8ef648b2061c053008a1a9c00786848153011431d406b82fa05848c282c880a701ac0bf8e6d1a5a014c0f9406b80d6014c9728a5a80d71a9c0b1818b0186014c03580a90076) (q (ReplayFast.packedGroup 6 0x1e643098617005a42041fe836506eb2aa407392210ad90d9619a83f306ca33cc3bb92cd12c10d9637b8a9d1a050cd63998cf0838b005c16f83650dee07143b38f3686070cd43cf804506ea0c0c49e925d081e42c41918fef09da1d9c3498f3f003e29ea19ac3750606080401682df24ba0afc4b8832305c60f240db83e70402114401682df127a497419a82bf07fa04c4a0d82e3064625c430b8605080608b40f1824d22ea1d9c21c86f7238a40dc13a85731cc110e617191c520ca09d40ee847709763d1a201c4030dee27c460c440398ca0fb612b89610bc220021f3c2df0ece0f961ed86f7038a3dca1edc1c51ec506de8ac81b70fe90f26309861703a20f6c22883c90dee3e344e0857310990f6e4df8f5e86eb0c0c1008617005a074400b8375008a2b4478382df127a4974207941727ae04c4840855707c90c0e18183db04860f6c10083030d9a00b40e8885b04ae116c16f819487b7080430b801705be0f6c0e287671e610f6e00b82010c2e0c0c1ed893d282e00b416f82bf07fa04c420790810aae49741f2d41b057e0ff4171832303da286c4e9814f045a078c1269175049247143b38809143e3f6420180b487b7005c16f81c50ece3c62181c3db06060dd4100853b0c26185c0e88f7d1f1a0b7c00f89f312e227021edc30306ea080430986171eca3dbc7b582df057e0bec6ed83d38a421a3a181c20106ea0c0c22886170c261bdc4d083c9805a3de416f925d04ae1784191880104910ed61da83bd87e64ab21dacf7904ae5202181c6f705be071418143758402074400b82df24ba25c419183650dee10ec78d884d15a50d9600b82df038a1d9c791433190623f640fe4327a0b63cda18fc75d14150c0e3b38f6281bf037c09d430185be1c6415f42cf84e64b6a0fec01f08a249a20e1c13b107a3f6446d40a3890a028a0dbc21307f6070a0cac01f0bc20002095c27508fe4ada05cc0190881005e00b80b90a16139c095903e8173005c32381b70736018c0238143108602e400b86470736018c0db81430dee3a7c0238843074e0654432898b0ece11544968eba832b005c323839b036e050c37b906b068e065475d41dd84ea42e20dbc0170c8e0e6c17b41938f1e404456141678c3211fc09d883d1fb20f541ba9274820314740db4065842a0cc200bc01703e2019400b81930a16139c274802f073e040414c88bf0d2e05a42dd4101802e142c01784e90326139c2e780651392167c2db810105ba01140b386850a56003a0b3c02f002e142c0c9842d0c2a13a403289c912420f1427385cf0b3e16dc08082c507de18440ee851d008a059c2d6832b11723d420b3c3d7106a20e47f68fad03f901960c9801703da019414c850b09ce0f84293816680cb064c00b850b09ce10b430884e90b9e159401780650b0216fc1e2844b008e0b3c4748432859f011c1808251041e40d435f4065885a185428584e709d2173c2cf85f900c9064e00b850b09ce13a42e782ad005e241c4a286b70326155c16781388327005c4a281ed120e142c274802f0d6e155c09c830f0325059e2858045005e0124996830300f6059c27440658a1600bc273903f0a4e14c4a158137078a16042db807b01f601941814193928a241c2858045005e193c34f903f0d2e01242fe83030d6e0f240c9430f882611741e243019ed61bd47b642cf88c21a2a10dca9702bb1be49dc40db8df2057200bc39b002d026604c938507261d8200bc0db0452005c10d847d063e1f1210dc6f90dee3e4418f8f988213289c020862b09c6042409b401784a6005a06dc01708ae086c00b82290c2a0b3c30f8301152e1f1413a830f1006036a180c6f90dee3e647bb801d07d50b3e1cf83488437086c16788d114ce1d42167c2290fb6210c193421b802e08a422487b511a2112c12986f71e823d747ac89670435094e30a839f0d61005e1cd801681530a4c6294017845202a4167801715c208a405482cf086e005e1298017034e12340d383bc802f0f4c00b42cf81520c0411482cf15c21844129836508321ed40d3844b15b609cc3ec8a3904161b4ca4a43659246157a167c437076a069c16786f90dee0f947ae8df71a123e6400e8364876b094c37c86f707ca31f4a418f9881530f6c0548229076a2b8411480a907b610dc1dac3b508fa083c3ec8adb14060fb451743b58df21bdc7bb8f91041e1f646848a03076a14fa1edc0a904520f6c570801787ce157c00b878287b710dc1e9c6f90dee31f43e18f9082e31be40b841cf8baa10ca054c3d30f6a474c28791110152133c20c8229005e073c01a8a0300da177c10583db15c20fb61da8a9687b710dc37c86f71eee00744f941cf839e0f4e114844707a62b842af8371841a1e0a0e7c7b508960c043a68371039e2b6a1b8c6f90dee37dc7ae8f770b12342219dc46b0af50c9e56d84a50abd0c061b883ed067608a4180848b00760f6c39b922b087213ec1934301888e11f456d83d306010dc6114833b06e222e423e448d88fa083c81a8ada88fb3df437a8f7e88d70c8c59182c286e30cec11484490076101c37b86f91f2e3ddc7c8862b041e0dc426f83e91f32129c68444498452111e37b86f903ae31f221bc6f7160d0ef612986f70df23e445738d088677184419d802f0ec6143c28691fd088e0ef426684370e1e43ba223c6210c220e7c30685630cd2) (ReplayFast.packedGroup 6 0x147458784ea83cb0cac148902112c2317c2b282cd0c9901ae03382a700ce01ac4e283c080d70e943be8a5b0e7e0d8c1fa86f509fe31ec63986c5158a184c1a484cd1ee100f6033803d1aae056c002803d00d6019c15387850f761e2c40481d118963cec19c817d0656045c98690f920460b1480e8ad304da093467081970a920792035c067054e296c3c587810f9a126c6ab8c4b1e76373479b8ce100d60cac1488565017e3c6a01ec067092211d403382a709ba1e143dd878b0dea126c67182fb007911d603382a703da1e2c3c284910fea1eec23a82c505820afc19182e324c607dc126820b26721674224817d0e0a19d223ac6f5089213946e7415b82b603b650d80ed09710ce679d8ff1065613b4932902082b70ce430b8311058a019c153804508ea12942598d97181a34540ad8e3889671e1452d87bb008a12ec2c284b31bad12ee02283a50d62358a259c17d0b0a0b2462a44a59c3e371c62084e51a9511d619c861706220b1403382a708ea0e943c28a5b0e7e1eec1fa83c10d6231e42c2894c88eb185c03382a712de2b044a44339808a0ce403382a708ea2c341cb4475854e11d43c5873f09360fd45ef86f517b911d65868a3686730ce403382a703da129425d8475096512ee1d28613099a12ce0228a5b1eb61bd47ac44a58672019c0f684b3097611d425282c1057e0d9c1b244bb80ce0e943098311099a129616282a714b61e144e384a5129a1eec3798ff089670ce403381ed098612cc23ac0bf155e15f423a85fd0d1a1dbc25d44c3874a184c26184cd8cca495a261c06709670a9c52d8948894f012403d899681df3d5c62b8f4301de3d421c5c6130e260bd452e84a68673019c28981ed09660ce4302838b09770d942dd4339896607b418882db04ce0e3419c85ba84cf099c91481e689674dec1d286130c3e43d4188866905b612cc19c8131058608bc372946c89670e9487a876f0cd112b617988e6894f187487f86570dc610821b2c33907220ce416d8364894b296c4e38bf489471bd478844919ab21bd46ab444998961bd4626438b8a260e2c17a876f0a4e1122247d38309d51236199941488d717ac7c744498e5623ca223cd731bba2a9463044419be62a9463b443b8dc64e9a21ccd670dea3592214cdd90dea375a20bcf430dea3d02201c01f0036355a1f6c01b1af90cbe03383ed00360e7c0338d691afa059c19743ed803635721f3c01f0036352a1e9c029046a1ef422c437984ae11543554375803e006c6a7434f8796424420b84608607023c1814149805208d422c920f26fe01a488d831902910d3611a8459241e10643da91d3244e268a057c03500ea02bc0d687de865f006c82d8d78860700a411a845908324dfc88d806c85ff416c71b42b7811e10a2146c44b1ffd09662cd8fe4848b084c1fb88f8836f1b040db41c585fe4cda0dbc4631356275c1e585150be217e484c875b084e254c1468258807b00f442f41a9a0b639820d0d05b1be905a60cb812082bb118c4d582b713ae0f2c21381a9091d01ce24180728283000c0028fbf08aa221c1369363244504063308463037d016613a805881ff0014122405984ae14f45108059126503e660982ab182d03463dd8ff080cf05740e28045002e03e40ff8017038a057410080f901a2497416f82bf06ce0b8c19183a5005a1e6451b8aa90c8a272407f833902820d344e981e30416019c0fb87f31f5a092c136810081f303440ae82010c2e0b7c0e2804501f2007c3cc83971552272446e81691eae2c0c7a141698dea3d042558f5481f303440ae925d05be0afc1b382e30402184c30b8323038a00b400b81a106720d3c1a680f903c60504105806713a607dc3fa87f310623eb43cc824b02d209b45548101816a11dc08083b682d305a437a801f06f106860ae82df057e00b41fe80d124ba0d9c10086130c2e0c8c0e289c9065e04c411681e3049a1e641248809106205a437a8cff0eee34120b4cd030eee33f2068c15d040249741918045002e07440d080d11882175c56840d1834207140ae820124ba0b7c15f836703da00b430983fd06ca0ce41718323002e07443af856d02d213ac28e81b70dea31340688f2e836f2b4c4328c4b12c23e8c8ac41a1838a0574100925d05be0afc1b381ed005a184c1fe836506720b8c0228017034215b40b48375060606dc33743c98dea315a181c3030dea3d421bac4e909da13ac28e80d9053f007c86d83f5053e1bd4638436587260d3445541478cca0d62078c1470bee03c2034c1e726fe446c0344359874a415219ac44f26e220b44178faf10920a048fa8432839b1bd471d4195874a43d20aec1c5005a005c16f82bf05820b8c19181cd1276098446986050c0e185c3af83590df21bdc21b83351a123ee40ae845104ae06521acc1c5005a0b7c15f82c1039a0b8c19188d3002e09841b3893b15b611f40db855f15522c5c10d8339072616bc2768692866b071437c86f7086e036c7ae83d31bed0c0e0e88a79040107ae16f83a3005a0c0c7fe814101fe07aa181c3a322b601e41ac4301865615dc81b41c586060714180936c838b00b418182df057e1cd449e908107fa0dd401682010c2e184c18182df0f320d940e2925d06460cd41e486f719e6116c1f643c999ce340c087845b059e14d46834365838a0804181925d06460b7c15f8735127a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4656805b1cb1039600f83a50c26133437a8a5b1cc5038e37780671a26006c0ad40a3807a00a402283a500ce028c1f380e31e1e35940728f5d12fe3d042c89337091e13b49988ac514b6254c7aa8f590d92529a072c32b024a3d049458a6919cd038e0338045014600f407180e50356090c6ad893903cb164499b848f0d961b6c998897712a506ae033804507ce038c27f8029008a2b5c52d8ac50f76161416283110c2e1d9c7a940e58146019c02280e503471bd46b340e5807a028c0718067008a0f9c01484ff008a2b5c56287bb0b0a0b1418886170dea3d5a071c067008a0f9c1d281d11a961bd478880e31e0e24e42c8936d19aa123c1398313266211d418489b915a2197478540e3808a019c1f386f51e22352c0e88045074a296c3c08f0d0f4a1d04568905a814700f403380a30806038c0d180e503560f041408d708357019c22881ab1342360a0d5c029074a019c309806b03863632072c06708060b543be878507e620fc3dd80e5035614741ec847712fe07947b541a3807a028c07180670806355c3be8ad7052220fc3dd81ab0a3a0f6423b81a31e3607962c889b92662123a0d1c0670806355c3c087a501c607443a08ad301f1038e03384030052038c0d18d9103ca35c4945857f1919079603384030052038c0d18d91085611442898abb06021474423824d1f5e11642f68d82834700a43be91b306c620244bf80e51f223dac811928b19f90396907823508b20b140f240e39e76355c19591b32042126c2bb8ce125163c6a051c03d0052019c05181a301c61d9c136897f08a60ce428c883d106224246b5893926da039464443399b020ce46b7445380ce0a0452d8d6e85030e9414040e3807a028c0d1806708a6038c23a8d551a9a146449c936d107a03946414475808a2b5c52d87bb1e3206ac49c93370e861b2c36d869a81c700a403381d101c6355428c81c308fe3f6430b888711f5038e04480e300520e9416a8a5b0f020fbc66f87a501921d04798937b282e235ca5344538ece028a099c131042a044a071c3a500ce483c11a845900d60b1412680e30265068e00f81a28503199c87a41a38036019c1408d4d12724db4367851d03461d9c6aa4281803600a403387671aaa14640e1847f1fb2185c44388c081f30e9482d40e58a3a526a051c03d0052019c05180e501f209b437a86cd1b0909b60e8877d13ce2b5c366883f0896116c22887bb0f9e16140d582c50a3a0b0418883d90646181c42d847725de058207cc0670c26483c11a8459058a093437a80e3074a296c1218d8f099a35ca072c03d0146019c07286f51ab1039601483a52366296c072928b01f1079612680e281f3126c51b40e595ae1f3c0ea80e509263ce2072c7810f4a1d0437a85cd1e69038e0be8ad705aa1e043dd83ef0f4a239407140a380ce1bd445e403d807a019c15380e501461d9c0228a5b1c6d028e072803d00ce0a9c0f280f9014607f672b82a10b22090c03740a3874a01ac60c83f51cc209d407980a300de24e465540f9807a03940f28067054e011407c877904da114c0fe851d050220d4415881b1a3e055468d44538ece00f2136c0450ef22f8c609885d054220bc2b2859110924c8c03740f98c62184c07c83f503fa1474140883510560ec41d784ed08a24cdc03741fd89d64db42b280e100dd03e652d80f883cb019c153815b8ece296c71440e5807a019c153804501ca09b40f2815b1aca468c3c5884f10661fd422980451e9e07f45a08f411272339a229ca5b008a0e940358f58859b1e943a041e5807a03941368067054e011416681e50ece296c6b141e5808a074427f8a5b0f0a1dfc3dd8453158a1a4c2c28afb03ca3cf2229c7850f7613fc02283a50c2601ac34985851e7e079616281e4859b09b4033804517d613fc02291b30d26126c627893917ad09b603382a7008a296c3b38f0c81cb00f403382a704da03944e282cc8783360c6b883398b220a8216ac785115e1eec28e81aa859b0e943be82cd00d60d8c63842cd94b631e2148ca5b1e6d09b601e8067054e03944e283a500ce09b41488bf100d6296c5fa4291854216441218bec84db1df427f8a5b0f0a1cfc1b187bb04da2b147f8869318da0b14061861703c909b61d2861300d63fc434982c518ba079607f831081cb00f403382a701ca1d9c099ca5b1aa9039601e80e500ce0a9c52d87850f7604cc0d5851d0b7a1d9c79541ab82fa139c27584ed0aca03a48c290208267296c1d2861300d604cc30f94a682671e043d28f310e82114c78c40e580ce0a9c52d8767189101ae30989d0807b011401e88dd007a019c153806b008a3d74022806702b6359419581d10f0a40ac93187bb04e209cc0be902104aa40742b2856f09d613a428e84ed276a039407481ab02660b543ee415b808a3152035c067054e01ac52d8045074a019c37a8c571ace3d6c27f8ac50efe3d5c1a48f5080d70114251403d80ce0a9c01e806b02b6271460c415b80ce0a9c4e286f5183501ae01e8e2b007a1bd4716403d82b6019c153803d00d6079403389c517ed07960358067054e1df452d878b0f0220fc40487cd04da07944e28c7c83cb000c002832b03ca0a0428e84eb126e159480d426d8f021f340e0879d0f1620243be8833107e296c1d2826d1bee31f47cc88b30f9621b43588f9684db001419581e50502) (q (ReplayFast.packedGroup 6 0x3db47ba815518c103e637a8949117a296a072c0c30c2e25ba061c0e500ce00f41f0937b28d2038c37a88bd018600a4927897f1eda3dc42da8cee81871bd445e846f008a108c0618f710d8a362a061c45b12fe030c6308d731bba04a44c640e580ce00f41f0937b28d211bc071804501ca00a421186f503aa11247978f351ab2373c1fb812908aa2632072c3e10dea07547978d591b9e022451b93e5249e1e74459844881c700f404e8045074a019c3098049034a164c1638079099a198427584e9091e2c6c4a1851d0aa21b2c9c5933106460ccc0b9844308ee12c405683d9006642f40a4883908423eb4448937b00d6195436980d50dea25847ca40d584ea1aba024c03d00920346309809d008a4dec246861f00ca04c410a802900d61ba432994950e4e10842fc84cb06a2196a024c613007a0274033937b091a065409880490cd1027616d945080d707841179451026101261178a5f0e4e1c3c346403d807a18640358049008a0e94033809d1a2a006c52d82fe813b00f403580a3007a00c430c806b038a01240228067013a034412a8d5f1ab635841bc8d6281a300f430c80f900d5027601e80310c3201ac0e2804906220b1400684ed008a135c23d809d00b6231c4c0889a80d7012401e80310c320c44162800d09da0114033806b1c72016c6b2406b809201140e68049008a00f4018861906220b1400684ed00ce016c21c4049807a01ac0518049007a00c430c806b038a01bc068831105ae0b6c162800d09da019c0e180891952038c06a40d1807a186407c806b809200f40188619001a019c068815d00d6397412b81cb05263982035c29300d61a1c3b940d181a20124037803d0062059c4a640d59a3e305c5528a1b1b3d0346024806f007a18641d2806701a2022465586b10062186400680d51a420c4416284ed18322a9450d8da081a3012401e80310c320c4416b82db058a003428384ed00ce286c3b7946902621e2406885bf055d03463b986f518362a946d1406b8dea398a024c03d009201ac051c0310c320c4416b82db001a140c283941702620854045907b08ce0c7a035c03d0092028c0728619006200342768311058a07f40e2806705ae03440358d6b1ade095c0c986d51266225c39e820b0426286c6438bed28d2087a068c0e50c3200c418881fd038a019c16b82db02ce02246c38c8b282e286c098946904ce00c40b38067033a09b406842739106222c31e86fb21a1028e01e804903fa11ec0188619038a027403380a31ade26045f640a383fa11ec0188619038a027403380d10146059c6c3826d88aa095c95585d70f02213c3d289a884cf08b410fc03500d1038e01a941701c503961d2861920b5012601e80310c320c44162800d09da019c10f80e5043e00f430c8031001a01240ae806704aa099c1498d8c843f00f430c8031001a01240ae80670dea07f46c5825703960a4c6c741cb807a00c430c831105b624cc0e5821e82bb00c430c8045074a09f433082ef13ae0574306808b0c7e4e12133c03d0062186418882db0c96200c7d093db1f36072e10582e3030a131c1614165806e0d320adc0310395012601e80310c320c44162800d09da019c02480e500ce00f40188619001a13b418882c5009205941d2815b04aa059c3588d8c84ab00f40fec0310c32072e00681ab89da0c44162805a82cb016c6b8415b8062186418882c5001a13b4033805b0956362206ac0350062186418882d705b60592024c03d0062186418882c5001a13b41d2806700921bd40d5815b00b603520d5c05b1ae5056e018861906220b5c16d82c5001a13b4033805b0112059c647815b1b1d05963b780e39436038a0adca1b006a1dbc071d469026208b40344049807a00c430c8311058a003427683a500ce012437a805b1ae603560b386b11b1d0126024803d0062186418882db058a0034276806703da099c1c6836505860b8c37a805b17f236146b98d8b07ee456499e87ef0df60592024c03d0062186418882c5001a13b403381ed013a012406a80e301cb016c6c840e380b636242558d70813b186418180370139035601e80310c320c44162800d09da019c37a805b1ae6019c01e80310c320c4416b82db02ce363ca3b82c306e604c4117871114bd0126018861906220b5c16d800d0a06141c02283a5083a0d240328137071a423c06a80e300920b0c1b782f3016a129a024c0450576134405a807b132e0124299828681c71864018800d0a0e072c1db40d18062019c0b38bf4814700c40338167033901ae6b6805b81a22b5a01ec03d0052011403380a300b601ac037928b03ca011446e406b808a387c71c80671a2a13fc1f384d708a204f41d991bb0aca171441784eb09d2123c7d686cb0aa21684189933111ba1cb42dd85790646219c431824912c240a412588531176093412a8275091211643ab84b7083e2b3202dc0a3007a00a41d2806700b638ac20180e303fa184c0358e610502070c03740e3807a028c02d8067080600a4071806f25161f9a071c03d0146016c71580670856022422885131956147401a85a71cc2038c4d08e5681c700a41d28613069203b40a4405b814601141d2806701c6007c02d824300de24e42c8933726da0a8424786cb0db61474998895308ee12c41ec806b107e15d4652405b807a028c071824300de00a4945801f01ca) (ReplayFast.packedGroup 6 0xf40338aad0fb60d1c0b5855f0026013454c80a90646038e8f481c124c61eec3ce81d8809300f4024821a81bb00c430c8ac08093012401884250c320e7c06e80e30dee037207cc6f701c71be43588f9881bb012401884250c320e7c01e80898d621f12024c03d00ce012410d804d145e1bdc37c84370b8e3642026c5f301c635f41f6804d1f090126024803d14060222024c03d00ce012406e40ef81de28ba024c04900ce030c01e8619006201ac056839f0bea022610d80f900621864044824081f300c430c803d01122b6a024c03d00ce012406ec21b01ba14fc077c6f7086e03944f940e3865615dc25590211aed03762af8a2f002609b457040c380621864085835500ad012601e86190062019c03580ad0092027402b80a8815b42642cc40498062186418882d7013a0f3401e806706460ccc098804909da0f2c84884cb08e216842fb8427045e0614126821b09da42441f7824910063ebc1ea83d70b92150c40483cb089640dc23c84d92366228c28040498062186418882c5007a0122054c2c302ee05d417a80750379022613b849a80d717c488883ca80af4e2c9c683ca8093019c02480dd15321be493182571be50126033804900ae35ec37c8d9080af1bdc4514049954a006c931825718ca1be4220403d80ce00f404e8049066e49fc2ca925516364e2c07c4049807a019c024805700d606942c982e500f2198433284e9128602b404484e909da13ac28e804507ce07fc02280c30872011452d93b50151030e6e98c0100b23752035c057009201ac01e80c30c2e0274014831105ae035624680d18c2e04ca061c03d07c2019c061804507ce0e940688f4118aa291c52d8f4f06923d62068c067007a030c02280d101c6356c27f80d481c7011407140c3808a07fa035c03d07c2019c022804900ae07fc20b806b09d2159409e811909fe068a035c067008a012402b806b03fe105c01e84ed027a1594044c09d091a4dec098822d11264e2c014924f044e0224004861302910226927804509d6089c2a8800909a501ae01e83e100ce012402b8045007a0274077811909d2159427381ff0186068c27f816f058a0afc03585fd26f60e2c04440c3808a046437a80c281df00f41f080ef008a01242768057007a019c365811900d60b140b7406b8c26027402282c106220ccc9bd808900d604c43728a5f292a1c9c2104119808a3c3c1218f4081df13b4024805700ce011406a8045048607fa071c6f50d8a359a06acf071ab6313c6e887a11e79030e0778f1080af00f404e80670c3200c4006938b00ae164c052807921be13ac08d817307ba04641b5405780ae038c01e40578c3200c418882c5007a0274033800d271601241f0889301aa030c0ca80570cd1030e02284ed087210a40c383230586055417184eb0aca030c7a0815d18a9061e0b78f550bae31520b7c4390852030e55283c8809300f402486190062003428380c30b2601e42ed84eb078e05bc22140e38c3200c418882d7001a141c24682150c02119c35985a88187012430c803106220b5c006803d091a030c10a860108ce1e242d440c3807a01240338619006200341f0889301aa038c1d286690c1a503406140d5813a1864018831105ae1234098800d0a0e0abc20986b30b7d030e01e809d0c3200c418882d7091a04c414b8067001a4e2c28380d505c61c6c4c484b50186059c13a8f9b0fe63eb40c38fbf1edd061e37a8fbf1ee1038e01e809d00921864018831105ae1234098829700ce00341f088932716140c28383a50d4e1ac402b8789026e12d40618413055d030e1f082c509da035417182bb02aa13ac2b280c301c605746ed8aa51ae105760c38aa51b0605746c441879be237b40aec45522b2416421940e381ca317c63a84551fd5030e07180c302ba061c37a8d8a830f1bd4220415d80261bd422a825708664714423884504e23e843d1888522b207dca2280930cf2361410881872085030e06186f508aa2fe415a843282ab011414e8b1b01f301d408d40d587c213b416182d10646147406a80f90b7a360c9da8dec81f303945118c7481cb006c0098bf681c71bd422340d581aa006c009837681ab035407185bd1afe4ed46f440e38dea25844018faf235e36149da8dee81ab288c061c6f518ed015e30c8625013a00c418882d7091a04c40068507045e1b9452f93a70e1e2622024c0c300ae0122056c59309d206943328079008a00cc24786cb266212c42214057807a164c1f08079013a019c274938b044e05cc58d833309da13ac2a8851d034a199433082e5058e0114201848f0d964cc42218477015a0f6486f8835107200a43db88910842038c150829f005200f41f0937b00ce01ac02b94950e261b4c15f80d5058a31e46c693451be9038e20182908113065406886688093030c0718049007a0274246937b02620e9403384030112185c10a86b1022603947b58f7302aa317a072c7b108d63e42044c03d01ca00a492780891ed63dbc2da8cec811302245818d0281cb03947b586a518bd03963d88f8d066a31c2071c03d013a12349bd813101860e9403380e30c2e08543588113054e0a42071c0671e663cec20181d504ae1e2c93188890e5e4342061c03d018606942c980790cca2c6c4a1849c81870394061861701c600f404e806726f61234098821502260a9c07c86f512fe))) (q (ReplayFast.packedGroup 6 0xc4202cc0490012015c82d805900ce02bc0e5801303f902be024800912e2016402b905b03c205ca02cc0490012015c82d803d07b60024024803d00ae416c03381c3009225c402c805720b604ea02cc04900ae416c188803d002200c415f81bd05c6016202bc007062100ee22a8218801300240b881cd00ae00a416b82db0092019c3b58131045a044c126911b007602bc40786f702c63dca01dc03b02d61f7a057c067015e1bdc6908d8d1aca15cc09540af8dee02bc7ac8f4f06f23d52057c6f700360fac73085c71f25002602b82d705b601240338337219600a438582f5026208b408990a3223602bc3ef8009067a05e20e6c1cd02e200f402b81f70052019c6b481631ec507de01e80670276070e6bb8d7506f235e209dc119007a00a40e191b302761e041668f8082ef006c0bb41cd82e2073402b41d387423f520e6c04921960b8c16b82db007a0af40148067045a044c12690a3223602bc054411980520124396803d00ce0dd408c832e80af015c0e981cd03ee004c0b881fd80ce07620fbc0150f161fd402481f720d6078437b8f7315da3daa0fbc0490ece078437b8f731ed61d3c7a041e1802a1e2c3fa87811f5a1bdc0f0825713e63fdc73041e19f1a2bb47c941cd807a07344fe41d380ce00f4024805703c227f486582e30ece074c40741e180ae07340b880670092432c17181d30026076652d8ade83a700549588a5b04261bfa0e6c05702e2019c0b981cb97e62fc41bc8bf482e7006c4ee40ad80ce346450b8e4c80af0124056906b007a019c02b8f611ad21b0c7b14057807a0124056906b037a015c16d81728387392472583791c9905ce033803d02de0e84315860d02e639241368f7882e7084c033803d02de4ac4171811c80af015c05640a983ba471202bc04921960b8c835803d00ce05bc0de805700b23d947af8d6902e63c4a02cc0a908a20bb47bc80591ef502a678f8f2106f23c8a02bc3a10c561834385833705b600c403580570e7202a20decc6518b2318c1bc8c66834722cc6f1417389fe2d0a056c03d0092019c0b980ac830f31a46328c5913d22fba0b9c16f0ece05440bb8451076a3d1402c8c50815b019c01e816f015a05cc7908c451e2609b4711417380620e7c033803d02de012482d817315823d8a0b9c049073e416c01e806702de00c40b9803d00ce05bc3fc803100ce05bc0c381671ef5061e10983f70062059c7c08f870efa09ca0b9cc5118b2089463340ad85b605c4033803d02de05dc0568f1f1e12311450a8f22815b019c01e804902de1c2c0bb90cb05c60cdc018806b00ae05cc0548565015905de52d8f62815b00c403380ad0fea456409d8f7a815b3f640568433086a11fc22a8f8082e7019c0b780dd18cd05c63b3804882df004c00d8bee82ab106c1a641519ec635e43628f86829b17f40a64119880e43ec8ee8b3b0b720d12077c1d30951036ea21815108da0f2a044c5fd08222cea024c067023203bc45e808901b600a4024928b03823e843c08fad15960fe208cc08900ce055404486f902321bdc3438f9882c7006c560415d87464eaa0aac0ef1779036e044806701de2ef4044806702ba0a9c07780db14b6055206dc08902ba03bc01e816f0c26058c1308a7501b505be149804882bb03bc044811900ce05745fc8d8f002603720aec01b01ba055637b8f988233414402440ef8df2022206fc207078d02e618a94388143199405f8aaf09420a142d989130da102260778049003e037c02480ef0112007c014803d251602e2044c0ef009200f403380891afa3d2c7c58c6b0142206a044c03d003e0744044807701731e2c24d8ada81130e8c3ed855f0dea04647c189570cc2022422b80b904ea153c23e411984ae1f2c165882f0e5e47fa069c03b005218642458407034e477459d89e30aba0abc06940ef807a019c556803d04c2012430c803d0526006c018861915821f1206fc10f007a296c3e24049807a012406f821b00ce03bc5e084f10d25037e06f803d009205547b2803d00ce35ec08c80cf18d2188479283752336276c24d804119ed046601e8f2508a207440ae89571f0605bc014803d1f16019c6bd83a10112158467b8fd5023105be7be8f2514b231a20aec03d1efa3e2c1d085b5095633dc7278fd50052291c6344155807a086c0248067007a03bc3628aac827b0b5c1184133a36e206a07cd1b7129d03be01e826081bf00f410d8067009200f406f80f91af9037e033803d0f8e03bc309803d0092019c099802908b2046c37a8f251e92114408c80df1f0e04f42468214827b18743098029046a4dfc22c8f8307a6428c88d86e5015e195456d83ef0e6104ce0248067007a0dd437a8f251e920aa44e6411b8c260b5c11981e881df019c01e8049155a03bc07ccf270d8a3e2a077c03d00ce0dd437a8f251e9228947be4049807a012410d404d8c4203e2024c049009a18641a380ee81f318641f18031085e101448591fd167617c42dc83152506046c23840ef80ce2f0407786f901f1046e430847281f318641cf8163002a037407c40ef8df200c430c839f007a019c0b18015021a03bc7ea8240809301240b8804c815b08dc6ae404d809202b402641198992393a085c6b11af102b60188619073e00f40338089155a1f6c1a38a170abd013601e804900621864033806b015a086c03380c30c32) (q (ReplayFast.packedGroup 6 0x36da086c6f500fa37c2044c007030203e45398eb3185e022474a410b800e060417182bf05860b14191902b24c607bc2438fbb154a30ba07cc00703021bd43c0878b1f5a1fd407c82e300fa3adc95f8f8c80fb1e0443988491f5a001c0f6930304b201f207cc2c306462d2412440e58daa169206fc129132501c6240883f109e146c43d404d846a483c20c804d06360c6432c865709aa01c206ec45d0b520d3a06dcfff0f723fc2069c01b24c102b620c823508b21ed401b922723c502a630c81c4813b00549e888b28113084c3be92b1107e220c206406b8cbe4b2a033c25708aa00043c08307110a3eb44248679039e3efa024c663032900f6a0686b50e3a255431940098c2e04f4256923d01a1001e004800700ea0122003c009009200f432f861721ea001c03d923d282e019201ec03d00d6019c15381710dee076452d89dd01ca3cda01ec171007a01ac03382a714b602a46bc406b8092002430b803d00ce00c4035846301be01ec3ad9417042a125a03dc2d707fa0afa035c009009248f4a0b861700620c4416b81310116085483d844b030a082c1cf807500d61ac403d80890efa213c52d81730d060272044c917219501ee0048049282e185c018831105ae08540c2820b073e1ac436f8067033a09d49ed87f31f5a092c1918717058501d630b813d247a505c068406b80120124a0b861700620c4416b8215030a082c033839f0d62036c01e837f0e5a0cbc32f90f5021a4ac406e81c119ea0b8c7bd8f6318ce3d1c085879d0c9201d428e945680b300c430c8088801305c401e806700f6002402c80d300d6076202cc03d00ce04ac6bc40098d0e02b4004807b00b200a40b880f925161bdc5868d0681f3008c4c140ad80ce00f403d851700120e8c024866721ea05c405680d386ea296a056c6670e6a07b47bd8f871e46393427f80ad02d60ca419e8de303ba0a3c4cd8cf4815b008c07c8f4680f7016401480090746012433390f502e200f4033861901a601ec056812b04ea064c44b86f71b0635946c486d50a6a1cf42258c8d01df01dc0df40ad80ce00241d180490cce43d401e8d771aea35e40c986d504ea225c356407b80b205c403d801b01ba0024024861900521cd408686190cce0e8c00087a30dee02747c98d0702fa095c03b8383012501ee00480490ed201640148619069e13b401e866702e21cd400d80dd1f023e1c726830904ae1df402d81dd11161c0c03b83830cf501660b8803d00ce01ec02c811301de01ec0b88059015a296a077c0090746012433390f500f605c402c890513061bdc072ca751f1d02b601180151695016600483a30092199c87a803d00ce02b46bb8d7500b22fba056c0090746012433390f5007a019c1418a5b01533dec7c38f2314aa319a03dc171015a02a403d81fc815305c405680090092186401883a30cce43d400d83cf01ca03140738323015240aa072c6f7003603747ac8f8f1bea0dec63c40ad8012012430c83cf0746199c87a803d00ce02b46bb8d7517de35e41228d5c815b00f4033816f0c3200c4056810d01ba33d2056c03d00ce01240b7873500620e8c03b8fbd0062186401e831112560b1405680dd02fa0b246f1409d8dee06a2044d19f21520ee41c8925080eb08940d18f7a80af184c01a8148809b05140aa400980ea00240268459049a015c503806700921d9c22c824d0c261e047d68247029200d405440758012013402b806700921d9c01e82b700d7019c0b1404d80921d9c02b806b02320132035c09d0012187c024876700ae184c01e8067009a00440028003000e00c41ca923d00ea2c3430f877d14b6213c4ee806b08ee022427d83e908121af447b408995be03942b9808881cb367c71485451c6d0136024800900ae184c08d804d018a12b491e8131045e079c126832324c601ee03386f701c9013604e80670012046c30f80490ece184c01e81ed247a0c44a0b8131045e51ac0f3824d035e0ac4329804d054e498c1918711058501ae3ff84311cb6116c714404d8c260e7c026806b037203bc05a807b209104660088172813b012400480570ece012438586130232004452d80670092027419b800502f2065c00890cb05c627740fe80070dee04840d041198092432c175809d282e04c4117861f0c26079c15887110ca502a637b82ce81131bdc991832680af015c024800908b2184c3b3803d049a04645038459049a184c0338149006a0774920407585f6047202bc03d00ae00c400880490ece019c52d81511e45015e02480090ece01d408d80490ece00f4033923d282e04c4117805702ee35a202bc0490ece184c01e806700ae02b40b78a5b04da3e0202bc61303ce01243b3803d00ce015c633808902ce48dca048c5080eb046c3098049007a019c04e90cb066e1c2c17182f5026208bc0f3824d02de24ac8e280a904ea01d46bc8de302d205e2057c52109c100260048619007a019c0b880af02762adc407802302e7296c47f413b815e05c400486190276019c0ec81638dee100a09dc0af001205c430c868713063f142cb412b80ce2b7a057c1710012186401e8067015e35a47b1819b1e2502be0b880090c3200f403381c306ea296c3be80ae8227076400f89f8815f20cc7c08f87244a3c8a02ccd790a4a353a02bc1871889002602c80090092015c82d803d07c9016600480590052) (ReplayFast.packedGroup 6 0x4ae0958ede827b003c734412b889e3bb2085cec51da60fcc77540d985b6055c16140b1836205d2044c14d0eb100e601894290a16063448d4017802e00e40b3800a802f005c01cc0630299005e00b80d9001628b4018861906220b6c316814505f223cc3b7821c802f005c0a6800b00720b0c9e181568073005c17c814c802f036451b8017000e011c06c80450dea0e5c4c28cfe802f005c67e810b0111005e0588039002e001c668862d054900e601c80898732022201ccbdd0026001c66880b10c322f7401c8cf7027a325c0e087851f5e1e743dd81632152082c1598ce702560fbc97482011919058e0038cd117ba18c405882c505be32349a2885109da12fc878820507de1dd4673413d800e170c6684039816201146738017000e18641cd8cd1191a00c4006831109da0b1400d803917ba1924552805b0a3a325c0b68caa80730c441738039225a08849a387d711d9005e058800b008e3344107801706ba26d2085c00702ce334201cc2e7044200e409e912d05be042a058c0b10113022466840b181622a3c67340b199c202c467b808919a2002c2e18603087e325c5ee8545191902c60b1800b19a20f340584163800e33440b1867e82cf088c0a24163a8a6002c16d815782ae0db410e872082ab006c1fa82d482a3008c581414d81b2334c37a8cd08293095c10c40d981b2002c178923d043a05160ab872082831b5412b845b003e28a206cc767011203640a08143198e32046618023008a33144788cce828701140f24141811203646408cd10282331c30493370152326c27688cd008d050604480d91902011466287670c86333a06cc0450112331406c8cc30ffa331c1048767199d03660228089198a0e941218cc7266e4db4276851d01b2332c5628725199904fe30880ff81fe071209ec221219104ee30b8200825f0fd44fa412b83be0e6204cc415013102060408ed282430c6418e81e8815303fc054411d803e3b3a08cc4630a060f0a089c671005600342d49114821b0e94879410b8fbe4f1c0a6912481fb1cd470d40f98dee3b9a07bd1812406467a07ac25103b6148c3f584ed0f4e0a341e540eb88fe521a070c69f07fe142409b80cd82724e0201dc25b0075032e0e88021169902863228c3e81031bdc76d40638c8e018a03ec047008a3a9c75189871cf9018e03e8081000e018c0228228810301f404080a10196001c0238041008a27b4315826881971bdc0038e851d76005c0294081800e01f402280a102fe3a9c13a8045000e3a5c0038045002e39f41148007008a11440238041079a156c097890101020f7c8ef40a1814201f2040c0071d4a011c04a801f08a214bc0708fdd105e17147d6887304be14f42cd813f01023aaa050c007008a028203ec07d016202fe3238007028502c601e8a8300fa00f4003868500c6090c744407d807a2a0c03e40a7906220f403c859309d613a428e84ed01f9027640487eb100901f604e803d000e003c023807700c60e8c1d38229014e191403e40a784522c640238aaf08960e9c00f849f014e47ec34f40a78bfa1c64346409d807a2a0c04e40a18ece08a204ec09d000e0bdc114409d807a001c0078767000e090c257403d807a02260038647008d00f6323803c809f112c1fb904c807b013c01e80071cfa1bdc0038e84809f00f43238017000e08f43b38007045100f601e804f0112029c03b8035093229ca044c03d009e0224053800700c6027403ed3d701ee01dc4a1800703da199431280bf09422abc58c85830afa17f422f84cf029e028413280b112ba08e4001828900fa1ada053c00708c9022601e804f000e018c044823d013b2524506820d089102260038063085602240eb84488113001c0f680eb0139013e03b804f005600d44cb404f802e01dc11d8088807b001c01e8647009e0bdc73c404f8c8e001c00b8767047900f601e804f000e029c2f18948814f003c73c404f807a013a044c00703020222027c017000e013c044ca730479013e00383ad01ea013c2f582a2807b00f4044801114e6029a044c625070a0222055c64f0a721d940d989a7035a4a32044c089002229ca044c02b002e0044003869d011234dc75c91b3234620243c0884f0f4a050475040898022022201ec03d0c4a0e1432380a7800e28ea01ec03d000e189404e924f014e001c0ea80ab019629cc74340cb8dea12ac79940ab800e0f4400e80070c81027600389910892027437a8e8706e23cd204ec0071d0a3ccc5a4820d067501f62828509026e01f409882dd163a0b04947856c80fb0a1437380cd057100f650d8007002e01f43088381001a141c01e82e301561ed4888809c807b189415f93c30c6e00f2055c017000e060431292b1041610ec3b6813681131e0443986f51692498c8c4872f1d6e434474f407d943618943c48089002e001c03e924f014e027427484e7124214741e283ef000e02ac0278781115e1e947a18d670e823d5a027c01d009d02ae00386f506562d2493190f9075a229c401409d9126141c2818a1280fb005c0038181021a005c00381810f0221240e08607013a13b427484e70aca147403e80ab0866112c1e283ef115e29cc74a407d800e1bd403e8eb7117221b204ec007030207b407c810b256212f45398eb3185e027474a40898f12005c50d800d1126141c281813701960222086c10d14e6)))) (q (q (ReplayFast.packedGroup 6 0xa49278089008a3b6c01c8ecd010a2b3c77b861302a202c2042c08300063c0477e85b112dd00e60418e75073e00c404a8efd014e386c059804501323b6c04780cf187a00e445f8321011100e604280cf187a004c0598099011e029c70d80951dfa020c73a8dc30072351c06180e30a6e0c8c9258088810b02cc04c808f012a3bf422a80cf187a004c04240cf8166026404780451db6029c70d89650112120404a8efd08aa0c141b08fcd108a1474442925521a21cbc78240c58242053a053c0a7011e026405940a7814e02ce77880831cea18641cf80031e021be482d8f04814f020c73a81f11a8e186404a8efd00620c4400682c509da013204ac0831cea18641cf80030d623c02041c08300063c04312838515063b32041cefd00e70074981406791e2023a020c9d903e5000e00186471ce9002600e809d089a029c047400380e630f40338edb0052010404780091d9a4a2c04480030cce0e8c87a8ef7003e26ba039c0671db6000c020808f00123b3400c83f500e6022403b80831de21f840998dc30ebe351a041c94106f901ce0338edb00123b341fa80190685019e0018041011e199c1d180091d9a07442f38089079e43d42d8826f1ded01060048ecd008202540398c3d003202cc07580831dfa291c033408380123b340398c3d016603ac0418eda816700242288ecc80e70024766845100e63b6c23f8041006a00a40048ecd086221143d183bd1dee08d422c824d003e024405d806d07de03ca039c0290082002476683a1008a3bc40418fd51dfa386c22789f701ea211412b82df0bc101060048ecd011209ec2418041187a01cc76d80cf1dee020c5188efc810752ac0014073808230f4044848300123b3400f8451253a0c2c4ce8ef680830024766804110823b6a020c08900123b3400c8003008a3bc486e8e1b29560cdc77e925d1f8a351a019c27b00e5002600180091db652ac0048edb01c200cc70d80030736351c0048edb00621864020808f0cce020a020c1031dfa351c0228ef10d4e15cc0598041085e3bdc36a834709c618ac0848c3d02962b6484c80de8167041c04440338736351c0048edb00620e7c7ea808904f600cc1848efc8067000c00494ab1db500260198c3d00621864001839b1a8e002477880a906220eec006808f058a386c27680751dfa013612b845501b500260198c3d0c32000c26b804d1dee002470d80fd011e280c23f808904f608ac44a908d00ea3bf2004c4d7006630f400180b3011e11fc2b981bb108e3ebc3c98dc3001203145008efc816700cc61e804d00060e6c6a383cd0d4e199c17480838106006c50e80d30112112c0774033879a00c430c8003009600cc77880b31c360e6c6a3801523b61e1404787bb0ad206dc30f8ef700b205f432482c509b603a2059c00302a602cc07e808e816700c430c847f0d8e0054058c2011a8d00ce0188619000602a4216808f1a8e11fc39d40039e0a02c404480d51de2011476d800301321864018808f08fe00cc61e82090e76351a019c099011e011476d89651c3607ec195857710961f3c21681611a8d000e06a8ef10162022476680f9011e000c019928b187900ce0228edb1d9a00641fa80450e7e3b6a001cf0501aa3bc476680f9011e0464058808900ee011476d8011000600a40168c3d1a8e0fd408b8e1b0066370c38f927d016640aa08bc117204249f477e856508ee048a07cc0d51de2011476d80f90052210461e40f981aa3bc40228edb0162022478280f91a8e210461e89c91c3615dc55c40f9808a3b6c4208c3d249e386c1958124816309ec78280d51de203e404780b11d9a2a1c08cc32b1c3601e42c987c881f3011476d827b01f23b3430c822b112a518a07cc0450bf63b6a07acd471d9a008c778923f14ed03860b58dc281ab1be478240998132351c48380b10cfa24e40548609103202241328b491c3606446e1833d033205f44cc40b180863bf478280991a8e006c12b80b11c3601e42c987c924c502c604c8d4700361f5204cc7fd04d6142c01789451e0a3bf470d8117187a0c3c070408384ae3bf2021c28b00861984231890700ee1a2c041819f026e026408c407d80fa39a2047c07b0c8e39aa03dcee70dee019476f406f803a0b4c07a402580ca00947354065811e36f403280f90c3200c4216800d1dc60c4403d8d3d09da0b1416d805b154a01bc06a8c3480cb011476880651dc21b3476140659dce184c0228ed1040234f40328ec3023e051427f920f1dc60b1437a89b11dd20eec03740658c26080469e80f900620e040068ee3062201ec27685072112107416282db00ca016c09b806f0b160ccc0584145808a3b4400f8156804b01147688ee7004a23ac77140259dce0514773802502af0e9437a8ee90e4a055a099c4f12651047e099811f186904ce7738e6b186a00640b181331a79058e61a80190402184c0abc7b11dc1051637b8ede811f0514773404d8c32023c02641458dee286c76f40f9828a055c07c8607055a34f40ab83bb00de4c0c0ad8e6a82af007400d8e6b03e234f207cc72d281a3b843b38ee90c6200043db877d10661e2c07c80451da234f43f587771d863b9c4628e6b0062186418883bb001a0b14869806e81f31e2c444877d1dca3b8407c8edf008a3b441b18ec3107607c47718e6b1dce1b5412d891113bd051677486f51dcd) (q (ReplayFast.packedGroup 6 0x146a480f500ee022407c8ecf00023bfc04380c8800300146a480791c3a03d403b8089003600043d18ad70f9e05f412b8309011a025c04d815f0aca020c89c91f30185001607a81031de6009c00280111d9e09ac4838eff04ae00dc21e903e806f142c4dd903f28520f14859851d0b9e39dc2df8ef906d230fa013c1031de603d4013802d80223b3a013c02f120e40fc156850b128a161c35b855708c208fc2224011804e39dc0888e77006e02240738011005200b43be8c3f014e352201bc03701f2352201bc03708b63bfc30b801f005a01b461f83f503821df4000879d10661e8c05083b11b8a13b40738089017a018402f820b024e079c07d824d02f60232036c0a103d6371201bc01f021a0ebc89783ef07ea3be461f80271cee116411a8029049a00043d18091017601b401b81119b8a028604280a0821b43dc4194027804e020a081c08309ae030a050cef30142164c16384e902ba13b45628efe8143387477980451dba040c1d3811d0efa20cc1d286cd021a3be40a3861f1e0605744778eff029a1f2c03b8c3f0142015a086c0451dba184c3d88ef881bb00ac06e40fd8c2603f2084c007011d041e00a811081bf037c1a38edc81bf00a406f80891406387404180c3085a00340d58d48820b095c17e40fd860600d40b240f9803e1e2c3be8809107e20cc5398e7701f20fbc1fa83f3187e3be422c80fd049a475478140fd846a184c30e85470caa1b941e940f9803e04cc1d88a451de503d676e804501e5037e07980c5818a037c6a440c58a520312059c043011e011476e861512de02cc23f8f0281670214779804310fa023a057c07702023bfc01880e71b8a0f3488b8aaf061a13b478183ef01ea10442628ef90886159414e80f9015e13b401880e71b8a069c61f94210a1638746a4840b02fa02ca07cc6d50062186442a885710e221cc7948639235619dc37d808281eb445c186855907de00c40738dc501ea21547d7877507ae3bcc28e813909d503d603b911709da00c40738dc501ea159449880af815e3bca07ac44306b618d4079c0851de503c613d847f0fc6477c1d48a1c81df023c076c0ed0105009e00f80271dfe03b404786610dee1df477983631df2183c08640ed8dee090c779402788b6096c3f68d49025a009c61f40e9800e191c00740c984a63c0a062c0c3010502d61df8083002219ac076937b1b72298416f904f24ba0b8c1b383230f1221dc4b088030dea1efc767879f081e24f470689d301e242040988137024e08b4a0d943103c6022485180c9098a02d2061c6f70dea3bca025c083009649fc02e404b885a34ec276804b18660f846dd807d810612545528e69058a00c4188404b92ca012c662405d8dea3b72025c8f50a0e10b469d85bf25be044c2ed8ed7003614dc047403f802a13b4279805309fe3b0488b844b23d2466c00087bb11121e6c01f8851049a1c0433d403f89e6014c27f84ed009600fc318805d1d823b4c878911709960b6202ec4ed002a1df442780010f461e6c8f487bb01ae012c0818045247e3bb401890f1222e214430c8105283a10042258469049a023c09b843101860e2423b8e1301120eac02e4053873a0114734403f89fe13cc06b8829007e014c03e403f89e613b406b803f008a48fc4858eea807f13f427b84ff09da0054000879b23d21eec38080150252012c0818ec11dae3b5401890f1222e214420e84690d321a442ff83ef026e031402f85c1038e2652005c03f001500e637b803881c70e84a4940e18c8e08f2068c0070109013e23f808e8047011469d80230c320e7c16d937b01c23504071804f1a861bd46a480ff20b6023c6a2808b88aa0522027c131008a34ec30c804312de034412e808b011e35145f3860b08fe013a071c023282e1bd46a440e1a6f6035417a836d0585035601883810c3e186416d800d0262141c11781e705624e9c46a4047811214a4215804714363432023c089008e040c06a941706ae0eec0da8d1103321d9c01c8089090210ac02282951a8a29bc0fc87030df6140c51f943914d9035623d8d4503920eec688404790761854070804701a9038641d80890d4e03841dd85e91a22072468640e18112037e24080de81ab25bc6a240478072035404780a9008e094449340d58112120406a86190a5a011a06ac3a520b6035206fc01b10f9035601c80d50fd610b46a280db119e003a06dc3bb1c3210b40ad8d4481ab10b48d98d44819f018c04740c381863bac69f91b301a62204126808313ce3b140c2919f04160b1402d84ed21e20fbc37e863c818736fc69f817d0036030c61b84e50166034c162824d019e0e748cf923e819f0b4c04140c39a7e030c1ce825101a5030e22c824d01a502ce094927b23d102c616284e51a7d029e419881b0105026637a8082808719f402140958696002a042c6f70107008c77880d500061d9c780402380723b3404280231a8e020c73a80950401021604a80031e02026477b82ab1e0a021470d80451db600e476680831cea1df43ea8833049a116461e83f512de0d6477e91991f4d02660228edb00721ec47664095808a3b6c01c8ecd010639d430986cd1ded021601c8ecd010602540428c3d0032026458185b08133011476d80391d9a02540428c3d07ea00640018f010efa20cc8cc896f1df90256001808f1f4e0692042c0831cea) (ReplayFast.packedGroup 6 0x2c769400d87320212002d05b01e5000e031800b010600b43b3800300220b0c15f80050c460032002c0110006187c01290cb000a184412740058bd2008c00280e9011e000c027801d001e184c100845900ae093400b801501e20082007c023000a03a4047800f089a008200ec023000a03a4047801d0041009603180268047018c04186f50046000c000813f0029008e013801105860c8c002893926da005c28e87528023018c00580990022002c000871926d90046031800b011e008c010800b011e0014008844d001d008e031800b00061844011800101fe023c041842d000a0044007800b04a2032c434800b000a004400780cb009e35140208d428047002c04c40118006184c008803102360c4417a80d48023002c0088007000601ec3098201009e00540108451003a08d422c8029049a0c2c044803500ae01a408a80368043001400a847f008d007600a8005009e1144075802518710056002804f1df6009476540118006184c003800b0c3e15a4013400580160012006c09505ae080a002c045000a018c76c40098d5228a2002c0630106018c02285e91b76013c76b800304ae00147348613016e34ec00d8a1d002e015c619803f158a01f40214005809e01140318ed704ae0014021844d002a033c18b84ed266e0172002c04f008a018c76b801d03160b8c308893f009634ec70782d3020e01bc0158c328007013c02280090022018c01080310c320e6c188800d058a13b40058ed91dae000c69d86f5000a0eec0548e0f009a033a010c0090022002c323803c8023002c0318009009e01140218ed51db23b5c36a801504de095c0a08679002e13b4444888b09d20cc43c780cf009243e42c98e0e8013002c01d802100c60024027805300221bd4000804908fe011c018861903e2003418883bb09da0b14011805f00b6385a02fc1f10062186418886730045011e0278ec9016a21f201dc02100c600240298011011209ec24286f5000200ec0238ec7016a42343be8896808f1bd4000828f009e011401886190152003414a850701ee0c4455a80b90df62aca01dc04f1d9202a41dd85e90212385c0e48dc08043003c128801100c6011c0478009009e014c00780211d92249c1048d42804300440318047011e11fc0278053001e1bd400083bb03ea0d5c01d80d70042276493a843500be0b4c446405f809e0c8c160941f05c20e4c1aa83530dda0564131403b80120044031800f00763b1c1048d40808f0024008805300c6011c2158060808f003c044827b0dea0004023936d04a214748ea91512935011e044804f011e01c43c78a4f1d92243c023405380c6020a008c0090022002c0318eca8023004403180518016020a008c04f0dea018c0058efb1e060044039800e8023186406d40098016018c0128011009e014c77a800907e6013c0128efb003e014404f806480130094031801100a600240074053809e018c70b40258022007c22d802504ae017c37a8053076628a441786d90dae1e947d6922301263efc4b091d5067e1aa413c832d071e1ecc40b405f80c6095c012845b0022007c37a8053076628a441787a51f5a488c0498fbf12c20a6c19f835f065a205440686a104fe13048ea809b253e060a029c25708b6007c38084f909fe0c94435888911161e9c3c7809312c20cfc1af87970311009622d8011003e095c562802501261e9c444886b0b5620247df896106be0d0409a80c10ea9009600f8025154221aa012c025153a0e1c46186a10f2a116c383801f07e20fcc029925f2445014e80b82571f7e0a6c063878b23aa22249dd8678804b007c3978a228023002c008805300c6000400f8ac5160613b499b80248023014c0318001003e013c7c487b1013a3bd473886130c3e00442b4806680a7002c195806300a62584400888510d61d1404140538656018c00f804f0f621f545028ef5049a39c422c80b7187205546a1404f809e018c013800b91b20be433f80d90015013e02f804f0c2a1b7c21680450c4a038201ec3a7008a135c01e805280bf028c027c3a500d62cd4035865f074a4a6c09d804f000e017c0368565157101b638a84ea80bf1cb404780490285013e035804f074a2cd2027c7e500d6001c0368ecb008a3b0430b872d1d8e01d443b807700be013a03bc007008a3b04618933504021dc2036c06b0cbe185c1ac406b80c6191c1cc80450ece04f2030c6f50091017e21580490002022403f936c8093023c49c8000808701140318ec0806f155c346402f815a0d32016c6f50001009e04c8000802b116c76b401180d63bd40248efa80030014767800101dd001600286471ced00160028001011e186406f4005800a37140798001011e30fc0768ecf0022352400a80b31dfe4c0c73b80310c320c44336800c802303cc000808f008a3b7461f80ed1d9e020c1cd893f1cee085c77c400581e6000404780451dba03b476780c501120e9400288bf005e02aa002c001011e03cc0228edd01da3b3c0628089053202aa000c0f5005a004461f800108c63bfc22580051a92095c069917b1c3a022404280a51de5004600084631dfe11740028d4900361e2c04287eb1de6020c4628e770c321a7c06e85030199000600080111dfe00dc73b80051a92009c041403781ea02bc0df830d011219941f78f0304ae1f8a013c25b124d004602180f28003))) (q (ReplayFast.packedGroup 4 0x186400b83cf0003005400040178006002400680070016003c00b81a701120064080808704a600e47774019801a002400b81a7005e001c0058089001e1864149800d000e0024005803900060034003800b1dda3bac0828eee800b001477740178012003430c8293001a002430c82010006003400380090016020c00b80310c32030c01c81b70bca3bb41848d3e802b00340058014802f000c004800b001a00c40738007002e00e46df401780060024005800d00621864003808304020c441628039018630dc69f873509ca384a004c00b00120034001800715a90026006801701a2000c00380f300320024a55813b00ea003c69f923f025e30da004c003000e023c0958003000e3bb4041801f001220ac4428fb30e024342004c003000e3bb412b801f100221147df896108620c8c92e8767247e002477740198006001c079866707460064014928b0112007c03a90f51dda3bac22d826f1dde043c08591ec8033000c0038c37003203cc333801d1dda095c22d812d001e043c02a8eef1dd60fec072401d8006001c07987351c2648f433383a30c2e04eca538d3f031e48fc28b817d01c643d4351810b13fd005e0068015800e0262006c00300c600341ce4011800e00e2007c003017e000c00783990101003e007800700a1003e00386f70006) (q (ReplayFast.packedGroup 3 0x14777800101fa30dc0098015021200c430c8033011210bc112800e800b0024005800d000e0e7c30c80188003000c00680070012002c00b8eed0002003c7758015021218641cf808301161bd40024017801a002430c820100060034003800b1a7e006c001800d000e00240058001001e005408480310c320e7c35882251ddd0006004800b001a001c00b837f0001005e00680070012002c30c839f002e006682d8000802f000c00680070012002c7768eeb002a042477786d5002e48745589305090621fa00bc003001a001c004800b0c320d1c61b80310112074c7098059040205ac0588dbe802b0024005800d000e) (ReplayFast.packedGroup 0 0x191c000800d0012002c00840018006003400380090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40228 : (runProg 6 (evenMask 217) (s40228,get4 s40228 0) p40228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h85 h89 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have u59 := (R u123 Z2999 123)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s40228 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3517,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z983 u81 81),Z5152,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z6770,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z7404,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u6 Z260 6),Z3799,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1180,Z5317,Z1180,Z1180⟩,⟨Z1990,Z7040,Z1990,Z1990⟩,⟨Z2768,Z7526,Z2768,Z2768⟩⟩,⟨⟨(R Z510 u73 73),Z4769,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1419 32),Z6106,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z7163,Z2159,Z2159⟩,⟨(R u57 Z2952 57),(R Z7627 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z678,Z4961,Z678,Z678⟩,⟨(R u32 Z1631 32),Z6418,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2328,Z7279,Z2328,Z2328⟩,⟨Z3321,Z7823,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z5210,Z1018,Z1018⟩,⟨Z1866,Z6797,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7445,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3830,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5476,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z7074,Z2019,Z2019⟩,⟨Z2784,Z7545,Z2784,Z2784⟩⟩,⟨⟨(R Z561 u73 73),Z4801,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),Z6182,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,(R Z7199 u122 122),Z2204,Z2204⟩,⟨(R Z3075 u59 59),Z7749,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6578,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2348,(R Z7304 u122 122),Z2348,Z2348⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,Z5242,Z1040,Z1040⟩,⟨Z1918,Z6839,Z1918,Z1918⟩,⟨Z2661,Z7463,Z2661,Z2661⟩⟩,⟨⟨(R u6 Z357 6),Z3876,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5738,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z7094,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2822 127),Z7588,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z593,Z4840,Z593,Z593⟩,⟨(R u32 Z1523 32),Z6266,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,Z7221,Z2237,Z2237⟩,⟨(R Z3156 u121 121),(R Z7773 u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5092,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,(R Z6643 u122 122),Z1756,Z1756⟩,⟨Z2401,Z7327,Z2401,Z2401⟩,Z3427⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3724,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5272,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1955,Z6862,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7483 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z4743,Z478,Z478⟩,⟨(R Z1359 u122 122),Z5958,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7134 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2867,Z7606,Z2867,Z2867⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4910,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z6334,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z7260,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7798,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z923,Z5127,Z923,Z923⟩,⟨Z1808,Z6748,Z1808,Z1808⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7378,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5167,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,Z6780,Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z7408 u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u6 Z265 6),Z3816,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨Z1194,Z5368,Z1194,Z1194⟩,⟨Z2002,Z7047,Z2002,Z2002⟩,⟨Z2772,Z7531,Z2772,Z2772⟩⟩,⟨⟨Z522,Z4775,Z522,Z522⟩,⟨(R u32 Z1430 32),Z6130,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2169,(R Z7171 u122 122),Z2169,Z2169⟩,⟨Z2959,Z7734,Z2959,Z2959⟩⟩,⟨⟨Z694,Z4992,Z694,Z694⟩,⟨(R u32 Z1642 32),Z6434,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,(R Z7284 u122 122),Z2333,Z2333⟩,⟨Z3325,Z7829,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,Z5218,Z1024,Z1024⟩,⟨Z1870,Z6801,Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z7449,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨(R u96 Z1235 96),Z5523,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z7078,Z2024,Z2024⟩,⟨Z2797,(R Z7549 u122 122),Z2797,Z2797⟩⟩,⟨⟨Z567,Z4805,Z567,Z567⟩,⟨Z1482,Z6206,Z1482,Z1482⟩,⟨Z2219,Z7206,Z2219,Z2219⟩,⟨(R u123 Z3087 123),Z7754,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z748,Z5066,Z748,Z748⟩,⟨Z1725,Z6598,Z1725,Z1725⟩,⟨(R u48 Z2352 48),Z7311,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3384⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5258,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,Z6844,Z1923,Z1923⟩,⟨Z2671,Z7468,Z2671,Z2671⟩⟩,⟨⟨Z385,Z3881,Z385,Z385⟩,⟨Z1322,Z5753,Z1322,Z1322⟩,⟨(R u112 Z2065 112),Z7100,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z2830 127),Z7592,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z612,Z4859,Z612,Z612⟩,⟨(R u32 Z1535 32),(R Z6282 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z7226,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,(R Z7779 u122 122),Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5096,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1762,(R Z6678 u122 122),Z1762,Z1762⟩,⟨(R u48 Z2406 48),Z7355,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3437⟩⟩,⟨⟨⟨Z188,Z3741,Z188,Z188⟩,⟨(R (R Z1146 u70 70) u85 85),Z5287,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1967,(R Z6866 u122 122),Z1967,Z1967⟩,⟨(R Z2731 u85 85),Z7492,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R Z484 u9 9),Z4751,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1389 89),Z5974,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7144,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2879,Z7611,Z2879,Z2879⟩⟩,⟨⟨Z654,Z4916,Z654,Z654⟩,⟨(R u96 Z1600 96),Z6362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2305,Z7265,Z2305,Z2305⟩,⟨(R u127 (R u123 Z3249 123) 127),Z7803,(R u127 (R u123 Z3249 123) 127),(R u127 (R u123 Z3249 123) 127)⟩⟩,⟨⟨(R Z933 u81 81),Z5138,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,Z6754,Z1814,Z1814⟩,⟨(R u48 Z2462 48),Z7383,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z997,Z5184,Z997,Z997⟩,⟨Z1856,Z6786,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7415,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3821,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R Z1198 u85 85),Z5422,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2009,Z7054,Z2009,Z2009⟩,⟨Z2776,Z7535,Z2776,Z2776⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4780,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z6146,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2183 u122 122),Z7189,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 (R u123 Z3032 123) 127),Z7740,(R u127 (R u123 Z3032 123) 127),(R u127 (R u123 Z3032 123) 127)⟩⟩,⟨⟨(R Z719 u70 70),Z5031,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1648 96),Z6542,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,(R Z7291 u122 122),Z2338,Z2338⟩,⟨Z3331,(R Z7841 u122 122),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,Z5225,Z1029,Z1029⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6808,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2628,Z7454,Z2628,Z2628⟩⟩,⟨⟨Z348,Z3862,Z348,Z348⟩,⟨(R u96 Z1242 96),Z5561,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z7085,Z2028,Z2028⟩,⟨(R (R Z2811 u53 53) u63 63),(R Z7554 u122 122),(R (R Z2811 u53 53) u63 63),(R (R Z2811 u53 53) u63 63)⟩⟩,⟨⟨Z574,Z4811,Z574,Z574⟩,⟨(R u89 Z1499 89),(R Z6222 u122 122),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u123 Z2227 123),Z7210,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3115,Z7759,Z3115,Z3115⟩⟩,⟨⟨Z766,Z5070,Z766,Z766⟩,⟨(R (R Z1736 u33 33) u50 50),Z6614,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z7315,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3395⟩⟩,⟨⟨⟨Z156,Z3680,Z156,Z156⟩,⟨(R u21 (R u6 Z1101 6) 21),Z5262,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u6 Z1931 6),Z6849,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨Z2675,Z7473,Z2675,Z2675⟩⟩,⟨⟨(R Z401 u70 70),Z4212,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1326,Z5823,Z1326,Z1326⟩,⟨(R u112 Z2073 112),(R Z7104 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2836,Z7597,Z2836,Z2836⟩⟩,⟨⟨Z617,Z4870,Z617,Z617⟩,⟨(R u96 Z1549 96),Z6310,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z7251,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3176,Z7786,Z3176,Z3176⟩⟩,⟨⟨Z883,Z5103,Z883,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z6734,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2429 112),Z7362,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3447⟩⟩,⟨⟨⟨Z192,Z3760,Z192,Z192⟩,⟨(R u21 Z1159 21),Z5293,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1974 u70 70),(R Z6871 u122 122),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2750,Z7496,Z2750,Z2750⟩⟩,⟨⟨Z502,Z4757,Z502,Z502⟩,⟨(R u89 Z1397 89),Z5998,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,Z7152,Z2145,Z2145⟩,⟨(R Z2891 u128 128),(R Z7615 u122 122),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z665 u73 73),Z4929,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1604 96),Z6378,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,(R Z7269 u122 122),Z2312,Z2312⟩,⟨(R (R u127 Z3261 127) u128 128),Z7811,(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5142,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1819,Z6758,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R Z7389 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1014,Z5197,Z1014,Z1014⟩,⟨Z1860,(R Z6790 u122 122),Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z7419,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3826,Z309,Z309⟩,⟨(R u32 Z1206 32),Z5459,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,Z7068,Z2015,Z2015⟩,⟨Z2780,Z7540,Z2780,Z2780⟩⟩,⟨⟨Z556,Z4789,Z556,Z556⟩,⟨(R u96 Z1451 96),Z6166,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2187 u122 122),Z7195,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u123 Z3044 123) 127),Z7744,(R u127 (R u123 Z3044 123) 127),(R u127 (R u123 Z3044 123) 127)⟩⟩,⟨⟨Z735,Z5058,Z735,Z735⟩,⟨(R u96 Z1653 96),(R Z6558 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2342,Z7299,Z2342,Z2342⟩,⟨Z3339,(R Z7850 u122 122),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z5231,Z1036,Z1036⟩,⟨Z1901,Z6813,Z1901,Z1901⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7458 u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z352,Z3868,Z352,Z352⟩,⟨Z1250,Z5666,Z1250,Z1250⟩,⟨(R u48 Z2038 48),Z7089,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2817,Z7560,Z2817,Z2817⟩⟩,⟨⟨Z586,Z4818,Z586,Z586⟩,⟨(R Z1516 u85 85),Z6242,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u123 Z2231 123),Z7217,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u127 Z3145 127),Z7765,(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z773,Z5084,Z773,Z773⟩,⟨Z1752,Z6634,Z1752,Z1752⟩,⟨(R u112 Z2385 112),Z7322,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3415⟩⟩,⟨⟨⟨Z160,Z3703,Z160,Z160⟩,⟨(R u6 Z1107 6),Z5266,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u6 Z1942 6),Z6856,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2679,Z7478,Z2679,Z2679⟩⟩,⟨⟨Z470,Z4735,Z470,Z470⟩,⟨(R u89 Z1336 89),Z5915,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2084,Z7130,Z2084,Z2084⟩,⟨Z2844,Z7601,Z2844,Z2844⟩⟩,⟨⟨Z628,Z4889,Z628,Z628⟩,⟨(R u96 Z1559 96),Z6322,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z7256,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,(R Z7791 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5108,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6741,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7369,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1163 21),Z5304,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1978,(R Z6878 u122 122),Z1978,Z1978⟩,⟨(R (R Z2757 u50 50) u53 53),Z7522,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z506 u73 73),Z4762,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6014,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2153,Z7157,Z2153,Z2153⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7622,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4939,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6390 u122 122),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2318,Z7274,Z2318,Z2318⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5146,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1832,Z6763,Z1832,Z1832⟩,⟨(R u112 Z2478 112),Z7398,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),Z5157,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z6771,Z1846,Z1846⟩,⟨(R (R u112 Z2487 112) u128 128),Z7405,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨(R u6 Z261 6),Z3800,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1181,Z5318,Z1181,Z1181⟩,⟨Z1993,Z7043,Z1993,Z1993⟩,⟨Z2769,Z7527,Z2769,Z2769⟩⟩,⟨⟨Z512,Z4770,Z512,Z512⟩,⟨(R u32 Z1424 32),Z6110,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,(R Z7164 u122 122),Z2164,Z2164⟩,⟨(R u57 Z2953 57),Z7629,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4969,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1633 32),Z6422,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,(R Z7280 u122 122),Z2329,Z2329⟩,⟨Z3322,(R Z7824 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z5211,Z1019,Z1019⟩,⟨Z1867,Z6798,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z7446,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3831,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5479,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2020,Z7075,Z2020,Z2020⟩,⟨Z2785,Z7546,Z2785,Z2785⟩⟩,⟨⟨(R Z562 u73 73),Z4802,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1466,Z6194,Z1466,Z1466⟩,⟨(R Z2212 u59 59),Z7201,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3077 u59 59),Z7750,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z740,Z5063,Z740,Z740⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2349 48),Z7306,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3658,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨Z1919,Z6840,Z1919,Z1919⟩,⟨Z2664,Z7464,Z2664,Z2664⟩⟩,⟨⟨(R u6 Z365 6),Z3877,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5743,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z7097,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 Z2827 127),Z7589,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z595,Z4843,Z595,Z595⟩,⟨(R u32 Z1530 32),Z6270,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z7222,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z7775,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5093,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,Z6658,Z1759,Z1759⟩,⟨(R u48 Z2402 48),(R Z7329 u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3433⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3733,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1143 u85 85),Z5277,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1956,Z6863,Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z7485,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z480 u9 9),Z4744,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1360,Z5962,Z1360,Z1360⟩,⟨Z2110,Z7136,Z2110,Z2110⟩,⟨Z2872,Z7607,Z2872,Z2872⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4912,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6338 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z7261,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3208 u128 128),Z7799,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z930 u81 81),Z5131,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1810,Z6749,Z1810,Z1810⟩,⟨(R u48 Z2456 48),Z7379,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z5173,Z989,Z989⟩,⟨Z1852,Z6783,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z7410,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u6 Z267 6),Z3817,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R Z1195 u85 85),Z5412,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2004,Z7049,Z2004,Z2004⟩,⟨Z2773,Z7532,Z2773,Z2773⟩⟩,⟨⟨Z531,Z4776,Z531,Z531⟩,⟨(R u32 Z1431 32),Z6134,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,Z7173,Z2171,Z2171⟩,⟨Z2965,Z7736,Z2965,Z2965⟩⟩,⟨⟨Z703,Z5007,Z703,Z703⟩,⟨(R u96 Z1644 96),Z6446,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z7286,Z2334,Z2334⟩,⟨Z3326,(R Z7831 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5220,Z1025,Z1025⟩,⟨Z1871,Z6802,Z1871,Z1871⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7450 u122 122),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z341,Z3859,Z341,Z341⟩,⟨(R u96 Z1236 96),Z5524,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z7079 u122 122),Z2025,Z2025⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),Z7551,(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z568,Z4806,Z568,Z568⟩,⟨(R u21 Z1486 21),Z6210,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u123 Z2223 123),Z7207,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7755,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z749,Z5067,Z749,Z749⟩,⟨(R (R Z1733 u33 33) u50 50),Z6602,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z7312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3385⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5259,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1924,(R Z6845 u122 122),Z1924,Z1924⟩,⟨Z2672,Z7469,Z2672,Z2672⟩⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,⟨Z1323,Z5757,Z1323,Z1323⟩,⟨(R u112 Z2067 112),Z7101,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 Z2831 127),Z7593,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z613,Z4860,Z613,Z613⟩,⟨(R u96 Z1546 96),Z6290,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z7248,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3166,Z7781,Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5097,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1763,Z6686,Z1763,Z1763⟩,⟨(R u48 Z2408 48),Z7356,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3439⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,⟨(R Z1147 u70 70),Z5288,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1971,Z6868,Z1971,Z1971⟩,⟨Z2734,Z7493,Z2734,Z2734⟩⟩,⟨⟨Z496,Z4753,Z496,Z496⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5978,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7145,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2887 u128 128),Z7612,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z658,Z4923,Z658,Z658⟩,⟨(R u96 Z1601 96),Z6366,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2308,Z7266,Z2308,Z2308⟩,⟨(R u127 (R u123 Z3250 123) 127),(R Z7805 u122 122),(R u127 (R u123 Z3250 123) 127),(R u127 (R u123 Z3250 123) 127)⟩⟩,⟨⟨(R Z934 u81 81),Z5139,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,Z6755,Z1815,Z1815⟩,⟨(R u48 Z2468 48),Z7384,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,Z5185,Z999,Z999⟩,⟨Z1857,Z6787,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z7416,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3823,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1199,Z5427,Z1199,Z1199⟩,⟨Z2010,Z7061,Z2010,Z2010⟩,⟨Z2777,(R Z7536 u122 122),Z2777,Z2777⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4782,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z6150,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z7192,Z2184,Z2184⟩,⟨(R u123 Z3035 123),Z7741,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z721 u70 70),Z5047,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1649 96),Z6546,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,Z7293,Z2339,Z2339⟩,⟨Z3333,(R Z7843 u122 122),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3641,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1030,Z5227,Z1030,Z1030⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6809,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2645,Z7455,Z2645,Z2645⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨(R u96 Z1244 96),Z5563,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,Z7086,Z2029,Z2029⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),Z7556,(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z579,Z4814,Z579,Z579⟩,⟨(R u89 Z1504 89),Z6230,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2228,Z7211,Z2228,Z2228⟩,⟨(R u57 Z3124 57),(R Z7760 u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z768,Z5071,Z768,Z768⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6618 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z7316,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3397⟩⟩,⟨⟨⟨Z157,Z3684,Z157,Z157⟩,⟨(R u21 Z1102 21),Z5263,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u6 Z1933 6),Z6852,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨Z2676,Z7474,Z2676,Z2676⟩⟩,⟨⟨(R Z403 u70 70),Z4392,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1327,Z5875,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z7106,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z7598,Z2840,Z2840⟩⟩,⟨⟨Z618,Z4874,Z618,Z618⟩,⟨(R u96 Z1556 96),Z6314,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z7252,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3180,Z7787,Z3180,Z3180⟩⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R (R Z1787 u3 3) u33 33),Z6735,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7365,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3449⟩⟩,⟨⟨⟨Z193,Z3761,Z193,Z193⟩,⟨(R u21 Z1160 21),Z5296,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1975 u70 70),Z6873,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2754,Z7497,Z2754,Z2754⟩⟩,⟨⟨Z503,Z4758,Z503,Z503⟩,⟨(R u89 Z1398 89),Z6002,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2146,Z7153,Z2146,Z2146⟩,⟨(R Z2892 u128 128),Z7617,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z666 u73 73),Z4932,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6382,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2313,Z7271,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7812 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5143,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1821,Z6759,Z1821,Z1821⟩,⟨(R u112 Z2474 112),Z7391,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1015,Z5200,Z1015,Z1015⟩,⟨Z1863,Z6792,Z1863,Z1863⟩,⟨(R Z2574 u122 122),(R Z7420 u122 122),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z310,Z3827,Z310,Z310⟩,⟨(R u32 Z1209 32),Z5464,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z7069,Z2016,Z2016⟩,⟨Z2781,Z7541,Z2781,Z2781⟩⟩,⟨⟨Z557,Z4791,Z557,Z557⟩,⟨(R u96 Z1452 96),Z6170,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2188 u122 122),Z7196,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u123 Z3045 123),(R Z7745 u122 122),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z736,Z5059,Z736,Z736⟩,⟨(R u96 Z1655 96),Z6566,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2343,Z7300,Z2343,Z2343⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,Z5233,Z1037,Z1037⟩,⟨Z1905,Z6814,Z1905,Z1905⟩,⟨(R (R Z2651 u50 50) u51 51),Z7460,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨(R u89 Z1281 89),Z5712,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2039 48),Z7090,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2819,(R Z7561 u122 122),Z2819,Z2819⟩⟩,⟨⟨Z588,Z4821,Z588,Z588⟩,⟨(R u32 Z1520 32),Z6254,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2232 123),Z7218,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u127 Z3146 127),(R Z7767 u122 122),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z774,Z5088,Z774,Z774⟩,⟨Z1753,Z6638,Z1753,Z1753⟩,⟨(R u112 Z2386 112),Z7323,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨(R u6 Z1114 6),Z5268,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u6 Z1943 6),Z6857,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2680,Z7479,Z2680,Z2680⟩⟩,⟨⟨Z471,Z4736,Z471,Z471⟩,⟨(R u89 Z1338 89),Z5919,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u57 Z2086 57),Z7131,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,(R Z7602 u122 122),Z2864,Z2864⟩⟩,⟨⟨Z634,Z4904,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6323,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z7257,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,Z7793,Z3192,Z3192⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5110,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1796,Z6742,Z1796,Z1796⟩,⟨(R u112 Z2434 112),(R Z7374 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3793,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u21 Z1164 21),Z5305,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1981,Z6880,Z1981,Z1981⟩,⟨(R (R Z2759 u50 50) u53 53),Z7523,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z507 u73 73),Z4763,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z6018 u122 122),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2154,Z7159,Z2154,Z2154⟩,⟨(R u57 Z2947 57),Z7623,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4948,Z671,Z671⟩,⟨(R u32 Z1627 32),Z6398,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2319,(R Z7275 u122 122),Z2319,Z2319⟩,⟨Z3318,Z7819,Z3318,Z3318⟩⟩,⟨⟨Z967,Z5148,Z967,Z967⟩,⟨Z1834,Z6764,Z1834,Z1834⟩,⟨(R u112 Z2480 112),Z7401,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u81 81),Z5158,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1847,Z6772,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z7406,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u6 Z262 6),Z3810,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1184,Z5330,Z1184,Z1184⟩,⟨Z1996,Z7044,Z1996,Z1996⟩,⟨Z2770,(R Z7528 u122 122),Z2770,Z2770⟩⟩,⟨⟨Z518,Z4773,Z518,Z518⟩,⟨(R u32 Z1425 32),Z6114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2166,Z7166,Z2166,Z2166⟩,⟨(R u57 Z2956 57),(R Z7631 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4971,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u32 Z1636 32),Z6426,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2330,Z7282,Z2330,Z2330⟩,⟨Z3323,Z7826,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,Z5213,Z1021,Z1021⟩,⟨Z1868,Z6799,Z1868,Z1868⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7447,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3832,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5494,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z7076,Z2021,Z2021⟩,⟨Z2786,Z7547,Z2786,Z2786⟩⟩,⟨⟨(R Z564 u73 73),Z4803,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u21 Z1474 21),Z6198,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2217,Z7202,Z2217,Z2217⟩,⟨Z3078,(R Z7751 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z741,Z5064,Z741,Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2350 48),Z7307,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1044 21),Z5248,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1920,Z6841,Z1920,Z1920⟩,⟨Z2668,(R Z7465 u122 122),Z2668,Z2668⟩⟩,⟨⟨Z372,Z3878,Z372,Z372⟩,⟨Z1307,Z5744,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z7098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 Z2828 127),Z7590,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z600,Z4844,Z600,Z600⟩,⟨(R u32 Z1532 32),Z6274,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z7223,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,Z7777,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5094,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1760,(R Z6662 u122 122),Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z7331,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3434⟩⟩,⟨⟨⟨Z176,Z3735,Z176,Z176⟩,⟨(R (R Z1144 u70 70) u85 85),Z5280,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1958,Z6864,Z1958,Z1958⟩,⟨(R u113 Z2719 113),(R Z7487 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z481 u9 9),Z4745,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5966,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R Z2130 u121 121),Z7137,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2873,Z7608,Z2873,Z2873⟩⟩,⟨⟨Z652,Z4914,Z652,Z652⟩,⟨(R u32 Z1580 32),Z6346,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2295,(R Z7262 u122 122),Z2295,Z2295⟩,⟨(R (R Z3210 u122 122) u128 128),(R Z7800 u122 122),(R (R Z3210 u122 122) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨(R Z931 u81 81),Z5132,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,Z6750,Z1812,Z1812⟩,⟨(R u48 Z2457 48),(R Z7380 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z5178,Z992,Z992⟩,⟨Z1853,Z6784,Z1853,Z1853⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7413,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3818,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R Z1196 u85 85),Z5413,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2006,(R Z7050 u122 122),Z2006,Z2006⟩,⟨Z2774,Z7533,Z2774,Z2774⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4778,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z6138,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,Z7175,Z2177,Z2177⟩,⟨(R u127 (R u123 Z3030 123) 127),Z7737,(R u127 (R u123 Z3030 123) 127),(R u127 (R u123 Z3030 123) 127)⟩⟩,⟨⟨Z704,Z5012,Z704,Z704⟩,⟨(R u96 Z1645 96),Z6534,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2335,(R Z7287 u122 122),Z2335,Z2335⟩,⟨Z3327,(R Z7834 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5223,Z1027,Z1027⟩,⟨Z1873,(R Z6803 u122 122),Z1873,Z1873⟩,⟨(R u123 (R u113 Z2616 113) 123),Z7452,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z344,Z3860,Z344,Z344⟩,⟨(R u96 Z1238 96),Z5537,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,Z7081,Z2026,Z2026⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),Z7552,(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z569,Z4807,Z569,Z569⟩,⟨(R Z1489 u25 25),Z6214,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2224,Z7208,Z2224,Z2224⟩,⟨Z3105,(R Z7756 u122 122),Z3105,Z3105⟩⟩,⟨⟨Z761,Z5068,Z761,Z761⟩,⟨(R Z1734 u33 33),Z6606,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2362 48),Z7313,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3388⟩⟩,⟨⟨⟨Z152,Z3668,Z152,Z152⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨(R u6 Z1928 6),Z6847,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨Z2673,Z7470,Z2673,Z2673⟩⟩,⟨⟨Z389,Z4148,Z389,Z389⟩,⟨Z1324,Z5759,Z1324,Z1324⟩,⟨(R u112 Z2070 112),Z7102,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2832,(R Z7594 u122 122),Z2832,Z2832⟩⟩,⟨⟨Z614,Z4868,Z614,Z614⟩,⟨(R u96 Z1547 96),Z6294,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z7249,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3167,Z7782,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5098,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R Z6690 u122 122),Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R Z7359 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3445⟩⟩,⟨⟨⟨Z190,Z3758,Z190,Z190⟩,⟨Z1148,Z5289,Z1148,Z1148⟩,⟨(R Z1972 u70 70),Z6869,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2748,Z7494,Z2748,Z2748⟩⟩,⟨⟨Z499,Z4754,Z499,Z499⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨Z2136,(R Z7149 u122 122),Z2136,Z2136⟩,⟨(R Z2888 u128 128),Z7613,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6370,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2310,Z7267,Z2310,Z2310⟩,⟨(R u127 (R u123 Z3254 123) 127),Z7807,(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩⟩,⟨⟨Z936,Z5140,Z936,Z936⟩,⟨Z1817,Z6756,Z1817,Z1817⟩,⟨(R u48 Z2471 48),(R Z7385 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3594,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5193,Z1002,Z1002⟩,⟨Z1858,Z6788,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z7417,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3824,Z300,Z300⟩,⟨(R Z1200 u85 85),Z5429,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2013,Z7062,Z2013,Z2013⟩,⟨Z2778,Z7538,Z2778,Z2778⟩⟩,⟨⟨Z548,Z4784,Z548,Z548⟩,⟨(R u96 Z1446 96),Z6154,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2185 u122 122),Z7193,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R u123 Z3042 123) 127),Z7742,(R u127 (R u123 Z3042 123) 127),(R u127 (R u123 Z3042 123) 127)⟩⟩,⟨⟨(R Z723 u70 70),Z5052,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1650 96),Z6550,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,Z7297,Z2340,Z2340⟩,⟨Z3335,Z7845,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5228,Z1031,Z1031⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6810,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2646,Z7456,Z2646,Z2646⟩⟩,⟨⟨Z350,Z3864,Z350,Z350⟩,⟨(R u96 Z1245 96),Z5564,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z7087,Z2030,Z2030⟩,⟨(R u127 Z2815 127),Z7557,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z580,Z4816,Z580,Z580⟩,⟨(R u89 Z1505 89),Z6234,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u123 Z2229 123),(R Z7212 u122 122),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u127 Z3135 127),Z7762,(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z771,Z5077,Z771,Z771⟩,⟨Z1749,Z6626,Z1749,Z1749⟩,⟨(R u112 Z2377 112),(R Z7317 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3399⟩⟩,⟨⟨⟨Z158,Z3699,Z158,Z158⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5264,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u6 Z1934 6),(R Z6853 u122 122),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2677,Z7475,Z2677,Z2677⟩⟩,⟨⟨(R Z405 u70 70),Z4733,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1329 u25 25),Z5883,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2076 112),Z7128,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,Z7599,Z2841,Z2841⟩⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6318,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z7253,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7788 u122 122),Z3181,Z3181⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5106,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6738,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z7366,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1161 21),Z5298,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1976 u70 70),(R Z6875 u122 122),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7498 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z4760,Z504,Z504⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6006,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2150,Z7154,Z2150,Z2150⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7618,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4937,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1606 96),Z6385,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2314,Z7272,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7814,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5144,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z6760,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z7392 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1016,Z5203,Z1016,Z1016⟩,⟨Z1864,Z6793,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z7422,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z3828,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5473,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,Z7072,Z2017,Z2017⟩,⟨Z2782,Z7542,Z2782,Z2782⟩⟩,⟨⟨(R Z559 u73 73),Z4797,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1456 96),Z6174,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z7197,Z2189,Z2189⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7747,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z737,Z5060,Z737,Z737⟩,⟨(R (R u96 Z1658 96) u128 128),Z6570,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2344,Z7302,Z2344,Z2344⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,Z5236,Z1038,Z1038⟩,⟨Z1906,(R Z6815 u122 122),Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),Z7461,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u6 Z354 6),Z3874,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5720,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z7091,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2820,Z7563,Z2820,Z2820⟩⟩,⟨⟨Z590,Z4831,Z590,Z590⟩,⟨(R u32 Z1521 32),Z6258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2233,Z7219,Z2233,Z2233⟩,⟨(R u127 Z3147 127),Z7770,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z775,Z5089,Z775,Z775⟩,⟨Z1754,(R Z6641 u122 122),Z1754,Z1754⟩,⟨(R u112 Z2387 112),Z7324,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3420⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3716,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1134,Z5269,Z1134,Z1134⟩,⟨Z1951,Z6859,Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R Z7480 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨(R u89 Z1339 89),Z5923,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u57 Z2089 57),Z7132,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,Z7604,Z2865,Z2865⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4905,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z6326,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z7258,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7795 u122 122),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨Z1797,(R Z6745 u122 122),Z1797,Z1797⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7376,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3462⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3794,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z1988,(R Z6882 u122 122),Z1988,Z1988⟩,⟨Z2763,Z7524,Z2763,Z2763⟩⟩,⟨⟨(R Z508 u73 73),Z4765,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u123 Z1404 123),Z6026,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2155,(R Z7160 u122 122),Z2155,Z2155⟩,⟨(R u57 Z2949 57),(R Z7624 u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z676 6),Z4957,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u32 Z1628 32),Z6410,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2326,Z7277,Z2326,Z2326⟩,⟨Z3319,(R Z7820 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z969,Z5149,Z969,Z969⟩,⟨Z1843,Z6765,Z1843,Z1843⟩,⟨(R u112 Z2481 112),Z7402,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u81 81),Z5160,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,Z6779,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z7407,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u6 Z263 6),Z3813,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1193,Z5332,Z1193,Z1193⟩,⟨Z1999,Z7045,Z1999,Z1999⟩,⟨Z2771,Z7530,Z2771,Z2771⟩⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨(R u32 Z1426 32),Z6118,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,(R Z7167 u122 122),Z2167,Z2167⟩,⟨Z2958,Z7733,Z2958,Z2958⟩⟩,⟨⟨(R u6 Z688 6),Z4974,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u32 Z1640 32),Z6430,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2332,Z7283,Z2332,Z2332⟩,⟨Z3324,(R Z7827 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1022,Z5217,Z1022,Z1022⟩,⟨Z1869,Z6800,Z1869,Z1869⟩,⟨(R u113 Z2613 113),Z7448,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨(R u96 Z1232 96),Z5522,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2022,Z7077,Z2022,Z2022⟩,⟨Z2787,Z7548,Z2787,Z2787⟩⟩,⟨⟨Z565,Z4804,Z565,Z565⟩,⟨Z1476,Z6202,Z1476,Z1476⟩,⟨(R u123 Z2218 123),Z7205,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3086 123),Z7753,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z742,Z5065,Z742,Z742⟩,⟨Z1712,(R Z6590 u122 122),Z1712,Z1712⟩,⟨(R u48 Z2351 48),Z7310,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5253,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1922,Z6842,Z1922,Z1922⟩,⟨Z2670,Z7467,Z2670,Z2670⟩⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,⟨Z1321,Z5745,Z1321,Z1321⟩,⟨(R u112 Z2064 112),Z7099,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,Z7591,Z2829,Z2829⟩⟩,⟨⟨Z606,Z4854,Z606,Z606⟩,⟨(R u32 Z1534 32),Z6278,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),(R Z7224 u122 122),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3164,Z7778,Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5095,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1761,Z6670,Z1761,Z1761⟩,⟨(R u48 Z2405 48),Z7353,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩⟩,⟨⟨⟨Z184,Z3738,Z184,Z184⟩,⟨(R (R Z1145 u70 70) u85 85),Z5281,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1962,Z6865,Z1962,Z1962⟩,⟨(R u113 Z2724 113),Z7491,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4746,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1388 89),Z5970,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7142 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2876,(R Z7609 u122 122),Z2876,Z2876⟩⟩,⟨⟨Z653,Z4915,Z653,Z653⟩,⟨(R u96 Z1599 96),Z6350,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2304,Z7264,Z2304,Z2304⟩,⟨(R u127 (R u123 Z3248 123) 127),Z7802,(R u127 (R u123 Z3248 123) 127),(R u127 (R u123 Z3248 123) 127)⟩⟩,⟨⟨(R Z932 u81 81),Z5133,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,Z6751,Z1813,Z1813⟩,⟨(R u48 Z2458 48),Z7382,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3564,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z993,Z5183,Z993,Z993⟩,⟨Z1854,Z6785,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z7414,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3820,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R Z1197 u85 85),Z5419,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2007,Z7052,Z2007,Z2007⟩,⟨Z2775,Z7534,Z2775,Z2775⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4779,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z6142,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,Z7188,Z2180,Z2180⟩,⟨(R u127 (R u123 Z3031 123) 127),(R Z7738 u122 122),(R u127 (R u123 Z3031 123) 127),(R u127 (R u123 Z3031 123) 127)⟩⟩,⟨⟨(R Z718 u70 70),Z5015,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1646 96),Z6538,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,Z7289,Z2336,Z2336⟩,⟨Z3328,(R Z7837 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1028,Z5224,Z1028,Z1028⟩,⟨(R (R Z1893 u5 5) u33 33),Z6805,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z7453,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3861,Z347,Z347⟩,⟨(R u96 Z1241 96),Z5543,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z7082,Z2027,Z2027⟩,⟨(R (R Z2810 u51 51) u53 53),Z7553,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨(R u89 Z1498 89),Z6218,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2226,Z7209,Z2226,Z2226⟩,⟨(R u57 Z3112 57),Z7758,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z5069,Z765,Z765⟩,⟨(R (R Z1735 u33 33) u50 50),Z6610,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z7314,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩⟩,⟨⟨⟨Z154,Z3670,Z154,Z154⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5261,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1930,Z6848,Z1930,Z1930⟩,⟨Z2674,(R Z7471 u122 122),Z2674,Z2674⟩⟩,⟨⟨Z398,Z4172,Z398,Z398⟩,⟨Z1325,Z5764,Z1325,Z1325⟩,⟨(R u112 Z2071 112),Z7103,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z2833 127),Z7596,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z616,Z4869,Z616,Z616⟩,⟨(R u96 Z1548 96),Z6298,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z7250,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R Z7784 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5100,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R Z6706 u122 122),Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z7361,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3446⟩⟩,⟨⟨⟨Z191,Z3759,Z191,Z191⟩,⟨(R u21 Z1149 21),Z5290,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1973 u70 70),Z6870,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2749,Z7495,Z2749,Z2749⟩⟩,⟨⟨Z501,Z4756,Z501,Z501⟩,⟨(R u123 Z1395 123),Z5994,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2144,Z7151,Z2144,Z2144⟩,⟨(R Z2890 u128 128),Z7614,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z664,Z4927,Z664,Z664⟩,⟨(R u96 Z1603 96),Z6374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2311,Z7268,Z2311,Z2311⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z7809 u122 122),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨Z941,Z5141,Z941,Z941⟩,⟨Z1818,Z6757,Z1818,Z1818⟩,⟨(R u112 Z2472 112),Z7387,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5194,Z1005,Z1005⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z7418,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3825,Z308,Z308⟩,⟨Z1201,Z5455,Z1201,Z1201⟩,⟨Z2014,(R Z7065 u122 122),Z2014,Z2014⟩,⟨Z2779,Z7539,Z2779,Z2779⟩⟩,⟨⟨Z555,Z4785,Z555,Z555⟩,⟨(R u96 Z1450 96),(R Z6158 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2186 u122 122),Z7194,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R u123 Z3043 123) 127),Z7743,(R u127 (R u123 Z3043 123) 127),(R u127 (R u123 Z3043 123) 127)⟩⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R u96 Z1652 96),Z6554,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2341,Z7298,Z2341,Z2341⟩,⟨Z3337,(R Z7847 u122 122),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z5230,Z1034,Z1034⟩,⟨Z1899,Z6811,Z1899,Z1899⟩,⟨Z2647,Z7457,Z2647,Z2647⟩⟩,⟨⟨Z351,Z3866,Z351,Z351⟩,⟨(R u96 Z1247 96),Z5658,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z7088,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2816,(R Z7558 u122 122),Z2816,Z2816⟩⟩,⟨⟨Z581,Z4817,Z581,Z581⟩,⟨(R u89 Z1511 89),Z6238,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2230,Z7214,Z2230,Z2230⟩,⟨Z3141,(R Z7763 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z772,Z5083,Z772,Z772⟩,⟨Z1750,Z6630,Z1750,Z1750⟩,⟨(R u112 Z2378 112),Z7319,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3412⟩⟩,⟨⟨⟨Z159,Z3701,Z159,Z159⟩,⟨(R u21 (R u6 Z1105 6) 21),Z5265,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u6 Z1937 6),Z6855,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2678,(R Z7476 u122 122),Z2678,Z2678⟩⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨(R u89 Z1335 89),Z5895,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2083,Z7129,Z2083,Z2083⟩,⟨Z2843,Z7600,Z2843,Z2843⟩⟩,⟨⟨Z622,Z4878,Z622,Z622⟩,⟨(R u96 Z1558 96),Z6321,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z7254 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z7790,Z3182,Z3182⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5107,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6739,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R Z7367 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1162 21),Z5303,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z7500,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z505,Z4761,Z505,Z505⟩,⟨(R u89 Z1400 89),Z6010,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2152,(R Z7155 u122 122),Z2152,Z2152⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7620 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R Z669 u73 73),Z4938,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6387,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2315,Z7273,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7816 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5145,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z6761 u122 122),Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R Z7396 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1017,Z5208,Z1017,Z1017⟩,⟨Z1865,Z6796,Z1865,Z1865⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7444,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3829,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5474,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z7073,Z2018,Z2018⟩,⟨Z2783,(R Z7543 u122 122),Z2783,Z2783⟩⟩,⟨⟨(R Z560 u73 73),Z4799,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1457 96),Z6178,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,Z7198,Z2198,Z2198⟩,⟨Z3052,Z7748,Z3052,Z3052⟩⟩,⟨⟨Z738,Z5061,Z738,Z738⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6574,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2345,Z7303,Z2345,Z2345⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z5239,Z1039,Z1039⟩,⟨Z1911,Z6817,Z1911,Z1911⟩,⟨Z2660,Z7462,Z2660,Z2660⟩⟩,⟨⟨(R u6 Z356 6),Z3875,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5727,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),(R Z7092 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z2821 127),(R Z7565 u122 122),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z591,Z4839,Z591,Z591⟩,⟨(R u32 Z1522 32),Z6262,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2235 123),Z7220,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3151,Z7772,Z3151,Z3151⟩⟩,⟨⟨Z777,Z5091,Z777,Z777⟩,⟨Z1755,(R Z6642 u122 122),Z1755,Z1755⟩,⟨(R u112 Z2389 112),Z7325,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3424⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3719,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1139,Z5271,Z1139,Z1139⟩,⟨Z1953,(R Z6860 u122 122),Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z7482,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,Z4742,Z475,Z475⟩,⟨(R u89 Z1341 89),Z5951,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u57 Z2095 57),Z7133,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z7605,Z2866,Z2866⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4906,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z6330,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z7259,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7797,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z922,Z5120,Z922,Z922⟩,⟨Z1798,Z6747,Z1798,Z1798⟩,⟨(R u112 Z2436 112),Z7377,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3795,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1173,Z5313,Z1173,Z1173⟩,⟨Z1989,Z7039,Z1989,Z1989⟩,⟨Z2764,Z7525,Z2764,Z2764⟩⟩,⟨⟨(R Z509 u73 73),Z4768,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u123 Z1406 123),Z6102,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2156,Z7162,Z2156,Z2156⟩,⟨(R u57 Z2950 57),Z7626,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z677,Z4960,Z677,Z677⟩,⟨(R u32 Z1629 32),Z6414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,Z7278,Z2327,Z2327⟩,⟨Z3320,Z7822,Z3320,Z3320⟩⟩,⟨⟨Z979,Z5150,Z979,Z979⟩,⟨Z1844,Z6769,Z1844,Z1844⟩,⟨(R u112 Z2483 112),Z7403,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40228 ok40228)
