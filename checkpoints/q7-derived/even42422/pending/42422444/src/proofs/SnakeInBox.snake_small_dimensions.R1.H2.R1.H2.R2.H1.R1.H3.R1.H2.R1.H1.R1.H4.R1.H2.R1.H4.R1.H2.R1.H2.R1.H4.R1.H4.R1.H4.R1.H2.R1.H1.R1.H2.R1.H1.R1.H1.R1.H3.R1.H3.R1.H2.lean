import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s16982 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1157540566511796298) (lf 90119) (lf 90119)) (node (lf 1564849) (lf 1126010965704917028) (lf 1564849) (lf 1564849)) (lf 1153054011597390000) (lf 9372026936926361485336)) (node (node (lf 10256632915856673923078) (lf 557064) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1695823) (lf 1098987168515031110) (lf 1695823) (lf 1695823)) (lf 140204713140459) (lf 9150422816960100646942)) (node (node (lf 57727112224777) (lf 111057654333452) (lf 57727112224777) (lf 57727112224777)) (lf 8120901719) (lf 3244315) (lf 9150566947541339553850)) (node (node (lf 8120639513) (lf 111060741341206) (lf 8120639513) (lf 8120639513)) (lf 1056857) (lf 3514795) (lf 1125988427059118094))) (node (node (node (lf 1812062219) (lf 141303619682408) (lf 1812062219) (lf 1812062219)) (node (lf 178126521466949) (lf 1125997771565334578) (lf 178126521466949) (lf 178126521466949)) (lf 139104664576213) (lf 8043537106642709839900)) (node (node (lf 10330573028833030774792) (lf 1108015258624950280) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 7583965201) (lf 1107996566927245386) (lf 7583965201) (lf 7583965201)) (lf 139105067245805) (lf 9297996775047603634216)) (node (node (lf 12819226767) (lf 16778215436) (lf 12819226767) (lf 12819226767)) (lf 67626072694859) (lf 3162411) (lf 9372081008709192351820)) (node (node (lf 67623924949019) (lf 891810587452260378) (lf 67623924949019) (lf 67623924949019)) (lf 2105553) (lf 3424633) (lf 1318938))) (node (node (node (lf 81605370723245044522893318) (lf 108856348868616) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 57729259970569) (lf 134152364916786) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 8855274910680699322396)) (node (node (lf 10478164998020239958042) (lf 6979534860) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 133055269994707) (lf 16509747304) (lf 133055269994707) (lf 133055269994707)) (lf 1056881) (lf 9371927868729675431980)) (node (node (lf 168229171789875) (lf 115458251046926) (lf 168229171789875) (lf 168229171789875)) (lf 8389369947) (lf 3440961) (lf 17247076360)) (node (node (lf 4094009373) (lf 129749620686874) (lf 4094009373) (lf 4094009373)) (lf 66528037642313) (lf 3383707) (lf 141304022384676))) (node (node (node (lf 114361021759633) (lf 137447140966408) (lf 114361021759633) (lf 114361021759633)) (node (lf 1679437) (lf 129749620686916) (lf 1679437) (lf 1679437)) (lf 66528440393817) (lf 8043537107742221467678)) (node (node (lf 270365) (lf 1125997771565187084) (lf 270365) (lf 270365)) (lf 65426781003847) (lf 3482023) (lf 9371783759039157452854)) (node (node (lf 31339772796951) (lf 801723201607843862) (lf 31339772796951) (lf 31339772796951)) (lf 8523604055) (lf 3391821) (lf 17247191052)) (node (node (lf 12819325111) (lf 1125997771565187108) (lf 12819325111) (lf 12819325111)) (lf 139104127639725) (lf 8043618164838932889616) (lf 1318980)))) (node (node (node (node (lf 4764803079) (lf 1098989370558283850) (lf 4764803079) (lf 4764803079)) (node (lf 1548465) (lf 852004) (lf 1548465) (lf 1548465)) (lf 16443662515) (lf 6641539521041959993372)) (node (node (lf 118208171548823) (lf 13288128520) (lf 118208171548823) (lf 118208171548823)) (node (lf 114912858267791) (lf 134153707094086) (lf 114912858267791) (lf 114912858267791)) (lf 9372081034555501002938) (lf 7822338308443889827870)) (node (node (lf 163831125229578) (lf 115455700910092) (lf 163831125229578) (lf 163831125229578)) (lf 8120901657) (lf 3391773) (lf 9372026955618059157562)) (node (node (lf 16711622839) (lf 134150485868566) (lf 16711622839) (lf 16711622839)) (lf 1827037) (lf 3285391) (lf 17247272986))) (node (node (node (lf 5033385995) (lf 1126029660020228204) (lf 5033385995) (lf 5033385995)) (node (lf 5839118407) (lf 9224263847445717893170) (lf 5839118407) (lf 5839118407)) (lf 136905641074869) (lf 9297933718055750565916)) (node (node (lf 50029859676187) (lf 78067741605900) (lf 50029859676187) (lf 50029859676187)) (node (lf 14027448465) (lf 134153975529546) (lf 14027448465) (lf 14027448465)) (lf 9445872510601273245884) (lf 9298140890235679752232)) (node (node (lf 3288702993) (lf 891790796242763790) (lf 3288702993) (lf 3288702993)) (lf 121510733439179) (lf 3326251) (lf 9298239996915272777818)) (node (node (lf 104466222637234) (lf 6979878938) (lf 104466222637234) (lf 104466222637234)) (lf 1990885) (lf 3187075) (lf 141303753916442))) (node (node (node (lf 927837191354318991) (lf 801718802353078280) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 14497218761) (lf 1062958370958917700) (lf 14497218761) (lf 14497218761)) (lf 136905775538359) (lf 8043681221830785957916)) (node (node (lf 1302559) (lf 137447140966412) (lf 1302559) (lf 1302559)) (node (lf 51132995625029) (lf 135255768875116) (lf 51132995625029) (lf 51132995625029)) (lf 2105585) (lf 9372062976718496792620)) (node (node (lf 133053122248883) (lf 129751902421006) (lf 133053122248883) (lf 133053122248883)) (lf 8389369933) (lf 3547567) (lf 10805084168)) (node (node (lf 12685107357) (lf 15838576666) (lf 12685107357) (lf 12685107357)) (lf 15906726091) (lf 7526956208386795044880) (lf 141299190399026))) (node (node (node (lf 14295670937) (lf 129749620129800) (lf 14295670937) (lf 14295670937)) (node (lf 42336231399437) (lf 16509747268) (lf 42336231399437) (lf 42336231399437)) (lf 113643749955257345633878072) (lf 6862972508620426952734)) (node (node (lf 1319069) (lf 6979878924) (lf 1319069) (lf 1319069)) (lf 135804250415315) (lf 3244303) (lf 9371864823832450269238)) (node (node (lf 135802102669491) (lf 9076599807470062682134) (lf 135802102669491) (lf 135802102669491)) (lf 14967070927) (lf 3162451) (lf 141303082745868)) (node (node (lf 12819226783) (lf 135247849619492) (lf 12819226783) (lf 12819226783)) (lf 132507057627309) (lf 5829873772398985314328) (lf 141304022384708)))) (node (node (node (node (lf 13745036271623) (lf 14094180434) (lf 13745036271623) (lf 13745036271623)) (node (lf 2105529) (lf 15838576676) (lf 2105529) (lf 2105529)) (lf 16846315731) (lf 7822131141761518780444)) (node (node (lf 117658348617879) (lf 1098989367538040840) (lf 117658348617879) (lf 117658348617879)) (node (lf 122609439662223) (lf 9224480031222948347974) (lf 122609439662223) (lf 122609439662223)) (lf 2072701) (lf 8855419026968287068190)) (node (node (lf 7315234829) (lf 129749620686860) (lf 7315234829) (lf 7315234829)) (lf 16711885013) (lf 3359007) (lf 9372026963314640552008)) (node (node (lf 16711622825) (lf 9224480004834669281302) (lf 16711622825) (lf 16711622825)) (lf 1826977) (lf 3482023) (lf 108862456250394))) (node (node (node (lf 42334217707533) (lf 17248993398) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393167559) (lf 9224281861844227407922) (lf 118211393167559) (lf 118211393167559)) (lf 9298276040563618513108) (lf 9371729701549977747484)) (node (node (lf 50031738740763) (lf 945838390622994444) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728595) (lf 9224480033421971603530) (lf 1728595) (lf 1728595)) (lf 14093889002893308837950) (lf 7527109346167288709164)) (node (node (lf 11879702697) (lf 801718805977251854) (lf 11879702697) (lf 11879702697)) (lf 9224371956933029675210) (lf 3277107) (lf 9298276037806919712880)) (node (node (lf 137451571470514) (lf 909835981346619418) (lf 137451571470514) (lf 137451571470514)) (lf 16376496357) (lf 3342715) (lf 111061479538724))) (node (node (node (lf 44531361898505) (lf 82467935666184) (lf 44531361898505) (lf 44531361898505)) (node (lf 1486237360290619402) (lf 945866977925742660) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 140204310421719) (lf 8043744272225569259548)) (node (node (lf 34636696870927) (lf 135247849357324) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564368595) (lf 137455329034356) (lf 14564368595) (lf 14564368595)) (lf 3252619) (lf 9371927869829187059758)) (node (node (lf 31339638579237) (lf 801723200399687702) (lf 31339638579237) (lf 31339638579237)) (lf 14832853197) (lf 3293509) (lf 111061479538696)) (node (node (lf 4228341807) (lf 16778215450) (lf 4228341807) (lf 4228341807)) (lf 68727060930637) (lf 9371648630159615164432) (lf 1125997774183022642))) (node (node (node (lf 1237015) (lf 891810587452260360) (lf 1237015) (lf 1237015)) (node (lf 59928551661581) (lf 111063962566726) (lf 59928551661581) (lf 59928551661581)) (lf 2056315) (lf 6863008537417445982238)) (node (node (lf 160532187643941) (lf 945864778902454284) (lf 160532187643941) (lf 160532187643941)) (lf 118211661586583) (lf 3457297) (lf 9372062982216054931510)) (node (node (lf 16577454263) (lf 10066886678) (lf 16577454263) (lf 16577454263)) (lf 17114587343) (lf 3342675) (lf 137449758998540)) (node (node (lf 516145) (lf 1062958370958917668) (lf 516145) (lf 516145)) (lf 9298240007368016167084) (lf 6862900447727854010392) (lf 141300532576326)))) (node (node (node (node (lf 1006739467) (lf 1157562557281550418) (lf 1006739467) (lf 1006739467)) (node (lf 9445588753034933305504) (lf 1126035154961088548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727597867093) (lf 9150296715071022415900)) (node (node (lf 1253401) (lf 134148204068872) (lf 1253401) (lf 1253401)) (node (lf 5436465169) (lf 9224317903835385970762) (lf 5436465169) (lf 5436465169)) (lf 114852675792889672658419772) (lf 9150666011339979096094)) (node (node (lf 129754989985965) (lf 137447141605388) (lf 129754989985965) (lf 129754989985965)) (lf 1794139) (lf 3227941) (lf 8043735291414593568844)) (node (node (lf 67624059232283) (lf 129749620129818) (lf 67624059232283) (lf 67624059232283)) (lf 1810593) (lf 3277173) (lf 141301337702426))) (node (node (node (lf 25840603766799) (lf 1126034058066739316) (lf 25840603766799) (lf 25840603766799)) (node (lf 1646665) (lf 9224317890641246437426) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 9371765730346996776988)) (node (node (lf 10404369013426501148682) (lf 97859890528268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 185823505580115) (lf 135254024044626) (lf 185823505580115) (lf 185823505580115)) (lf 2105473) (lf 8855337969871575646252)) (node (node (lf 1466419) (lf 9530015758) (lf 1466419) (lf 1466419)) (lf 1126020867820241098) (lf 3359031) (lf 10805583884)) (node (node (lf 4094124061) (lf 1098987168514752538) (lf 4094124061) (lf 4094124061)) (lf 8121098345) (lf 3441021) (lf 141303082745892))) (node (node (node (lf 82209907429036952849055752) (lf 97859890528264) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 119860593524939) (lf 1107996566926999620) (lf 119860593524939) (lf 119860593524939)) (lf 1144050661371822262) (lf 9371927859933582409756)) (node (node (lf 999903581619609750) (lf 945853783786012684) (lf 999903581619609750) (lf 999903581619609750)) (lf 1098999269854716114) (lf 3326211) (lf 9298140896832749518900)) (node (node (lf 12685058227) (lf 82470351699990) (lf 12685058227) (lf 12685058227)) (lf 6376087639) (lf 3244363) (lf 2105352)) (node (node (lf 8523341879) (lf 945853783786012708) (lf 8523341879) (lf 8523341879)) (lf 1639371844329504812) (lf 8043492064049366286352) (lf 10805379140))) (node (node (node (lf 30238650327047) (lf 1098976173398310920) (lf 30238650327047) (lf 30238650327047)) (node (lf 1062970472298815690) (lf 9076743949046417866822) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 69827243499579) (lf 7822257243650597011486)) (node (node (lf 1425576) (lf 1098987168514752524) (lf 1425576) (lf 1425576)) (lf 9076798002144061571270) (lf 3408153) (lf 8043708259921224646714)) (node (node (lf 8120639543) (lf 108861718052886) (lf 8120639543) (lf 8120639543)) (lf 778321) (lf 3375457) (lf 801729253887852558)) (node (node (lf 1056825) (lf 111057654333476) (lf 1056825) (lf 1056825)) (lf 13577380161132188794928) (lf 9371765728147973521432) (lf 17248600134))))) (node (node (node (node (node (lf 17314168838) (lf 111061479784522) (lf 17314168838) (lf 17314168838)) (node (lf 1564833) (lf 14093533220) (lf 1564833) (lf 1564833)) (lf 16577896691) (lf 9298275989428408090648)) (node (node (lf 10256777031044749778950) (lf 135247849619464) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 43435743043599) (lf 1107994367903989830) (lf 43435743043599) (lf 43435743043599)) (lf 140204578791643) (lf 9297996769550045495326)) (node (node (lf 12349472937) (lf 1062960569982205964) (lf 12349472937) (lf 12349472937)) (lf 5973401625) (lf 3277083) (lf 9298140900131284402234)) (node (node (lf 12416639157) (lf 9076707893861119770646) (lf 12416639157) (lf 12416639157)) (lf 729121) (lf 3539297) (lf 10805755926))) (node (node (node (lf 122891) (lf 141303753916520) (lf 122891) (lf 122891)) (node (lf 1630279) (lf 7453376416366379712562) (lf 1630279) (lf 1630279)) (lf 139104933028053) (lf 6862963500321660567580)) (node (node (lf 14563877015) (lf 16375513096) (lf 14563877015) (lf 14563877015)) (node (lf 14027448525) (lf 1126010965705162826) (lf 14027448525) (lf 14027448525)) (lf 9445872513900345131196) (lf 9371783751342576058408)) (node (node (lf 104465417232526) (lf 1126035154961088524) (lf 104465417232526) (lf 104465417232526)) (lf 50033349713947) (lf 3244331) (lf 9372026966613175435342)) (node (node (lf 8254873627) (lf 11945787418) (lf 8254873627) (lf 8254873627)) (lf 1712289) (lf 3449251) (lf 2105370))) (node (node (node (lf 95668115996815) (lf 115454223941640) (lf 95668115996815) (lf 95668115996815)) (node (lf 118761216090310) (lf 135251876560946) (lf 118761216090310) (lf 118761216090310)) (lf 66528440148023) (lf 9150422815860589019164)) (node (node (lf 85837127663781805736280076) (lf 129749620047884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 133055538430163) (lf 16778215528) (lf 133055538430163) (lf 133055538430163)) (lf 2105599) (lf 9150666019036560490540)) (node (node (lf 168229171806259) (lf 1062927584633618446) (lf 168229171806259) (lf 168229171806259)) (lf 6241869853) (lf 3473729) (lf 88520215609352)) (node (node (lf 8389107757) (lf 851994) (lf 8389107757) (lf 8389107757)) (lf 66528037642281) (lf 3408255) (lf 891810593559330866))) (node (node (node (lf 12147990681) (lf 97859890610184) (lf 12147990681) (lf 12147990681)) (node (lf 44535388921925) (lf 852036) (lf 44535388921925) (lf 44535388921925)) (lf 66528440393785) (lf 6862963501421172195358)) (node (node (lf 270361) (lf 108856349327372) (lf 270361) (lf 270361)) (lf 47834326425623) (lf 3514795) (lf 9371846809433940754486)) (node (node (lf 65424633258007) (lf 7305712376390724501526) (lf 65424633258007) (lf 65424633258007)) (lf 6376054815) (lf 3457357) (lf 10804822028)) (node (node (lf 12819325103) (lf 111055641018404) (lf 12819325103) (lf 12819325103)) (lf 139104396091621) (lf 9371783738148436525072) (lf 2105412)))) (node (node (node (node (lf 1543626759) (lf 1157560357721391178) (lf 1543626759) (lf 1543626759)) (node (lf 1548449) (lf 134148204068900) (lf 1548449) (lf 1548449)) (lf 16846348531) (lf 6862900449926877265948)) (node (node (lf 118209782161559) (lf 1126008766681628680) (lf 118209782161559) (lf 118209782161559)) (node (lf 122609439695047) (lf 135253218738246) (lf 122609439695047) (lf 122609439695047)) (lf 9372081034554964132026) (lf 8043699237328807100446)) (node (node (lf 3288702989) (lf 1062964968028782604) (lf 3288702989) (lf 3288702989)) (lf 14564384981) (lf 3440925) (lf 9298276008120105762874)) (node (node (lf 12416622761) (lf 135249997512726) (lf 12416622761) (lf 12416622761)) (lf 1827033) (lf 3408241) (lf 97867339808794))) (node (node (node (lf 614411) (lf 1157562559026380908) (lf 614411) (lf 614411)) (node (lf 47834057990151) (lf 7748542335944778924082) (lf 47834057990151) (lf 47834057990151)) (lf 139104664461525) (lf 9371720694350722990108)) (node (node (lf 50029725442059) (lf 891790796242665484) (lf 50029725442059) (lf 50029725442059)) (node (lf 14027432137) (lf 135253487173706) (lf 14027432137) (lf 14027432137)) (lf 14093889002893577470014) (lf 9371927866530652176424)) (node (node (lf 3288670225) (lf 891790796242845710) (lf 3288670225) (lf 3288670225)) (lf 138003542139091) (lf 3457327) (lf 9372026973210245202010)) (node (node (lf 1126004373065261234) (lf 557082) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1990891) (lf 3219847) (lf 137449758998554))) (node (node (node (lf 113261375897743) (lf 9529573384) (lf 113261375897743) (lf 113261375897743)) (node (lf 1663051) (lf 13288128580) (lf 1663051) (lf 1663051)) (lf 140204444672215) (lf 8043699236229295472668)) (node (node (lf 17044242358287) (lf 108856349065228) (lf 17044242358287) (lf 17044242358287)) (node (lf 64327135158341) (lf 137454792163436) (lf 64327135158341) (lf 64327135158341)) (lf 3162371) (lf 9372080991117006307372)) (node (node (lf 133053390684339) (lf 134149948997646) (lf 133053390684339) (lf 133053390684339)) (lf 6241755165) (lf 3178821) (lf 17247535112)) (node (node (lf 12685058221) (lf 1108015258624950298) (lf 12685058221) (lf 12685058221)) (lf 16846250187) (lf 5829873768000938803216) (lf 17248436274))) (node (node (node (lf 14295670941) (lf 294920) (lf 14295670941) (lf 14295670941)) (node (lf 59929625469003) (lf 16778215492) (lf 59929625469003) (lf 59929625469003)) (lf 9445854497302812229816) (lf 8043564129339985739806)) (node (node (lf 1319065) (lf 557068) (lf 1319065) (lf 1319065)) (lf 135804250415303) (lf 3375377) (lf 9371900852629469298742)) (node (node (lf 12819292339) (lf 891795194289618966) (lf 12819292339) (lf 12819292339)) (lf 17114587355) (lf 3227987) (lf 1318924)) (node (node (lf 17114325167) (lf 137447141310500) (lf 17114325167) (lf 17114325167)) (lf 139104127590605) (lf 6862891440528599253016) (lf 909835981346619425)))) (node (node (node (node (lf 22541666230281) (lf 17248698450) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450145) (lf 16509747236) (lf 1450145) (lf 1450145)) (lf 16846315699) (lf 7895918118056491204636)) (node (node (lf 117659959230615) (lf 1107996566926999560) (lf 117659959230615) (lf 117659959230615)) (node (lf 999913480378728646) (lf 8707809069770579001418) (lf 999913480378728646) (lf 999913480378728646)) (lf 68727732084845) (lf 9150566932148176764958)) (node (node (lf 12617908397) (lf 851980) (lf 12617908397) (lf 12617908397)) (lf 16711885001) (lf 3408159) (lf 9372062992111659581512)) (node (node (lf 16711622809) (lf 4563697690) (lf 16711622809) (lf 16711622809)) (lf 1810649) (lf 3506545) (lf 111061479538714))) (node (node (node (lf 42334217805837) (lf 16778535034) (lf 42334217805837) (lf 42334217805837)) (node (lf 13826064583) (lf 945853785262669874) (lf 13826064583) (lf 13826064583)) (lf 9298276040563618513076) (lf 8043591149838238384156)) (node (node (lf 10404224882845128286218) (lf 10066509836) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 50033618231379) (lf 14093713490) (lf 50033618231379) (lf 50033618231379)) (lf 9445881521099733975230) (lf 8043618180232095678508)) (node (node (lf 11879686313) (lf 97866064740366) (lf 11879686313) (lf 11879686313)) (lf 999920078253867210) (lf 3309875) (lf 9372063014101892137072)) (node (node (lf 137451705688242) (lf 945864778902454298) (lf 137451705688242) (lf 137451705688242)) (lf 974953) (lf 3375485) (lf 115459526115364))) (node (node (node (lf 44531361882121) (lf 82470351585288) (lf 44531361882121) (lf 44531361882121)) (node (lf 120410416455883) (lf 111057654333508) (lf 120410416455883) (lf 120410416455883)) (lf 135805995245751) (lf 8855419025868775440412)) (node (node (lf 52231030431771) (lf 97861098684428) (lf 52231030431771) (lf 52231030431771)) (node (lf 134705007206611) (lf 137455463252086) (lf 134705007206611) (lf 134705007206611)) (lf 3260675) (lf 9372080992216517935150)) (node (node (lf 64324987412517) (lf 10066542614) (lf 64324987412517) (lf 64324987412517)) (lf 16980353243) (lf 3342661) (lf 10805379080)) (node (node (lf 4228341791) (lf 1108019656671526938) (lf 4228341791) (lf 4228341791)) (lf 68727060930605) (lf 6346391609265000529936) (lf 1157562555134066738))) (node (node (node (lf 17044108140551) (lf 909824986230177800) (lf 17044108140551) (lf 17044108140551)) (node (lf 100344827939109294114947084) (lf 9224281872839343685702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827377979483) (lf 8043600158137004769310)) (node (node (lf 160532187676709) (lf 108858631045132) (lf 160532187676709) (lf 160532187676709)) (lf 135804116164759) (lf 3490065) (lf 9372080996614564446262)) (node (node (lf 16577388695) (lf 1107967979624628246) (lf 16577388695) (lf 16577388695)) (lf 14966972575) (lf 3391829) (lf 141304022384652)) (node (node (lf 499769) (lf 13288128548) (lf 499769) (lf 499769)) (lf 9298240007368015970476) (lf 8043492068447412797464) (lf 1062958374515998790)))) (node (node (node (node (lf 1812045835) (lf 141303082745960) (lf 1812045835) (lf 1812045835)) (node (lf 46734412161093) (lf 945853783786160178) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867061) (lf 9297870667660967264284)) (node (node (lf 48929945346057) (lf 135247849914376) (lf 48929945346057) (lf 48929945346057)) (node (lf 5436448841) (lf 1062960569982451786) (lf 5436448841) (lf 5436448841)) (lf 114852675792889672658288700) (lf 9372026940224896368670)) (node (node (lf 1433647) (lf 15838576652) (lf 1433647) (lf 1433647)) (lf 51133398212635) (lf 3260709) (lf 9150666036628746534988)) (node (node (lf 4228341787) (lf 294938) (lf 4228341787) (lf 4228341787)) (lf 1777873) (lf 3342709) (lf 10805379098))) (node (node (node (lf 43432789811215) (lf 1157562559563251828) (lf 43432789811215) (lf 43432789811215)) (node (lf 57729259987013) (lf 1062947375842918450) (lf 57729259987013) (lf 57729259987013)) (lf 8523817079) (lf 7379535384781250838556)) (node (node (lf 1286173) (lf 4563615756) (lf 1286173) (lf 1286173)) (node (lf 185823505596499) (lf 137453047332946) (lf 185823505596499) (lf 185823505596499)) (lf 1056895) (lf 9371864818334892130348)) (node (node (lf 32439284441139) (lf 8707754993589701623822) (lf 32439284441139) (lf 32439284441139)) (lf 1126021967331868874) (lf 3350935) (lf 17247830049)) (node (node (lf 8389107771) (lf 1126008766681628698) (lf 8389107771) (lf 8389107771)) (lf 7584161865) (lf 3506557) (lf 2105380))) (node (node (node (lf 114910844559503) (lf 4563615752) (lf 114910844559503) (lf 114910844559503)) (node (lf 128656686547147) (lf 1062964968028782660) (lf 128656686547147) (lf 128656686547147)) (lf 1117028513516011702) (lf 9372026939125384740892)) (node (node (lf 999903581619609742) (lf 1062947375842476044) (lf 999903581619609742) (lf 999903581619609742)) (lf 1761367) (lf 3350935) (lf 9372026952319524274228)) (node (node (lf 16443154611) (lf 1062931982679572502) (lf 16443154611) (lf 16443154611)) (lf 6376087631) (lf 3260747) (lf 137449758998536)) (node (node (lf 4228243487) (lf 1062947375842476068) (lf 4228243487) (lf 4228243487)) (lf 1639378441399271468) (lf 6862963493724590800912) (lf 17247830084))) (node (node (node (lf 47830836371463) (lf 108856349327368) (lf 47830836371463) (lf 47830836371463)) (node (lf 120960239378634) (lf 9224317901636362715206) (lf 120960239378634) (lf 120960239378634)) (lf 1702428837122097210) (lf 7896044219945569435678)) (node (node (lf 1491112) (lf 1107994367903711244) (lf 1491112) (lf 1491112)) (lf 8191327264458147414166) (lf 3424537) (lf 8043735281518988918842)) (node (node (lf 3825639449) (lf 9002902903167637831702) (lf 3825639449) (lf 3825639449)) (lf 761945) (lf 3408225) (lf 88520216346638)) (node (node (lf 96718788214909369626001440) (lf 13556596772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 13577380161131920359472) (lf 7527109335172172431384) (lf 1107994370789785670))))) (node (node (node (node (node (lf 1006706695) (lf 1062960573539254346) (lf 1006706695) (lf 1006706695)) (node (lf 2105535) (lf 1126015363751493668) (lf 2105535) (lf 2105535)) (lf 16846332147) (lf 9372080980121890029592)) (node (node (lf 10256777044239291965446) (lf 909835981346619400) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100948774286038799349235726) (lf 129755660517446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204578660539) (lf 9371783745845017919518)) (node (node (lf 163830319906826) (lf 13556596748) (lf 163830319906826) (lf 163830319906826)) (lf 8120901717) (lf 3293467) (lf 9371927876426256826426)) (node (node (lf 12416639145) (lf 9224281846451064619030) (lf 12416639145) (lf 12416639145)) (lf 1056849) (lf 3244397) (lf 17248206870))) (node (node (node (lf 5033287691) (lf 137449758998632) (lf 5033287691) (lf 5033287691)) (node (lf 5839069255) (lf 7748524321546269409330) (lf 5839069255) (lf 5839069255)) (lf 139104933028021) (lf 7527046286976412385308)) (node (node (lf 972878685320454294) (lf 16778215432) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14027448521) (lf 129755928952906) (lf 14027448521) (lf 14027448521)) (lf 9445872513900345000124) (lf 9371846801737359360040)) (node (node (lf 3288719405) (lf 6567716508253387145230) (lf 3288719405) (lf 3288719405)) (lf 67626072694811) (lf 3260715) (lf 9372026969911710318676)) (node (node (lf 138001394393267) (lf 1125997771565187098) (lf 138001394393267) (lf 138001394393267)) (lf 9445732885817342951584) (lf 3506553) (lf 134151224066074))) (node (node (node (lf 113260302041231) (lf 98312) (lf 113260302041231) (lf 113260302041231)) (node (lf 118761216090310) (lf 137450899849266) (lf 118761216090310) (lf 118761216090310)) (lf 8523800663) (lf 9297996768450533867548)) (node (node (lf 10478164998020239958028) (lf 213004) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 133055538446547) (lf 1126034055449444456) (lf 133055538446547) (lf 133055538446547)) (lf 2105597) (lf 9372026947921477763116)) (node (node (lf 102816619602099) (lf 9530310670) (lf 102816619602099) (lf 102816619602099)) (lf 8389369941) (lf 3506497) (lf 10804740104)) (node (node (lf 8389107741) (lf 134148204068890) (lf 8389107741) (lf 8389107741)) (lf 66527500509225) (lf 3506559) (lf 909824992068845618))) (node (node (node (lf 14295474329) (lf 4563697672) (lf 14295474329) (lf 14295474329)) (node (lf 59928820162635) (lf 134148204068932) (lf 59928820162635) (lf 59928820162635)) (lf 113643749955258445950812216) (lf 7527046288075924013086)) (node (node (lf 270353) (lf 111055641018380) (lf 270353) (lf 270353)) (lf 65426781003799) (lf 3547567) (lf 7822338321638029361206)) (node (node (lf 93696104730989123407855638) (lf 7453286328980669349910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523603999) (lf 3539277) (lf 97867339808780)) (node (node (lf 12819292319) (lf 6979878948) (lf 12819292319) (lf 12819292319)) (lf 139104396091597) (lf 9372026932528314974224) (lf 141303753916484)))) (node (node (node (node (lf 4764852231) (lf 1157562556744679498) (lf 4764852231) (lf 4764852231)) (node (lf 2105533) (lf 135247849914404) (lf 2105533) (lf 2105533)) (lf 16577880275) (lf 7526983236581629083676)) (node (node (lf 118209782210711) (lf 945866977925742600) (lf 118209782210711) (lf 118209782210711)) (node (lf 113813078204559) (lf 137452242026566) (lf 113813078204559) (lf 113813078204559)) (lf 9298289549712696230074) (lf 8043735266125826129950)) (node (node (lf 3020201997) (lf 14093533196) (lf 3020201997) (lf 3020201997)) (lf 14564384969) (lf 3473693) (lf 9372062984415078187066)) (node (node (lf 16711622837) (lf 137449020801046) (lf 16711622837) (lf 16711622837)) (lf 1827025) (lf 3441009) (lf 141299189956634))) (node (node (node (lf 24740957921293) (lf 17248977012) (lf 24740957921293) (lf 24740957921293)) (node (lf 5839052807) (lf 909824988243640370) (lf 5839052807) (lf 5839052807)) (lf 139104664461493) (lf 6862972507520915324956)) (node (node (lf 50031738724379) (lf 1062927584632881164) (lf 50031738724379) (lf 50031738724379)) (node (lf 16174948553) (lf 137452510462026) (lf 16174948553) (lf 16174948553)) (lf 115457138711704186634616894) (lf 9372026945722454507560)) (node (node (lf 7583703057) (lf 1062927584633061390) (lf 7583703057) (lf 7583703057)) (lf 122610245066955) (lf 3162419) (lf 9298276025712291807322)) (node (node (lf 1126004373065261234) (lf 135247849619482) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16242262244) (lf 3244411) (lf 141304022384666))) (node (node (node (lf 9346855575561) (lf 82465788182536) (lf 9346855575561) (lf 9346855575561)) (node (lf 1486230763086635018) (lf 1098987168514752580) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140204444672183) (lf 8043708243428550230044)) (node (node (lf 34636696870935) (lf 6979616780) (lf 34636696870935) (lf 34636696870935)) (node (lf 12544308438262711230546) (lf 9224480052113669275756) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3195139) (lf 8043618181331607306286)) (node (node (lf 133053390700723) (lf 135249460641806) (lf 133053390700723) (lf 133053390700723)) (lf 8389369885) (lf 3227973) (lf 108862456250376)) (node (node (lf 16980091061) (lf 16375513114) (lf 16980091061) (lf 16980091061)) (lf 137454793089226) (lf 6862891436130552741904) (lf 1157559256599134258))) (node (node (node (lf 1745077) (lf 135247849357320) (lf 1745077) (lf 1745077)) (node (lf 59928551710733) (lf 7748542346939895201862) (lf 59928551710733) (lf 59928551710733)) (lf 1153058410315055288) (lf 6862999530218191224862)) (node (node (lf 1319057) (lf 135247849619468) (lf 1319057) (lf 1319057)) (lf 122609976631495) (lf 3408145) (lf 9371927874227233570870)) (node (node (lf 12282388631) (lf 909809593067536406) (lf 12282388631) (lf 12282388631)) (lf 14967038159) (lf 3277139) (lf 2105356)) (node (node (lf 516157) (lf 945864778902454308) (lf 516157) (lf 516157)) (lf 139104127590573) (lf 7526974227183351070744) (lf 945864784204152902)))) (node (node (node (node (lf 40133852274697) (lf 1108000967859552338) (lf 40133852274697) (lf 40133852274697)) (node (lf 2105521) (lf 16778215460) (lf 2105521) (lf 2105521)) (lf 16309182643) (lf 8043492070646436053020)) (node (node (lf 963870386419859607) (lf 14093533192) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 999913480378728590) (lf 115462277578826) (lf 999913480378728590) (lf 999913480378728590)) (lf 68727732084797) (lf 9298140884738121613342)) (node (node (lf 129754989985965) (lf 134148204068876) (lf 129754989985965) (lf 129754989985965)) (lf 14564270233) (lf 3490079) (lf 9372081006510169096264)) (node (node (lf 1531963) (lf 111055640756250) (lf 1531963) (lf 1531963)) (lf 1810641) (lf 3539313) (lf 141300800765978))) (node (node (node (lf 9887797121271134789642) (lf 17249026170) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 14362935495) (lf 8707809056576439468082) (lf 14362935495) (lf 14362935495)) (lf 9298276040563618382004) (lf 6863008536317934354460)) (node (node (lf 10404368998033204142090) (lf 1125982378402168844) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1522266157846528083) (lf 129756465823826) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1153061709118423230) (lf 8855274919476792344620)) (node (node (lf 16174686381) (lf 9076599803072016171022) (lf 16174686381) (lf 16174686381)) (lf 1126021967399051474) (lf 3326259) (lf 9372081028500401651824)) (node (node (lf 4094124085) (lf 1062958370958917658) (lf 4094124085) (lf 4094124085)) (lf 860231) (lf 3391869) (lf 17247830052))) (node (node (node (lf 82209907429036952849072140) (lf 10066509832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 129207314784459) (lf 1062960569982206020) (lf 129207314784459) (lf 129207314784459)) (lf 140204310192311) (lf 9150566931048665137180)) (node (node (lf 86441664369572614550765582) (lf 891810587452260364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14832804051) (lf 9224480056511715786868) (lf 14832804051) (lf 14832804051)) (lf 3293443) (lf 9371765743541136310324)) (node (node (lf 11363716799950966136882) (lf 801723200399769622) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14832853149) (lf 3342663) (lf 17247830024)) (node (node (lf 8523341883) (lf 97861098684452) (lf 8523341883) (lf 8523341883)) (lf 62129722466349) (lf 6862900443329807499280) (lf 108862456250436))) (node (node (node (lf 30238650343447) (lf 945853783786012680) (lf 30238650343447) (lf 30238650343447)) (node (lf 130306155323595) (lf 945864780378947654) (lf 130306155323595) (lf 130306155323595)) (lf 69827377979451) (lf 7527109338470707314718)) (node (node (lf 12282355881) (lf 1062958370958917644) (lf 12282355881) (lf 12282355881)) (lf 135804653068487) (lf 3211543) (lf 8043681238323460374586)) (node (node (lf 9076653869361651925142) (lf 7748524306153106620438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778333) (lf 3424597) (lf 88520215707662)) (node (node (lf 499761) (lf 1107994367903711268) (lf 499761) (lf 499761)) (lf 9298226494919463764140) (lf 6862963498122637312024) (lf 1062958372368515142)))) (node (node (node (node (lf 106507) (lf 1319016) (lf 106507) (lf 106507)) (node (lf 178125984563269) (lf 1062947375842623538) (lf 178125984563269) (lf 178125984563269)) (lf 1675407239156768852) (lf 9371657643955939688476)) (node (node (lf 10330573028833030774806) (lf 137447141605384) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5436448785) (lf 13556842570) (lf 5436448785) (lf 5436448785)) (lf 114852675792889672121417788) (lf 9371765736944066543656)) (node (node (lf 1360121175547961358) (lf 16375513100) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 52232909905947) (lf 3309861) (lf 9372026965513663807564)) (node (node (lf 3959840795) (lf 137447141048346) (lf 3959840795) (lf 3959840795)) (lf 2105561) (lf 3252619) (lf 17247830042))) (node (node (node (lf 25840603750407) (lf 1157562559697469558) (lf 25840603750407) (lf 25840603750407)) (node (lf 40136939708425) (lf 11946229810) (lf 40136939708425) (lf 40136939708425)) (lf 69827109511255) (lf 7822257242551085383708)) (node (node (lf 33537051025421) (lf 108856348983308) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410953392339) (lf 15838576744) (lf 120410953392339) (lf 120410953392339)) (lf 1056893) (lf 8855392013067104190508)) (node (node (lf 1378133375436881971) (lf 9002902898769591320590) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6241869909) (lf 3375425) (lf 137449759055994)) (node (node (lf 4094074909) (lf 13556596762) (lf 4094074909) (lf 4094074909)) (lf 7584161833) (lf 3539325) (lf 134151224066084))) (node (node (node (lf 936845490254913678) (lf 213000) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 128657491853515) (lf 14093533252) (lf 128657491853515) (lf 128657491853515)) (lf 1144050661371592886) (lf 9372080982320913285148)) (node (node (lf 1318945) (lf 11945787404) (lf 1318945) (lf 1318945)) (lf 48934106587159) (lf 3416479) (lf 9372080995515052818484)) (node (node (lf 1098981675520925874) (lf 10066624534) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8523604059) (lf 3293515) (lf 88520215609356)) (node (node (lf 8523341871) (lf 11945787428) (lf 8523341871) (lf 8523341871)) (lf 132507057873101) (lf 9371720687753653223440) (lf 129753177489476))) (node (node (node (lf 47832447049751) (lf 111055641018376) (lf 47832447049751) (lf 47832447049751)) (node (lf 1062970472298815690) (lf 1062958370959196230) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1702429936633724986) (lf 8043618172535514284062)) (node (node (lf 1491118) (lf 1126008766681628684) (lf 1491118) (lf 1491118)) (lf 9076798002144061571222) (lf 3490073) (lf 8043744288718243676218)) (node (node (lf 8120639541) (lf 7748542320551616135190) (lf 8120639541) (lf 8120639541)) (lf 761937) (lf 3440993) (lf 1062938032275816462)) (node (node (lf 1564861) (lf 1098989367538040868) (lf 1564861) (lf 1564861)) (lf 111225898279994892218925104) (lf 8043618169236979400728) (lf 1126008769299300422))))) (node (node (node (node (node (lf 1543577607) (lf 17248632906) (lf 1543577607) (lf 1543577607)) (node (lf 1548473) (lf 129749620686884) (lf 1548473) (lf 1548473)) (lf 16443662547) (lf 6346391615862070296604)) (node (node (lf 100615985504407) (lf 1062958370958917640) (lf 100615985504407) (lf 100615985504407)) (node (lf 114912858300559) (lf 9076861042636729712710) (lf 114912858300559) (lf 114912858300559)) (lf 9372081034555501134010) (lf 8043681222930297585694)) (node (node (lf 163831125213194) (lf 1107996566926999564) (lf 163831125213194) (lf 163831125213194)) (lf 5973385241) (lf 3326235) (lf 9298239979323086733370)) (node (node (lf 12416639129) (lf 10067181590) (lf 12416639129) (lf 12416639129)) (lf 106390194915959185433296928) (lf 3342701) (lf 10804822042))) (node (node (node (lf 221195) (lf 17248911468) (lf 221195) (lf 221195)) (node (lf 4899528711) (lf 108863597101106) (lf 4899528711) (lf 4899528711)) (lf 136905641205973) (lf 8043555121041219354652)) (node (node (lf 32437673631771) (lf 1126035154961088520) (lf 32437673631771) (lf 32437673631771)) (node (lf 16174948559) (lf 9076861044835752968266) (lf 16174948559) (lf 16174948559)) (lf 9445872513899808129212) (lf 9371864816135868874792)) (node (node (lf 3288719377) (lf 78067741704206) (lf 3288719377) (lf 3288719377)) (lf 67626072629275) (lf 3309867) (lf 9372026971011221946454)) (node (node (lf 138001528610995) (lf 108856349327386) (lf 138001528610995) (lf 138001528610995)) (lf 1925349) (lf 3539321) (lf 141303619682330))) (node (node (node (lf 113261375783055) (lf 135247849160712) (lf 113261375783055) (lf 113261375783055)) (node (lf 118761216090310) (lf 9076897060438632464434) (lf 118761216090310) (lf 118761216090310)) (lf 140204444672243) (lf 9371783744745506291740)) (node (node (lf 120958896832669) (lf 135247849275404) (lf 120958896832669) (lf 120958896832669)) (node (lf 1744981) (lf 1126035154961088616) (lf 1744981) (lf 1744981)) (lf 2105593) (lf 9298276000423524368428)) (node (node (lf 133602945179827) (lf 1098956382189453326) (lf 133602945179827) (lf 133602945179827)) (lf 6241820701) (lf 3522881) (lf 10804822024)) (node (node (lf 12685107381) (lf 137447141605402) (lf 12685107381) (lf 12685107381)) (lf 16846266603) (lf 3539327) (lf 97867340251186))) (node (node (node (lf 1745049) (lf 111055640756232) (lf 1745049) (lf 1745049)) (node (lf 59928551710789) (lf 15838576708) (lf 59928551710789) (lf 59928551710789)) (lf 113643749955258445145505848) (lf 8043555122140730982430)) (node (node (lf 1319071) (lf 115454224400396) (lf 1319071) (lf 1319071)) (lf 119311441748167) (lf 3293453) (lf 7896125297933001785398)) (node (node (lf 12416639155) (lf 97866601611286) (lf 12416639155) (lf 12416639155)) (lf 14967070935) (lf 3457359) (lf 10805379084)) (node (node (lf 17114325175) (lf 557092) (lf 17114325175) (lf 17114325175)) (lf 139104396091565) (lf 9372080975723843518480) (lf 137449758998596)))) (node (node (node (node (lf 4764917767) (lf 115459526295634) (lf 4764917767) (lf 4764917767)) (node (lf 1515681) (lf 137447141605412) (lf 1515681) (lf 1515681)) (lf 16577880243) (lf 7600770212876601507868)) (node (node (lf 100066162573463) (lf 1062960569982205960) (lf 100066162573463) (lf 100066162573463)) (node (lf 122609439694991) (lf 9224471024023693590598) (lf 122609439694991) (lf 122609439694991)) (lf 9372076526007534436538) (lf 8043744273325080887326)) (node (node (lf 7315234853) (lf 1108000964973576204) (lf 7315234853) (lf 7315234853)) (lf 14564368585) (lf 3490077) (lf 9372080998813587701818)) (node (node (lf 12416524441) (lf 9076897045045469675542) (lf 12416524441) (lf 12416524441)) (lf 2105567) (lf 3457393) (lf 10805084186))) (node (node (node (lf 42333143965709) (lf 16510099574) (lf 42333143965709) (lf 42333143965709)) (node (lf 12027664488512367419398) (lf 111062620389426) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 139104664330421) (lf 8043564128240474112028)) (node (node (lf 32437673615371) (lf 9529573388) (lf 32437673615371) (lf 32437673615371)) (node (lf 14027399313) (lf 9076897073632771997770) (lf 14027399313) (lf 14027399313)) (lf 14093889002893577273406) (lf 9372080988917983051816)) (node (node (lf 11879702701) (lf 9529753614) (lf 11879702701) (lf 11879702701)) (lf 138003407855819) (lf 3227955) (lf 9372063002007264231514)) (node (node (lf 137451705696443) (lf 137447141310490) (lf 137451705696443) (lf 137451705696443)) (lf 16443613413) (lf 3309947) (lf 97867339808804))) (node (node (node (lf 44531361898509) (lf 801723200399654920) (lf 44531361898509) (lf 44531361898509)) (node (lf 1486237360156401674) (lf 1107994367903711300) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 136905775308983) (lf 8043735265026314502172)) (node (node (lf 52228882915351) (lf 294924) (lf 52228882915351) (lf 52228882915351)) (node (lf 12544308438262711230532) (lf 135256305746036) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3227907) (lf 9371783754641110941742)) (node (node (lf 1482805) (lf 137448483930126) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3260741) (lf 141300532297736)) (node (node (lf 4228341815) (lf 16509747226) (lf 4228341815) (lf 4228341815)) (lf 1941613) (lf 8043483056850111528976) (lf 1107983375673507890))) (node (node (node (lf 116560313417880) (lf 97861098684424) (lf 116560313417880) (lf 116560313417880)) (node (lf 44535388872717) (lf 8707773038774536716358) (lf 44535388872717) (lf 44535388872717)) (lf 1153058410180837560) (lf 8043591150937750011934)) (node (node (lf 160531650773029) (lf 909835981346619404) (lf 160531650773029) (lf 160531650773029)) (lf 135804116164807) (lf 3440913) (lf 9372026953419035902006)) (node (node (lf 16577388723) (lf 82470351962134) (lf 16577388723) (lf 16577388723)) (lf 14967038111) (lf 3293523) (lf 134151224066060)) (node (node (lf 516153) (lf 108858631045156) (lf 516153) (lf 516153)) (lf 139104127393965) (lf 8043483061248158040088) (lf 108862456528966)))) (node (node (node (node (lf 40134926082057) (lf 1157560358258262098) (lf 40134926082057) (lf 40134926082057)) (node (lf 2105505) (lf 1108019656671526948) (lf 2105505) (lf 2105505)) (lf 2007157) (lf 8855148809891132719132)) (node (node (lf 117659959279767) (lf 129749620686856) (lf 117659959279767) (lf 117659959279767)) (node (lf 999913480378695822) (lf 9002956974950468698186) (lf 999913480378695822) (lf 999913480378695822)) (lf 114852675792889672658419804) (lf 9371927861033094037534)) (node (node (lf 129754989985965) (lf 135247849914380) (lf 129754989985965) (lf 129754989985965)) (lf 16711884953) (lf 3178789) (lf 7896161338824648720460)) (node (node (lf 4094124059) (lf 115454224138266) (lf 4094124059) (lf 4094124059)) (lf 2105565) (lf 3178869) (lf 115459526115354))) (node (node (node (lf 1171471) (lf 1157560360539963508) (lf 1171471) (lf 1171471)) (node (lf 14362984647) (lf 115460666966066) (lf 14362984647) (lf 14362984647)) (lf 9298276040562678857908) (lf 8043600157037493141532)) (node (node (lf 10404369013426366930954) (lf 2416132108) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 185823237144659) (lf 134154512400466) (lf 185823237144659) (lf 185823237144659)) (lf 1153061708849987774) (lf 9371783753541599313964)) (node (node (lf 11879653521) (lf 891790796243107854) (lf 11879653521) (lf 11879653521)) (lf 1126021967399051466) (lf 3391797) (lf 9372081032898448162936)) (node (node (lf 4094124077) (lf 13288128538) (lf 4094124077) (lf 4094124077)) (lf 974919) (lf 3416479) (lf 129753177489444))) (node (node (node (lf 82209907429036952849072136) (lf 1125982378402168840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1053962173398221003) (lf 13556596804) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1144050661371822294) (lf 9298140883638609985564)) (node (node (lf 999887088878010510) (lf 909824986230177804) (lf 999887088878010510) (lf 999887088878010510)) (lf 16443416787) (lf 3318163) (lf 8043618184630142189620)) (node (node (lf 12416622771) (lf 909809593067274262) (lf 12416622771) (lf 12416622771)) (lf 14832804045) (lf 3162443) (lf 141303082745864)) (node (node (lf 4228309023) (lf 909824986230177828) (lf 4228309023) (lf 4228309023)) (lf 68726792233005) (lf 7526983229984559317008) (lf 141300532297796))) (node (node (node (lf 47830836387863) (lf 11945787400) (lf 47830836387863) (lf 47830836387863)) (node (lf 130306960629963) (lf 115462009143366) (lf 130306960629963) (lf 130306960629963)) (lf 68727731871803) (lf 7600896314765679738910)) (node (node (lf 12215238824) (lf 13288128524) (lf 12215238824) (lf 12215238824)) (lf 135804116066455) (lf 3277079) (lf 8043699252721969889338)) (node (node (lf 3825655833) (lf 8707754997987748134934) (lf 3825655833) (lf 3825655833)) (lf 778329) (lf 3318163) (lf 141296773840910)) (node (node (lf 466993) (lf 945866977925742628) (lf 466993) (lf 466993)) (lf 9298240007367613317292) (lf 7527046284777389129752) (lf 13288874054)))) (node (node (node (node (lf 5033271307) (lf 2105448) (lf 5033271307) (lf 5033271307)) (node (lf 178126521434181) (lf 11945934898) (lf 178126521434181) (lf 178126521434181)) (lf 1675405039931916340) (lf 6862945485923151052828)) (node (node (lf 84628054252200188107210760) (lf 15838576648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5436416017) (lf 1098989367538286666) (lf 5436416017) (lf 5436416017)) (lf 114852675792886373586534460) (lf 8043618178033072422952)) (node (node (lf 11879702671) (lf 16509747212) (lf 11879702671) (lf 11879702671)) (lf 52232909840411) (lf 3326245) (lf 9372062994310682837068)) (node (node (lf 8254873651) (lf 97861098684442) (lf 8254873651) (lf 8254873651)) (lf 1777825) (lf 3408249) (lf 129753177489434))) (node (node (node (lf 81605370651179753903570950) (lf 4563501064) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 57729259986953) (lf 129754318340146) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 8043618171436002656284)) (node (node (lf 51129237069837) (lf 111055640674316) (lf 51129237069837) (lf 51129237069837)) (node (lf 119861130461395) (lf 16375513192) (lf 119861130461395) (lf 119861130461395)) (lf 1056889) (lf 9298140892434703007788)) (node (node (lf 168228903354419) (lf 111060204470286) (lf 168228903354419) (lf 168228903354419)) (lf 6241869901) (lf 3408193) (lf 10804625416)) (node (node (lf 8389107765) (lf 14093533210) (lf 8389107765) (lf 8389107765)) (lf 8121032777) (lf 3359103) (lf 137449758998564))) (node (node (node (lf 936845490254913678) (lf 135247849275400) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 128657491869899) (lf 1108000964973576260) (lf 128657491869899) (lf 128657491869899)) (lf 1144050111280234678) (lf 6862945487022662680606)) (node (node (lf 270367) (lf 1107983372787269644) (lf 270367) (lf 270367)) (lf 52232641470487) (lf 3449251) (lf 8043618185729653817398)) (node (node (lf 1499191) (lf 1107967979624366102) (lf 1499191) (lf 1499191)) (lf 6376087583) (lf 3342667) (lf 10804740108)) (node (node (lf 8523341855) (lf 1107983372787269668) (lf 8523341855) (lf 8523341855)) (lf 132507057873069) (lf 9371765723749927010320) (lf 141303082745924))) (node (node (node (lf 47832446984199) (lf 6979878920) (lf 47832446984199) (lf 47832446984199)) (node (lf 129757137731789) (lf 13288407110) (lf 129757137731789) (lf 129757137731789)) (lf 140204713140467) (lf 8855274911780210950174)) (node (node (lf 1384489) (lf 945866977925742604) (lf 1384489) (lf 1384489)) (lf 5973401685) (lf 3522841) (lf 8855419042361449857082)) (node (node (lf 3825541145) (lf 8707773012386257649686) (lf 3825541145) (lf 3825541145)) (lf 729169) (lf 3490145) (lf 10805690382)) (node (node (lf 1564857) (lf 1107996566926999588) (lf 1564857) (lf 1564857)) (lf 140753663295664) (lf 9150666008041444212760) (lf 945866983227408458))))))
set_option maxRecDepth 524288 in
private def p16982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c180808b0a7e131439a81c501c212e4106820503f601a42328443002e021c34d81d30e1205140d4408b8992130c2e040898986132429f84c50e6a071407084c70e6612e41d08217042a0224045869b002e05e40eb81fb00c217942e0c12b0b471bac356406b89f2130c26484c70e66168c300806b060a019c392406b8986131c264873302fa131439a841b0972167c23484c3098e13243998215042201ac08186a48b4705f4070830901390ff626384c302de0ff227dc5a309f515062a081fa80b3038c02c44ef89f6168c2774069898a130c2648735098e1ccc20c841b0e4a01a436d45398b8214e2388c3cf04fd13f62c084fc8de7022c58646ed838a0312353c41b169910de35384370fae08fc3ed46a58992130c35283c10dd91a9626484c30d4a1c4231cc3c30c711446288857889e313ec2d1857c89c3138427845118b82144236ac4c709860bdc22b46a7886e090435343d78992131426183d70daa1cd2378c4c7098a10240ad84328ddf0c8459e46e9864a2cf235dc0610bc916862fc85a10dd61ba437783d10d751bbe26484c509861cd423183d68dd30e841ce82490992131c26186e910361ccc38886ed878a1ab2375c2150422040a374c3a1073a092426384c310361f7c3ab82410d4a1c4a371c7e504ce202a352c3c30d491b561ea86ca8d77131426184c90e6a0e8410b8215041a018408c85e70d9600c41ea876887af132426183d68d4f08f43f843d787a20f5c362469d8d3a03c231cc0130ea917e62d084630b42130c263871f098a1c84264871d042a084435d83d310360f0c08186a68bbf046c07c45a1898a13241f9858f842a0834089458b843a13fe34e80ee87ef13842c743f387ee0e9c1f94463842a083408a4461820603ea21bc74f0e9608ec3aa4435886e0ea421a437f80e20dfa1fec40f08b10dfe1c78217040a036200bc4c309921bbc26386f100d61b8c1e08017098a1bcc1d0839710360f4413f86e880d70e841ce824880b30164031c4ef09be13ec05040178986131c37884c50de612e4108820d040a0f3c376806307520ebc22c873b1046208423184190836118437586d500d605740348639029a17e41a681c5002e028427c84dd0b6a1274032c471035d005e26184c50de6131c37880630dda0ebc41084190dd6106c36a839d00d217e41d082150422005a031c6ed079e130c26386f109921bbc26286f309720e741cb84ff00c60dec1bf830506121bac2fc82d9082e019431c81c5093e16d426e8b450b16177c09683fc80c713fc26284c3098e1bc4379839d072e018c20b841905b21baa2c6c3271001018e37683cf0986131c37884c90dde131437984b90742085c10a80630c720d340e28b4b093e07dc2da84dd0b162d0a031c4c90dda0f3c26184c70de21bbc25c806308d2168426f858d168a177c5a7c12d05420ff25a6c1bf093d018e0c0817d0bf2018c36a4b4b838a0d34234849f1693167c5a3c5b70b692d161d08217042a01825a1c3fd054201842ef47cd859a15cc2cf46e18442154c28f80f28d3b14742a8c5770aa113fe26484c50d3a0fc426184c70de21bcc108820d040a13fc1d684150822072c36a841b0f9a1b8227fc4070759139627284fe8ddb130c26386f109920ee437746e183561b8234ec4c3098e1bc426286f30d3a1b5420d83a7075610cc416469d87560e9c26384c50dda10c434e882c8ddb0f1c1e484c509861bcc1cb838f041a08140358639035e0cdc37086ed168302b423b87ac8d3b0f1c1d584c3098e1bc426286f304220834102841b0daa05740d7814c802f092408186e3002e1a723e6c83b033e1f323dcc769021a1ee259fc02504992cf60cf8af896770aec2b6c0030ada16242694b3985e208da314c355018d070e0e181bb036e18a20e1c62303861912122c2ab0489281650280c4966f08141c780da8307060c07d4b3588260522599c40507592cc61ab827a880313242004b2f8a7e07ea596c2bf0582104419b45bf8b7e07ea06bc0e701ad2cae20584569653067c0a14b2789ca160a592c4df0b4128161c385090b6e15ea2b9c5b70ae515fe271857f070d16fe29e85ab8b8216fa27ac5ab09e928065028323140114de2db853683c307840f180fc96470ae4590c0b90ad614062ce8500963f0f1c1fa41a7834e05ac58ec41302991f063df87c104312c6e0758b0d073a086258cc40b0759072e0e5815c962f0f1c1d6418f831e061c07d4b1583c206a2589c5890a492ba657481069623104c1d64b0f81d60c540524b0d81d60292585c5230ad52c262ce84e8896312ec2584b07897a0d340fd80c50a7e2c162db85088b5b15ac2ce85ac9607103c1d644f78b1213da267c4cf00052c0657481088a532bbc28044db89b614a226bc52709ab000c26b84d48ab309445748ad88a4716742ac44d18a4603bc26885188a3f136c28f45218a2e148257fc54b0ad12b760018add01e52bf60a08af7057115be2bb856e95f716242b64af98576050c57bc56f0aee14ca41bc83705961f9257ac52d0a2f16a428b4af382a60502578c5890a612bbe2ce84ce95db00ac1274aeb95ca0872574c5270abb15dc2ae4ae784ce093a572c5570a9716a42a54ae3898e130c177845695c303c456fc00315bb145c2d484ca95b7043c3dd4ad9804e042256bc59d0a45090e17882c484630e841ce82310485) (ReplayFast.packedGroup 6 0x11aa06dc0e701b512d626184b48967130c25944a7898a129a252c4c50949128e26284a28b43050c29881068a8f07ec1c38b270a8d14f629e81fa8a9307ec2a485468b3f050c0848531962614c2020c021008116360af81428aeb1fe41da881e8ab30ecc40f44d389a6000a29fc81f076620c202ec4c509860172294c5290b1a1e62294c32506421e52289c4c70986005c39783c30d55144626484c5002e1ca423a86fe8a1f00a419382508a1305b404b44f980561562279c47908ee014a278c6b10c4600bc2ed44e98d6611d435f44e38f46068c41a40418196002c020800315de13a226fc0e102fe028226ec015025200b402c4421884210ac1d6446386d612da229c2ab06a20e921fdc4c107f5110e262818d084a11aa21bc40f058910ce0e2849c88630e1c28880d4818b0394017834b01890af607081c1005a0312059c0030a5202ca123c40705ae0b0a10bc18106120e1c278809c80bb102c2434053898a130c10b83a1042a083403085e700ba044c26184c50e421b2c018805280bb0e8402e839d072e09ec123828d049208ca031c0e503020c240318056814b13fc10f405f822609ec1f9405d898a130c2638737002e0854108805d078610c202ec4c50986085c1ce821100be1814052805d042a08440b6846080bb017441087b5098a130c108820d02ba1f240a986dc80bf131426184c70e6e005c10b83a1042a084402f8103057910c608186ae87af103457143018b0213ca166c12d0542015215ec5e70c721aba02ec05d048f131426183a1073a091c21b871480db10cc036843084df0d34376808b093d0466178809080a7132426280530bf1022e2dd80878b02143a032c40307590176106820500ba06bc1d083970b42019404383cb078e09f2043c3a1072e094c13f4065880a118c1e38065075901a603486590c8e02c430e406981161a14054870480cb085410683af023101761cb838f00ba021c032833704de01a2032c397041a085c06384c509860e8410a8405090e0f2c1e3827d022e018403240878812056c0a54069841a08540898017098a130c38786b707a6021c3dc825504a501761068017098a130c10a806900ba044c15e82cd0e1e1adc1e987b9075e1bc2166c20d042a044c1cb8217018e130c1d083010cb21b040458087166e0b3413d4301841a085408984c50986084410280ad0cba18ac23b8773021a1f0215ec20d042a044c26284c30ec21eb43c4810d0d961b0423b86b680d313142618405091101761cb820d042e031c26183a1042a081415e826f0e0a0c0402e8b370bc61a1405487770072048c0344301809e0b361d08397051a096412f83c904fd0a66203824284df09bc0d18298857b1314261865d0cb2191c23b826f053306743e9426f8f5a067c3c64253899213141d783f080cb132426285f907e60f5c0324179802e131c261870d07861a8a045c0ad014e1a5a034c4c300d218c2044c1a3020d01a626284c30da61b445a086ce80cb130c10a820d0ed2045c03285d100661772032c02f006218aa027c3a1072e09ec2d040178992130c1cb8217041a005c063865a802f130c26483a1042e0854108820d040a013c03880611636179430080170bf200bc3a080130b45014e1f983d70ed1005e1d08017072e09ea00bc04f00e21324261838f042e081406c869b002e1cac054835f0ec2019430084c3098e132439981810612131439a81c5069a038425c83a1042e0854060850909ba13e42bd80a1070e014c35d406589861324102838f009e01c410b80d90d3602a42628735038a0d3407084b907420e5c0344017898a130c2648735038a0d3407084b907420e5c03280170c0201a603480c10a1e168427185bb0e22127a00bc06509861324102838f009e01c410b80d90d36131439a84c70e660e741cb807700ea1c9c00b808901161c9415e833505fa0f2c22984868117060418481c5069a038426384c50972084410282c708321e9c060843502b6142404581748113013c26184c9040a0e3c038821701b21a6c03a8077098e1ccc18480650632131439a81c5069a03840ca81790e4a10643d380c1086a056c285878d09be2be42ba82cc80cb130c2648205071e013c038821701b21a6c10680cf014e1c24129872500ca0222129c4c3099205e4033860082f3130c2648205071e013c038821701b21a6c2628735098e1ccc25c839d072e0c240c080770e4e0af417e8335087211c40bc841705b105e60e2834d09362d24232408b89ba10e42cf84648113131426184c90e6a07141a680e1098e1ccc25c83a1042e085420c8305093616d42dc85bb09ba137c271857b0aea143c1c382cf0dda09bc2fc82530e460a6435d4087841a085408984c9098a17e41f983d70f7101ae1068205079606ba027c4c50986132439a834d009e137425c84c70e6616d403583cf0d4e1b6c0e2849f083201b4392406b809e1374284806b010e130c264820d042a046408886c4810f130c264820d042a04643dc86c480d7130c26484c50e6a07141a6805181c20312027c4c309920384263873309f2013c300830903020272027c215042208341028b1b098613241d08217042a1aec26184c709921ccc0448727060215ec28984c50e6a0d3407084b900d607bc0bc8017010e1a6c1b1838701aa0144027874080d7167c26184c900d61b6c26387330112)) (q (ReplayFast.packedGroup 6 0x10f440b88370d121c5c03e86e4887b10f421f86e68af3192c34580a70ded15663588625014e19921ddc3bb0c4914a63038667015a198a279c2b1100e08c42ba84630e950f5e08d858c802f005c29485590766201c00b83270aea0f5c3d4401788e20e5c1c78337002e1564238820d040a06bc27940178ab2131c261801707721cba2acc55900be206c403847107420e5c1c7820d040a09e43ed82670f3a06bc19b81a30ded156640383270f39153e0d181088a9b1c0c05386568a27043c29d44ff864e068c27c443580be1a8441543bb815219920bcc16d011d0296052880700be209c3f18513074202941cb805f04f2099c26384c509fe10d40a7817901fe1324263881f0f7603c428e8551043a0eec1df871a89ff05e407f82c70f76043c27f86d08a270844052805f098a0e5c1c7820d0a7e10e41fe815d0f76209c40f882d0e9e1f2c394883502a60f5c3a5849306420cc436c444580520942220cb250af10f66165821e87832bc409f43bd80560ad65748aec82f31564418874f106a131c26183a908b2057c22b82db103e029440385750a261d2c1eb8179064206543a0423180be209a052c58f0a7e02943aa881f0882111426384c90d860ea4261845902be1f8c11882b70ad2145c3dd83bd01dd08c63aa84c7098a0b1c165882d086a08c43dd40a5903e1d541d484c7098611640af84450e76131435e87bb014a0b1c21a8231829e056c2e887ca814b1f8c22287bb014a0efc1d387e30eaa0ea426184c708ae1104222805f104e132435c821f046215342a7857d15f60f6415a82610632095a052c3c10786029235ec7e309920e741cb82d9105a0b2c1dc86bc888b017c56d88268883017c4138adb05b60ea426184c708ae20c422082db0752130c26384571062111436447558e76204a029c01707a2014a3a7c3a707fa017239dc73b0ae91a1623986848e9720c41eb88128c4700a4311473b87ae14fa396c43909591aa626284c3072e0e3c1068333162a1222350c80d04ce1fa2129cb010499017e129805e8a2715d41eb8397071e0cca288c3af075913ce28883b90e5905e6350817909e6144a350c4c9098e131435484f308e61c1c38583c30d411aa626285110e5a0f0c35484750d3d1cb626384c50e5a11d4380405d841a08140d4805c87e3135c084425384a60f2426484c7098a130c2c783f1075214fc22c815f0e751d0629f83fd10262be43e5473b8a7e0ff43b687bb0f961cde08685da84a70f24416858f04a5134626881068e6b0ee440f4733968e1512126c02b04991cae00e85a08e530ed43fc405f899213141d08397042a083402f4727803a0412392c01d033e16820e4c18908d9031e0e480c68e470d3c19b4721824604c407d471f823618c238ec49b168e2cba38ac2670442093c163831905851c4e0af80fa8e23135c083470f8236057c2cf470d8f321e5c10c470986322bb209ac135080116fe2df84aa8e0b0adc376c23905b608d2375c2a3052916362c680fc8dbb06742cf446388c61b6e1d98a088da70ecc4f746d184ce08822f2c4cf0d4e148c2f246cf8286155e57884d288c7118c1db8487876629fa231c10f00560ecc53182670aad079e246848703ce118a365c16302851b161d98ab28d830ecc53a46bf820e14c40a046bb8d36088216ac2d505851abe29386ad8aa2157410e85e58bca0932355c41105891a9e34d821c8d4b094458582b88adb058c351448b8ada0ada244c48b0756122228ac51503f51a8e0a9813e8d37152c001465d82be03fc07d465b800a135232cc4d50a6604fa323c47f075918e608080ee8c63057c07e462b84a20b6c314c281046d188e1918233046a0a0416d8251161613722abc557050208cc11c821d0a9a154c56b851f0b2d187619184dd16162bb229dc4cf00062b5c28b810701e6065429d4605800e1352300c15f0bbb03f407d811b01fe17722fcc02b064613740ce856b15f22b5c0af81090bcf046c07e45e58472178e14082328bbb134408245db82a6174609f85c195ea03ca2dbc16d01f916a6209816d0299155e087802b04ce155c1264577805615da2cec19d0b41155e2ab855f0a2e166626d859781de04142c8c0ff0bbd162616582b68b0b15fc2e24581823a14ac26545778646067412881430a6a157a29dc14f0295137619182ba81c30384502429f853e137210bc0e3042d09be070826e89bf038458344af860e137a219c4bd086511a625f846888cf12fc23340c381c2030a060c0e1018112b625d84ac895712ec2574499897612aa232c4bf08c9039625e849880ab039402a40a181c6028204ec0e30139027e071809e893712f424d449f897a127a24bc4bd092d127625e849c87f313041fc45158b02145226cc53b09b114d629d85348a0f14ec28345058aee1412273c57709cd159e2c885668ac716442b1452b8b2214aa2b0c5b70ac1160e2c485988a071624281457d8b3a16122bdc5a90b2d0e1e2c183868af315f41c345458af60e1a2a1c579070d07ee2a281fa8997150c0fd40038996000a26cc4d900051336266800280af039402b40d581be0352231c4c308c50b3607282cc8b7313045a74245861e09122dac0e90c51168e1558b308397062c0e5406181da0182063c0e9018d036607380d887ff13241ff44a9898a12a2237c4c708dd12de26184b688db131c236446b898e) (ReplayFast.packedGroup 6 0x1a520e5c0dd01c6029c21d81b90a8213ec27481cb01410b3e05080c5059e00443534499822a14a2233c015014110ee07384c1086f145434843d388021a420e5c0e301ce029c27480ed0bb20054343839f07460922071c0e904160e6407580e30cae12a40e58305884a108c03741cb8732082c07480e30cae129c254840501ce18540e984e90746084c32a84010ca6072c2408305036a18cc21683ac860b03a407685cf025a0c240c084bf082e03742a485a7077211a20e5c0e901da173c10983a309d219540c084010ca604b425f80e70c2a074c09a80dd00d20d940cb85490b8e059621d84ac81c7039c074861503a613a40dd81650caa12440c0830901c6122425e80e901da173c1c880dd0746084c10184010ca604b42a485a70396119c21c84b6839703a410983a308020ee432940e3897a03a407685cf01ce185409a839101ba0e8c109820301c612cc03483650802194c09685be81c710e409a8829097a03a407685cf073e039c06e83a30732084c20088250ca604b41e183d30a92188431385c70b4e1264232830501c601a420b864f0c66072c16c840f029a115421b4165837612f407380e90c2a074c07685cf09d204d41cf820f01ba0e8c109816500d21004236846f0ca610e420b812d0932170c2e38b470a92126c0bd83450c6614e6214864e82cb0e4410184b7037612f407380e90c2a074c07685cf09d203741d182130872113431b807502ee1004329812d033a14f429c8164826b0e441018471096a04d22d6c0ed01ce1754096867e8b1f039c07486810152190a04dc0e701d2026a2c6c0e701d203ac2f580a90be115f632a80a70d2515d6053834d0d2913a607380e901d617cc05385ee896312fc0c083090882119a09ac399041611c425380ed01ce03a41d180690a7e11cc2f084b1025204b427481350dfd12c6074863f0732082c23884a70e060d340e280e70cfa0d940ef84bb01ba0e8c10985750a92171c25884390afa161620086fe8afb037407585fd01da17841cf820f0542151c184846d0e0115d6073867d06ca077c07585fd01da178425d839f041e03740bb818102f61b7c38086d70a2a1bfc150846d031a10e422786fb09621bf417f85848a2b0e8c109840081ab01d40bb851501a914fe07380e908f211d4052447381ce03a4239809b81361a0a279c30f00bd13be1da8a0889c708cc11b823905b60e5a156c249055a0aac1f94419821a03ba1b7c4c506dd0c16182841908c906360c6842908dd132601084d8898f009c26c44c5846a0a9411b44c3820e148407944038806144225cc40b078e123a255c3fd064a2c82151c25d0546097a15ac3c7080a1284246426d803a044413682b484ab0a8c208806b08221aac12a82c289270ae42d6847a890b0b9457c445981da039c229c28d00891126013801d0ebd10fe2e081408233039c0758118887b071424d4435841e084c081441b8812052211dc2c7029e01ba0c5c24104761d320c1c18b03050ff619282ba84f300341418279099d0fee09682a107f5027e0c08309013e13bc02b43d5830211921d2c32505710c3e187830b04690e861768236873b0e241ca8294872f0adc57f821e871f012411b4383851a096a1bfc233046e0c34124437185c60ada1b7c24904690d4e1a984a686db122424784050951005e119823706ce005a1a8c26904390cc6399849a862f0dc425b4017861a005a0e4cb0b057506260c481c908de112428842798a462cfa0bcc0e701d605e2135c02309b109961b780d684ab0c2c118c36d00bd0866242814c842b0cbc12e42118826052a106c3cb04b908160c4846e83670dec1c0838308ea075438e41b185e61034160417d832211ba061c34d168e2c1424e81a30185038e0be841b08c90126024808d86de02340f280d880db0c5c237406b86a20d5c1614017802e114a02fc0170749017600b821880a706c40fe81b2802f005c02f83cb00a6017429f405f841a0814035853f081e06ac201883500be132426384c5104e20b43e58493033e01b2052c54d0d29026e054864480d7017c4138835014a038c03584930de220b2035c017014a0eb4271806b0135038e05283ad106a083410281ab15b6017c26482150f96067c07181150d69038e00b883501c61f2c0cf820d040a06ac56d84c307a2163c35b86b108e6095435940e3906a1f2c0cf820d040a06ac04dc4c9098e1314036c7070e6a1c2a029c3fd0a7d013e34e821e802f01b400b8231009e201a00bc0170aea102c36a8784809f118c41840178462017c26484c7098a0854106804f04f2005c39883d5022e1b1a00bc071009e09e4118839d04222c34198875901c6131c02784c904f208c41e8880704d6099402980170972026c1bf869906ca077c2bf85c509550cc626484c7098a17fc1e8860284f301b4279827905b60cc440982e510610cc626384c3165509e640388130c3a1e8a036c0171069013e03683fd009e10ec418406d809e01c400b805f07420e741cb838f0422081439d833104f201b4201840505fa05d441e8435087901b605284c7098a01b2198c43f0e760cc426384c308161aa422c4331802e201c02f83a1073a0e5c1c7883b10320cc413c82d90fd210d4165871906461eb221fc205042201c40ba873b06fe013c118805f07420e5c13c843f08761b8a21fc397073a0b64038838f05fa))) (q (q (ReplayFast.packedGroup 6 0x14dc0aa41cf81ce03a432980a70d21072e1d1821307fd07263d081c90e0102963d080e701d202920e4c0e701d215f20dfc7a101ce03a436f8671015218d20d9c0e701d602420cbc095078e1234247817f878e0fac323413589ae1c9a095c391040612d208ac1c9049d038e071847708ea1a5a071c6850cf9025604a87a08157046c0214095826a082c1cc812b0952045407480e3012a02c407380ad0732082c254861b03760d0405580ed0b96145430b82a1098204d41c880dd0746080c25b84b502fe102c246854507962d1c24e83d104fa18320bfc0e901ce03ac2f483030612184c0e78618825702ac07480e3012a02c407680e7015a172c28a8617054204b426080eb0bd204d406e84170256186c1a081bb093616ec2bf830706060c2430886130c3210a40e7860900d205ec0d9412b815603a40718095016203b407380ad0b96145430b82a1025a130407585e901ba082c1cc84a7080a04ac212842f085a186430883ad03020c2419e84810afe01a40ea819703f504ae05580e901c6025405880ed01ce02b42e585150c2e04b426080eb0bd204d406e8609036a05ec095806903aa16fa095c0e90732082c25380eb0902108403740ab81c6025405880e901ce02b4075839104160e64101835906ba0c7c18e835b0c2601a430784b7096a11440df83cb075a1234254842b085a01ba04ac0ed01ce0e8c10980950baa05fc1d182130802038c2c680ab0b1e0c2406e80e701d2025430583430256072c034835d0afe164c07685d50cfe0fec073809501c602ac2c783b90cfd072e071858d0156163c07380e9012a182c1a1839101ba0e8c10982030396100425b867f08720ee425840a189ca02820e5c0e30156163c07380e9012a182c1a1858d06b20c7c18e835b0cf619dc18480e70722082c1cc8203096e12d421c8451037e0f2c24683ad0952105c21583d50f9a19e20dfc39107460a4c17787fe815704ac073809501c603a40e581bf01560d641ae867b039e01a2095c0e7012a0e8c10984c1025506fe073809501d2182c071858d073e083c18383030cf219ec0e780690a2a16b40f8846d08de063422784230cda19c404d81bf02f6076426f41f181ce03b42ea80e90c160e8c1cc802f04fe19d20e5c0e701da17541d1821302ff0a8409540ab81c6039c07480950c160d0c06e857f0a8a0e1c2dd8b050ae61394055412b880219fa055c0e301ce03a404a860b01560d0c2c68135073e083c095841708dd04ae07380ed0baa03a4305820b073210f434184a90846109433c866d02f606f423382ce812b038c074820b073203ac09584a9012a0c142c7409581d2038c05485150c820d7c073809500d212ec07685cd05420e64105812b0952105c253836d079616340c0830907720374401846906361102095c095026a04562448832812b03a407180a90746084c04a84010c81025607180a9072203a410184b7096a10e404a858f022a0d04322848102fd0456071858d0612060407680e901521734150812d098204ac1af80dd04160e6410985470afe16942328417095204540e1409581d202a42c680e701d607440e78635012a01d43c1417f81d2082c1cc8341067a191431e8421095104ae07680e901c602a42e6858d01ce07c40ef80d1019a076c0eb80690c5a18d428a81d10c82163c150809f002603d430f40e381c60e8c109858501d6038c2fe812b0e020c240c081cb01d218fc07685e101ce19f406e820b042604b4150817f017e070408a86b282ff03ac2fe80ed0bc2039c33e80d1019a076c0eb809f0d9a1b7c069c01301ea1a7a05fc0d3054204b42a381fb017e0c0427e82cd01960272069c12d01a505f60968309030207140be80d381a6033c0fd84fd013905f60e2834d054204b418481810a8e033410b412b8396038c07585fd01d203b42f080e70cfa04d41cf8437025605fc0bb817b0d3e1b7c36b851503a21bfc03482a106ca05f407585fd01d218fc073867d01ba105c21484250df615341a383070661072e07183a3042613042c2412b81c610ec21b812b01d617f4074863f01da1784073867d026a0e7c10780dd03f62cbc27e8b4706ee1a7c00984af0df6072c237437781c610ec21b812b01da178409a851506ee0a8437f443b81ce19f407481df03ae01a40e886de886f03a4071863f01ce19f41058399037a071436b844d0a990dde07585fd01d218fc073867d073e03740fd8b2f09fa2d1c0be81cb0df60d1c1838547019e02720e5c417084615341a6849a825703b42f0812d0a2a1bfa071c13501da039c06e80e909d2038c05381b90bb204ac1bb838106f60c1c18183090d1a1a3c34981cb039e01a421d844b0a9204b421b444b873e039c0bf817b0cc219bc214817c88770e7c10780e70b8e16f4256843908d6105c21184b2839f0e44101844b096d072e07380e9039e075433981d100d104ae07380e3014e03b42ec84e903961984009812b02fe145434882a100b2039c074820b042600b424c41cb81ce038c05380ed0bb213a409a80dd01d2082c1cc843b039607bc0bb818102f619cc349866f0a2a1a4415081d100d20f4c21c844f0d1e0d8425685c50afe15d4226c42509510f4e1cf820f08d907461c88203089a12da0e5c0e3014e039c0e581d1039e19ac07a86728397038c05380ed01ce17641d18213039604b41e944b38936) (ReplayFast.packedGroup 6 0x3ac2f880ed0baa0254074865f0026015c15a812b03e201a4239875a80af1e840088055015a039c054809d0d01015600887a1073e083c02a81df08dd015607380e90b1e02c430c401180aa00443d080e90c7e03b42e7812d0396073a008c0e701d2015406280108077084c10181228023004407480550c7e1e84073861503a603ac2f780dd04160e6401d84710332129420b812b00d212ec0aa81c9061206042a08b2500ad00ee07580e900aa17bc07685cf0076004c21a862080af0f541d984688077004405380e900aa18fc073861503a603b42e78095073e083c06e8057060201dc04381c908d600ec22182b50c661cf40da81fa810f03a407680550b9e029c02b8301002218fc073861503a603ac2f78095041e037410184bf0302027c0fd807100ea06dc0da86370c4e18cc0ba83e107da051c1d6407781d203b402a85cf014e015c27585ab060218fc073861503a603ac2f787a10872021c0e4809f00ea01dc06786370ca212b422a8068810f004407480550c7e039c30a81d3012a037401d808703f606dc0da86270c660f841f680bf088e0eb2043c0e900aa18fc3d0809501ce130425d873d039e01a41e3847f07c60eb201dc0eb01d201542f7817702f618dc31981d1017d004605380e900aa18fc3d080e70c2a02bc0e980ed0b9e029405e83750692021c01d806909120344008805709d6034c2d5872c802303ac07485ef01da173c00a80110d4e1f9a069c08701d2015431f80a5037612f4073861503a603ac2f78095079e0e7c10780dd09da0c045a381fb01ca060420b846b0391034607380e900aa031630a80ed0b9e084c10180370072048c317403b81d2039c3d080a5017a0d242bc80550722080c01d864d062e12d42058196807703a402a80a5017a0d1432780e70f420d242bc83750c7e06ec25e80a70c2a074c07585ef01da173c06e803b01aa18dc0e881c90302132c270856700ae005432485a3048a092c1118284817b029405e808788e20e4410180e701d21e840528055010e18fa05ec0e900aa18fc0dd84bd014e039c30a81d301d617bc3d08095079e0e7c10780dd093a16cc2dd85bd0b5615240bb818102f618dc0e4863303a201a41b284ad0afe10e4183853908d5029e07480550c7e039c30a81d301d617bc07685cf0f4202541e7839f01ba0e141be829d054215e40e783e907ba0f9405281c3014e12742de854902ee060431b81890391029e3d0839101ce03a41018471010f11d425a806880ab1e8402a8087014e066c05e40a781da039c3d08055014e176404a84c1097a073c34a83e50d1600bc39c408781da039c3d08055014e176404a839101d2080c094812d0a52073c1ef83e7010e12d425b80c388161232043c0ed01ce1e8402a80a70bb204b40e7809501d204a429483e90d160f9c2ba80a503720f3c07184330b76021c06240bd81ce1e8402a80a709d202541e780e9017a05dc0c0817b0ce6072433781d100d202fc05285750a7e10cc2d985ab01860d84347844f07a5030e256843907a502fe04a839f04160e6422184250972129205ec055037203742658b2f07ee02f43d08055012a0f3c1d1821307f20ffc0e740bd81da039c3d08055014e17640dc8095079e03a414e82a10af2073c1f283e9014a14a401680c280ab03ac2fe805503920c2425f817d017a03b42f080e70cfa1e8406e81cb0dfe04b415080bf01a203340ed81d7013e1b3406981be80ab0e7c107846f0f4210ec0be8055017a03b42f080eb0bfa039c33e8095079e037407482b5025601a425d81cb0dfe04b405f854906f60c1c2de86fb093e108c381417d80aa02f407685e101d617f4073867d0f4202541e780dd01d207e40bb818102f606fc0e486d703a201a41b2817d084a10a405286fb069a0c1c24f826f0b7600b4017857f0d6615e415083e90dfd05f607585fd030207240bb81bf073e081202ac0eb0bfa0e7c20b805502ee06040df82050391015607685e100aa1acc09480bd01d617f43d080dd02fa0e041bd8309057a0724043843b03f505f607685e100aa1acc07585fd073e0e8c14f82490de902761cf820f08dd015620b80bd01da178407585fd01ce19f43d08095073e083c0de80a5097a0d3402a81f7025a1bfc23783e903921bdc184829d005e0144070850b019e13ec04e4055837a02941a680ed0bc2039c33e8095079e0e441d1817d0dfe0fa437b829d005e07cc270856300aa09cc01b803b031907ce07685e1012a06f4052817d0dfe0fa437b80bd0a1a03120bec4bd01da178407585fd01ce19f43d0839f041e03740be846f039106f605e80ed0bc202541f383ef0dfe1bdc017834b037a143402841bd81da1784150812d012a0f3c1fb83f8831b092c14a86f8817b1e8404a81f303ea070405e81bd038a1acc36b870307ce1bfc13f80ed0bc20a8407585fd073e016418383090df606340e4427f81da178407585fd041e084c00981030d3d09f62b0827283bf1e8413f8095056a105c1e780e701d203ac0958069060a039c074860b03be0d7c1cf820f013611cc1a0827d092d09fe04a82b5082e1e841e7839f041e039c07480ad016204ac034847906ba07540f8861b0376039413ec5b30b56085e256843908d907c607580e90609055607380e90f42025415a812b00d218540e984e9082e03740cc853f03421094319817b165e)) (q (ReplayFast.packedGroup 6 0x684181c0210016032c18184d2867700ac19d436589ee02121b0c6db14250d7e1ca838d05560cd412c435d85ca06dc365435b87962c421acc9fb08c6284a1abc0b900f2050a1a5c3b314850d260ce83230bf20b6c11b82810aee1c7c27c43458766262a1a1c241000e1a9a19dc33b03ed0d06087810481eb147c29a80f4867b250c1d789468677099c356429194fa0ebc540428985220a2402f42f585ea0a4411b43398596054c072852d0ad2000c15b807f027d066e19185710abe137416d819a86631364167432f817601ba041c14f01760acc037809901050576075820b01d2083c0ae806e863f057c0fcc1f901f90c761df841e86372a141d78a88862f043c2cb4309803a22fa183c52b0a190c1605c807d02850c0e28180b8810f021c1104301833a273200bc459002d0b3e2b88553037d021e04382b8859b002c26442bd821e07a2135c00b04d5005e1c1828d002d0ad6014832315cd038e01480e2845313741148250854306740f4853115e50a7e04280b102850a7650383af141504260cf810883d3009c0f44215804e0852115c22b09b90a4e54d83af153d0a161da8a9c840f0b2c103427f803a009c45c4279876a2302139c3b5122109be00e810d15b9097e1d7891484ab0dcc06c4245938a0ebc4e040198032249a118c3b5147908b61658370844b09c400d86ba842f006c26c4215837606740fa4207845a089c1cb4205833a149c29983d715b103560a980d483f7006c26a41f982362b620fbc10f0a3a149c2cb41f58a4e041a0f9ca65075e29820f8c9af033a28820c2c0fd030a03e20f7c1a1095507ae00684c883d3067408341df876a270a0edc0f903b303f40c2810283af0ed453141d5848204042c541d380f22be20e8c3b510a5073e1da8ab2807300e4003869a839707a406c41c989de27ca0e1c6ad0a3906fe382821e837b0bc411a41bb801e135207bc16f01ed06e607f80f0836f2bdc15b41b580fe050a0cdc62908890666013819d021e065e2ee815f0b41064e14583a0831b07f4104820702ea11820c4c3a905ce0c3c160418184be0a8c118417f894a0fca0bec94d02f70ecc4a2417792620ecc49a41658aa608820aac19d15b104b607883c10a3504ae0f584b482530edc4a640cf8a3e14d406740f582a6033a072c5170a9615ec078821f078a107a071c323049d035628e80d38a66033e06780f081a30ed44a240cf81fe1c4c09f40c582de0522061c16d029102fe2b88553056e089410f40bd832a00ea057c34f06ae0972056c0ad0ae21372056c02909b102a6197806304aa097a053c34f00bd02960a980f10143145c2968af2813f009c0ce809d8aae2bca04dc5330632154412e82610441025619a8010810f0c640434017802e097a043c26104b901de012827880db07141374069869a10f2031c3cb0429015e0c9806c80ab10540a6403b882a052a01cc241043d005619d83890671004e188846e80230e4407380e9040602543d0803900d2004425a84b7078e030a008c0e701d21e8401c80690022004c05880ad012a00ec00a831f06f20dd402a80eb0bd2060407685cb097e0f3c06e812b078e11fc0bf83ad0c1a0fb4294803104e615940cd8056807711c409540158f42004c0cd80e701d21e8401c806900aa004400980ad01d602c42f48309097e02541c882030076018c29481b7002a0d0419f861b0c1a05fc25a40158b7a0f3c07380dd01d20e1c24e80150c35018e07480ed01ce172c06e8063070e0a74150860d07d2185a031c0e701d2018a01dc0550f42004400980ad01ce03ac07480b10bd2060407685cb097e025406e80570a5200ec031c341067e186c1f7860c80771e8407480e70022004c05880dd00aa12fc05680ed0b9603ac2f4818100ae14a401c8069012a0e44101803b0c360f841f686470969015e0db81290a9100ee02a87a10022004c05680e701d603a405885e903020c2407685cb097e02541e780dd037612742a485bb025a04a42bf86170a520a741f4860c807301543d08011002602b407380eb01d202c42f48181061203b42e584bf012a0f3c06e847906ba075401c861b068206ec24e85bb0b7a15fc2a4829d054204a4306861707d214a201cc01303aa00441ae847900aa1e8405680e701d603a405885e9030203b42e584bf012a037401c833f0c1a0f941f786170a5204b40db85be807302543d08011002602b4058801503aa0d7423c805501ce03ac07485e9061212fc06e85430b56059200ac0e901da039c2e5829d054218341f28616802700443d080130152163400a87a10022004c05480e901da17340e5864100aa163402b8037007200ec316405781da03a42e682a1025a018a00ac0ed01d217341cf83a3002a092431d401381ce10d432f805500221e8404a858d01ce03b42ea801303020c241e780a10b2a015c0e5867e80af0f0c2dc405580221e841cf820f01ce015405480ad0d0211bc00887a100aa02a405683a30426015c1ff85ac80af105c02a87a1002202b405480e70d0207c404d81c5068602541e7849f0b6616ac07482b5025601a4239835d073e083c02b81ef042d015e20b80550f42004405680a901ce1a040f8809b038a0d0c04a83cf093e16f407482b5025601a425d805701ba152403b81d9037d01de25d80e701ba15240ee80f50cd1015e00887a100aa02a407380ad0d02) (ReplayFast.packedGroup 6 0x46403a87d10f16068c181877908b21f0c00784d50a4e022408687ae80eb06bc203820b035201d43c78117010a06ce1d783c90759045e1058213022606cc3cf83af07920fd203ac1a9035e00442248319023207a408b87e70382084403a847b07920e1a108c5af0b62141429a81ef86ae135208bc1af035207a41058213022e0f2408981a90022112418c811901da03a41fa849103a61efc08684f083a711ec2d785b10a0a0efc0fd411780220c641058213022e074a0f4c0110632082c10983af022e01d40e9c1b30f6e043408c83030efa116410a87f2836709c408886b080eb046422480e701d61f7408885a10cc601d42fa41a9833a067c3d54105821a04120bcc00d09a904fe205845a82331e0c047c179023206cc04781e903de1f3a08cc08f02321f0c07380eb01220bcc12a408f835204fc08c80e701d6023c0b98210835304fc07380eb01220bcc1db882e827f04fc11181b2827f0a5c11f813901ce03ac0d9808f012207a40af82db027e0b1c15b85710a6a050c0ca8257012a0f2c202842103cd04fe09c80e90416080c075806f029e04fc299856f05760c640d441b3873e0e4407380eb0366074c047429782720f0a11fc7ed03d208fa04ac3910129095e1c88399066507a607380eb05ee02420c5c1e903161f5212ac3b70f9d08fe40a83b3101d08463fd83b30fdd07be1d987c683d3062c3ec823f0e9107960028adf0c7106be1c88399066e06ba0e9c17305f10706109820b022506be008820b040606ba0c5c18b0ea608f43f741a9835200420ddc40f029106d60b781a581f604c407e408589460d4c04284a6818b103c0624187826e01820c0c1e50126035a0b4c1a50421055e0ab89b107c229b20abc15714f60c9c4d9415786460c844dd408585a602120a8c1870de5052e0b4813b82ae0522093c409029502d601083c0816302c44ce899706422652058ca01064e0c944fb40ad89e60a5a054c4150585020e05780828137103c0b7845e8133010c12a8046810f10540a44085880e0b0a041c30b0301020600f8269049d01fe192830280e30b2c043406d854a0d7a02cc3cb0151014625e806c808310340624039833a009c01c81bb0a4e0b8c0078b3b099a13d4299831f053d00e601c80410692014402c83b315550196202807080b301940288aa1033a0d741658a9f080a0164038c3c70a210196028819d155a0c941f18aaa80a301440328aa5033227ea032c3c708062aa407a89fa80b32a6c0cc89f880a3049c49f813900a60ac400a807105ea048406c8aad004e0c940d081e90cfa01ec03e86ce808301440ce804080a300e45384041864600a402080ad099e0ef42694041864600a402080b90a0214bc2b5814300fe1372020c07b03a500e601c8041024e0ac40be8017051a0ddc1e58233061a0162020c039019a01041e58050808301040cc80270072014420283ad075e2a1c0e0888680a30674013803900a2021426784d3152214045788325060a07a2028c00711160674013805103d214cc0da40418072010454480270671010654180b1150100e602081270562019449782b100ca00e41e583c902a20db40cc8aca8073026c0f780210072008400580030a2e02040af80fb01fe03c409d80828103008400584d315e2133427a84cf0a020b1c0658365010204fc1598099029e0cbc05a41ef81ea0ac4032894b080605460cc8948813703d415880650136049e16682cf033a020a04dc9470332100c4a14065802e0a341bb83cb04660bac02cc35f0491010603289f28073002c26684f50006145c2678b09059a154c2b880cb00721aec13082b9056e087c18c82dd0536095c1408041007e046c09380f901fa03fc0af80ef01e20204018815100b10196013806507920c6c3028527057a2a12032c09b06722a240f780648637066444341ef83320c6a04dc19d033229f41e4840315020b2c04d4083801600842698af109ee0b1c065808283d30c9437481ef167502ce0ce81410a5e2b5c0f44083860602cc041814087f3046c0af80290db9021e2b88553010d026e0a98afd01362bca1fbc01b06ae085a1f9c4a1163d0fbe1db89ce87db0edc1f5c3b5122d0fa647d8379876623ca183c48715150b260dd82048383001c0424171876a271a092c4d503ed04860b8812101f904761db8a42819b1b4c4fa4051864a15bc15c82c907fa009c28280b9016e0de406580cd00fa07ec2cf85a1024a070408e830700a10f9e0a1815f07b90f9608d838287c7058c2424089804e02221f0c32514e50e16165838487bf043446e43dd8bce0e0a0dbc00b004a1352058c2e5059606dc2b6408585ca058c2698b3b09ee2bc404280b10d9507be03c81ee87af0ecc50743d581ea27321e9c00b004a0e821e8c19f0016008c2ab86ca81eb0b2c07a82ce86670ccc00843c5868a261a1e1c39f07320b640ae433587320cd21e0c0cb01710efe29a8356877b14045788304870b0e1427143b985960b3a1d0c321072f136459d855f0c550e36134810d077906fe16581be871300ac0cf86ce870f12441fa41ad89b6066a04ac2030732082c0d68094870b0c8414086a48707009c2a7438183421b2c00580210aad0df63628ab886f7290c1d98a3c86f3009c19281a307fa01ec05c4377851a08da1b2c0210016032c1b284d286eb043c013859c86e30ecc4e1436d864a)))) (q (q (q (ReplayFast.packedGroup 6 0x10620d7c1af004e09120d7c1c1035e0a740018517035606d20e0c899075e225a0dac25f122106be1d3800500120cf400b8290835b133c26c85230aa61c520adc15b029102661008098835702140d4c591083104ee0b78059834a0ea409d805882d305a459a8167005d0646147803083170d244fd4185804e007445e4099826e026206bc26501ae0dcc11b417581fa06140ed820102e9062600280d2830f07fc0814181876626b2069c00309aa145c0694161876629a2044c1ad01110426015810882bb0ca4018415b823205320acc173012d052e00f82690685021600e808481d700a40754069838a01a20a3c02b0681041600f810480c30aac03040c1881a0302088c111021a043c4564127861a0abc0184073876a2b02034c069069a01ca02ac949115e09c449c4041808205bc02a40cb89b215542af80cb017d031e0ad812705ae091c0378355018d04464548111125905162a8856f037d04fe20682c4808f002426a4045808a072c0234093882a05b402a814880cf05cc0338092810f021c02ac0550233071c0f081a5023104d60ac81688257099c575824e8233060c017411782be0d9208ac4d90771044e0ad841a821703ec1fc80f881db0dbc1c9838b05a22cb2075c3230aba15bc11440e9876a226a073c02b004e0c2206dc0c905b6025a065c22f05660942062c40f012b052c062816f036a053404a80fc81830bbc05ac2c5015f0b0411b84c506d20d3c1878030815b103416182c106520ba401840a3828a051c0f3408f87962cca025c2350122028c12440438086023c025405785ee05cc049805708b5004e1d482f3002606c2016c3a9005a0b12053c01b09a5027e0fe82090245018e03188b70222266204ec09b13e20444465409b821e043447a4095838e078c017408f8552061a00cc01b003100fe15182f1051a0a2c15f80af007d022e4b4895f02a6263a03ec07d12d5021608681348107060406d407381160302031c10d021e230a02fc17305ee08d407e836f07160c4c09f812b08b901761e5801680b305340a481e1038e00ba026c3a904860bc401640018002020a01fc001015900ee00082888067000402c40318002017a017c00100b900b6000823706d213141608189014d004e0b980fb08b60644213801280230c8408a4001889204640178011005a1164000877b00161d9c2678b0901960e7c1d182490ea60134018400182321f84000826108920d0c008802d08b203a4075873f010a1aec163806f0e8e053c137402f805e1d12018c5e3007d00be3f081190002098422483430f3500b6224802d0fc2000408c82610e9a0d0c3f7402d8892046400780010fc209840c586a680230e641d1827b00031f8408c820b04261dac00087a10196044c01740018ed600ec0008119041e082c1098203005a1dd422c820d003a018c3c883190e1a0b8c008402d807600040318811000200b422c877e805b000408c803900760f2c12e8063011e0e7c1c882fb005a0b9417187fb0f86102c04d816f043100b6000803b0796097418c876b003604640088b3b000e1d32008c00f16750006000875f000200c408c81c1005e00cc016807309b2133c2af8ad70f262bb418c8011032a041c08687868067000413487928063007c3c9402f806200ba016c0e901d617b407680eb0bee00b42e4403181da039c07480310c1a00b42eb403181da039c07480330062172a000c0010ed600ec0e0809d012a085c2af80e701d2027c134808106320c8c1dd8247021a1eca04fc0e901d620143d88225047609ba04ec0010ed6085c2af801b01d203ac04f806f029e09bc3d8809d0f7a057416587b301521ec4055c3190101027e000876b042e154c00d803b073e0e6416382d9082202ac11082691012043404f853b0f8902ae35d82690f61027613486ba812b0ebc1f940018232001c0e0809500021cfc0ca80e701d209a42ac8119000e04343a340958232001c3a8400181da021408c800701ce010c0228281000209a439f40018236000412940858232001c005874280eb0c9c181402f81da039c07486650c0e00bc2e9403b835e1dac00e803b023201d404a80850efd025600583f080eb01d408d80fd02de20bc1d9881c810b1dac01d80ed01ce02ac22c87f7003a046400783f0807701d40ca80850076053c04a87a10232068c04e80070eb502760d1826f0ee102563df81a30f0d02160088391066901d604a80750416080c0d5809d0ede1dc43af819f0022021456c811b016a14cc5798762813b025403a809c81bb0434150409d8416080c0d5809d0f4a20e40ce8117021a1ef204ec1af0416080c0d581190022112418c820f0416084c10181a902160c0c06e878108b21ff4007809d0f81042e3a28119000e02743c340dd82320044224831901d6074c08b8211060612f424a810b08fa037428281fb016e02e403980330bf5037608c80dd0a4e14cc56c8b2903ba05842c040958416080c0d580110632046407680e70fa206bc3c5876503460c0c3bc84590f86003c0fd852701562b6203ac0950416080c0d580750eca06a40f7875e83eb18140fa41ef8ee200440428ad9023602d429981e98c622ca205ac319023203b40738505016a010c3ae40858232004422483190109045e08c801108920c6404480858a4e14942828af103dd01d60d7820b040606ac00884490632) (ReplayFast.packedGroup 6 0xb6060804b02ee012c01680d3145e00fc4b340d380962774005818d11b9012e060817d018200b402589fb1426034c01f895c81a700b44fd8033142a0e044cd404b81a6012c085803f12a6008408b800510a9045e0d084d309aa2bc429383e6821700cc01f898c809700b4025898081a7042c08b803301822b4c4e7800b004206842698af115e6034a08bc3d1021600cc1d98ac28217030401680df9556020e1d98a9c807f0bc40ed84c5037a2ce41d5828b007e020c0ae40d5821a17740af872481a7068418186cb0632091c56740a5834a03ec0c3872081470ecc43f408b8766227203ac16114c5014e4af846312b500be0b3816b01a600bc0e680a2805b00b406081dd00ea0d1401680c10496014c00a407580ea00b2029c08702f900ee46d804d162d00b60608053005a05f4045806500761044052800b0689029601283b314d206b4564408b869605f401d8345036e042a016c053005a05f4032803b0822298c0458abc805b28f4029817d004a00ec0168a6513ca25bc0a980a4805b00ec208808b01be04144c3802d05b6092c0db80d5141a058c1b2801481bf10441d683c71579022e012833b035a002c4ac4053818205f409781230116014c12580df00972ce417884c5052a0dcc02540df80160ecc4b9408b8246002c029808b03c60d12045c0250116045c2a8855d0766037c4c8408b84960ecc0458b390502077c00a408b92be022c09e4083862a020a097c34b00a5045e1d981168247014c1a583b302922b4a08bca1901aa2b52085c3b31426035456740df85e208d459c82390502087c0e58250810f02d404382db022d035e08780d68097131402540998262026201fc03f1671034e0d38168818f037c21840a58016034a04fc3d7143101d6043815f016a024c12582db002a261c1b2894480a701d41258087016a0bb417380c704660a541ce86eb054e0294043816b082a014c085809f024604bc0bf410b81f20764104813302fd031e05a82e7010e0294043816b016a0b9c20a824b00a609241ca810b01f207640998209018d042e1248395013e048c09780c7894a0ab2057c10d009902960a880c680a70ec40294075849628f403a82f1046e0a0400a810b03be283c07f819d05e202bc0528ac483bf143c27f855b02362bc40f44075947a092c00a898700ea03040be4075833a01d4561416582ca2124005884e82cb00140038924828f067400a40b3821a02ca050c153014104d61268ae5044103de188845681e709a40b2401b8036008445440a1814203ca077c10d0a75036607f80f681af147429380ef0b22051a03cc2e11675014e1e683ac807710440ed40159356077c09a803b03de26dc02f80c5056200544de80790056035c02989d080f3031409082f501b227440158053864207c40298953072e067c33e807900f61bba0f8c9a512a20c840158397000e21620f7c99b137a07bc02d833b139107be09a899b0076031402d806507aa268a0c4c153031104d64df8135007505260cf802b07121c7c1f841358182016e0ef89b680270bcc0094049882605b40a485a880770dc44e74031882204d4017803106560b52018c2ed05ce00c401d811f00b601220dcc9cf076e26da09ec19f0372057c09e852d0a5e145c56b810981e2164408441b981f603f407f811b01e2148408440bd82a606e2054c02b04d204343578107017a02a20f3c15305962bf205fc2cb017d078e17880ae817b053c05e41e1805606b202cc059162104ee09d8b02827f196c0fb4013881a06c40b98013027e117c1d6836b09061c8a057c407015e0a620eec41503b70bc4057824283a70bbc05a41cb858e0c640e54149823205220e5c2f1057d071e00e810d0e2100ee173803a81230434392408381060242000c40d0586000409f40ad881a02b419682c283230a1c0c840b5882a02d2093c127033a068c51441279342067c4dd4045808a049c11941c584e208720c0c181135107060d1807e82bb0cb40ae41b584ee09d401841ab83e2068c0cf899e82030404268418f921e0ecc484418d803a2b7c0d54183821a007428f8598820725ec1658974815303cc370851d058e157438480a8817f081c26c80be809b040c026813b11b904b600580e48207013c48f40e585960b94245404f8766244a026c8eb009a246c1d7891c809b233c0e08153038a0134080804f0d4614b407282cb121a0ecc47b81b5108d013e32e804d809a0b1c096404d8382233c0e2804d02a603c428d8af115e6013c1d482c10482040c17783b3108d013e0e088cf038a0134120804f025b070446781c5009a054c078851b0b060c72027c2cb108501360a9812d01e214742a883d9009e04e4486804d11ed040e0ce88bc809b0b1c1d482c30582057c07d80fd05de013409882c7020606340c1818f0b6a01ba0e2c3b50383071408288cd02a607040a041c5919a04140a9852d0a2e03c407f81c51202042c46041c591d2233408281530a5a145c07880ff0a5e2b5c29a83a700e2242401988c11232177c1c141c1833a23020dac2ef005906be25e84bf0839032e065821b017d04160d78293053a070428e8527020a06d20e0c1af052607cc0e08269036907062a881c1035e0a4c01581f30d5a087411e8290820b10642c88104838709a401581c30d5a03fc29380f902360412055c0ab0585070e01582690386)) (q (ReplayFast.packedGroup 6 0xedc00f83cf00ca010c58c804d020a006c0eb404394d2247c00d8ace803f0f2c23889c91356231401a801b830601c200bc0a906f5004600880170036010c00f404b82c22a52021c16300860584515808111fd010e54c803f1471007e0088a028037006c00bc01102ee2aec00b80c5003d005e4df8017144a020447840178346009c00b88d90112210a00bc10d0bba057c3958a368023005c021806b002a004403d802700960c940458385009e188c0cd82390a0e147c26d812b012e0c940d1838303f202dc08d81670176014407c849301fe0b1c078814f161e01ba04bc3e50b6d022e06280de8097031402581c3124101ee00b8011008601ac03d808b0152013c46e408b945e0204482407b802a05d401c810b00be02a40254011808601ac0588015002e009c0bf80c5013e025c0cd85070346022c08d85b701720264468895f002201ec10b409992ba0264467409780d627ea045c38309b6066c4fd406b8036010e03580c500860334045801501ce0402045c06b151a0314097406b8086005c0e4806b02ae049c04588f701020e34511408b94e60e3447e406b8392010c03580150116241407588dc8117025c0408a2e80d7010c00a8a4501d62ab2021c043018a033404580e9018a01ac1f48027023901ae1db806b07d503a606281b881170314048808b151902460c68920811700240454043802e0724021809101d20c9401381a301da04cc46a81e70136035447c4133821a02040c685dd029621c2076c02701da08c4044884481db020411840e981d2268404088bc81d309e404089a28123010c048802701d228a409388fd0136037406a8a8e81d32484086818d0bba05cc098409190c226ec07688c88087024402180e902d2289a074c027076e01ac46f88470113011c102406b831a00240744043936e0edc46380ed10bd005e0218089002e00544f38a6b14ae066c26d81a300d623aa080c0c502022a2c1bc811d83460c9403585270a0a15bc26a80b907fa032403d82db0a1225e2080c0c501be025c1f64091825e2a32044c04314d6279c04480270346292c475806b0a4e011c4404089818a0602021c17b0086006c08e8015004e02440d1810107be0222080c8d710e628b408681008123005401381a1064a05441a4820505b6141405c80c911ca02440ae411d8086006c00a8a4506922ab200dc28d0035025e0d1806b0266149a048c09702be0242021c17b14d606ac0c3802700860474293820500d6234a08ec3250a0a15bc26a80b907fa032403d82db02b225ac0238850808704740138325040a14142b784d501720ff4064807b05b6010c4b982e112d5010e021870f012d061e42d89a7117600240e3417b839205ec0bfc01513f60d244ee417b86ee0b6c4ea899302a227aa085c985038622d204cc2e50021007e08580c501310046134801f0021033627780cc80db01b44ec408d94362364046855306a105de27789ec82eb278447081c3146105764b688e502ba21f20b5c8b3010226320b4c08111ed047608e8a2682c703141be4161807e28da05ac01d0169057600e810d03e905461fe86e90ad6057c56b83dc829705cc0038962827b15ac56b81f8826700a42ae856f09aa08ac28740eb81d60812098c009001e215a097c3b715a5026e0c2809b032d048e039830680d7007403541178c0a07da085c6c114f1041e0628073876e01ca076c009031902661db8ab8811b060c46c405380a6255a030c16d014a16da00bc0c5002e0ddc14683ab0466056c186816d011a0bf404c845306ce018412c40db93ea118c4f8406d807e27da00dc23300da0dfa00cc01b003222da033c2f300ce06c206ac3c90805034e0af80da8183057c08940bd879206440da825a816b043435f408b8116229a041c10d010502a601f824b01470d2400a4043808603e2043c02d11ce0cec485403f805a280c1258015005200b401f81c3040a021c30288b100be063a043c1c3005a210a01ac10d003a060c0fb82710b0e139c01a83da80d30194553403580d200d2041c6010e6d01ae0868106809f007c190826901a61bb40084045805a28da01fc02d14b900c650583b3142d00b601882f1005a0ddc01882f101d900c6060806b008a013c01f806b082a00c400a8083004e224c4ff8983120e001c07740839316020c50688d1029621b2041c10b03460c9c1c6891e809f00fc4f4888312e6001c0358415008a296401580ef11d900fe36d806b008a00fc043806b082a039c041800701de013a041c083108900fe4b8806b082a00fc0518007005603bc1d988e8810702a40414099823e026407c4031882a00b405a81a702b6059c0184045805a064c14680b506fe0e540224081803a0352035c02d01020a3400b837707560bb4022832900d60962040c37b078a02f408b8aab139e29a4569819d064e020448f411782c600540ce80270b3e046c0ba40bd822e00540ce8027017a2b3c50980dd123d02f60b186cb0a5a145c2cf811b076603e450480bd157d045e0328117155629a4564833b1425045e1d9808308c62af2085cab1158e248c0a588a68127024c43640818102156c2af850315e20fda069c26915d60202049c33b1141021e1d98986805b024c043802d03a62532049c17b010f00b4020809301a6273c043898a81a7024c02083c5010e0dc2025cab107662a8a01fc3b314a5) (ReplayFast.packedGroup 6 0x4c00c886b005a001450188cf1336029c0ce807f0a062bc457d802f12b9004e00d80131429006e00d8029144d006e0148933006200a40168a1f003600dc5198a2b011a090443a401b805200b451b8029143e2374011810d0bba0dec0b9801b006a035451f403790ee001401183a1145a235c08681e48063004c5228029805200c404088ae806300a4009894e8053004c018802902be067c0118081028614cc32d88448063008c5618921021a0794452402f83420c941fe814301a602e2009c02f00262772017c02f0026289a017c013126600bc0098065147e00c41bd40358046259c00581248063008c02f8165024900be0098045002624cc009837b0816015c50f801b9482259c00580271345004e009802f125622ac018893d08e2019449b801b127500c6455810d01420674494402f802627cc00988f700460434444865b0a3a18e453f401b833200d2009c013005a2504009892f0026006c03281111272212c02a81d51289006e49c80f51295004e01680230036004c01f806d111a00140178065024a2a4a017c02d007e223403680230071004e00d8013005e019401b800500461354018403780462194433886908c6099c04985e500be002c426402f8036008c0178005014613644f183b913f900be05188668027006c0118013006e019401780148027008c00980378cb600c2009c0a9002500be1a48199111d006e016801b1406006c011802d005e019444a813f156900be011802d006e225200dc01b004621ac00284d5040a266a00dc0230036196c299802902be050c0ce802f00ca008c32d851d00c618e44e1401b804600a40af803b1146023c00d885c807703d439b883e8073062454b403783122ada018c205002900be011802f0312196c2998301028500be4518737108900a605280fc804f008408a4013805a21f444680f51121003e206802903060b1c2af80aa800308c40008017002200cc00a80e70592019c004c3b5130d00062778017000200441258013004e05240078008804f0044125801302620242000c02f050a005c0088121004e1034000402789de009c018808104e500c60cc80811189009e2778031004e05c2018c00f024a2b2a017c4ef005e005a000c3c900020ca419680bd096a0e6c17480f7015900be008806702d5002600481d0803f00b4183401b833a0dd405785a0802f004401681228023004400f83c7002e006c09d837c8037004400d805d0096005e008801f078e006c03283cf002e104c09d8059075a00bc08f80f9026e0e3c140803700ea00e401881c3009900c601882cb026900e6008801f002e0f1c09d8413075a00dc03a83cf04d2013201bc01b0022005c00f83c70276010a00bc011003e006c032805d006e00e400b8047015201741e780650816011c0e1803a802f006c01c80370022007c00b805d00ca011e51780f5155100e600d80470152287a01bc03713b9007e00f80c50072004400d805d009e2a4c01f8a34809f006c008805d0072014400f840b009e017c19d888d12fa045c00e88fe80a3294401f8a1a809f0254036403980a2006c008805d003e0314027803900be014c0e180a911b5014e447897f000e063448140518036004402e801f018a013c52a80a91439013e01c801b003e0044027833b00ba031402f805110e6259446b801d022d014602e80f508e2066401a8904809f011c00d801f018a00e402f802b01ae013c437860512c1013e054801a808f006c008805d14ad00e6508803913ce099c00d801f018a017c01585e5006e218c00389548073006c008805d13f5007e008801b00ba007c01c80471526296c0e18086808f00e400f80110036017454a833b08c6297a00fc01b008e007c0278a670386246a027c01b003e011c19d8074808f004400d804380ba037a00fca110022006c02e89fb08c627a413389e90036004402e89fb0056024c021801f0092014c1a18a0c8087004400d805d014500e600d801100ba0d64508401f803e275a01bc011003601740c580148037006c01b80c5060d00de083801b803629dc00d81ce8053060c079401f93b6118c4ef401b8036289c118801b8022006c00a8037003e011c0218029064606742fc820500ca0b6c282856f01720ae40648159009e00e4525404f820625aa023c01b003e29c2021c01f060d00de00f801b002a00dc538804300520c8c0ce82050bf214142ae82db017203240ac8047149200e44bb404786ea0ad403e4043864627c40ce826d119500de53880db00520c8c01b819d040a010c1c685050aba15bc01c80b70172038c15a84dd05720d1c1b182630fea0bfc06381ed01c1010e5248463149d007e00d801501d60a1200dc01b14ee073c00dc1c90022006c51383cb003e010c02380651511011e04e801f08e2061404d85dd033a057c45e89b50e6e00d200fc8e3003a007c03280831499007e471801d021a29242ee815f06ea269a00dc01f00360724008804f079e019413f804700a202fc43c40518796002426383b5076e01c40828b19148d013e00f81c904fe013c0048876809f13541da81f71475011e469886f0012011c042851d0351007e00d81c9003e0042021c153019e01c200fc01f00ca0f3c1e583b5076e010c58c804d01ba041200fc01f040a009c2a884d50012089c42281c5113d007e0cc8a668037072400883cb076a))) (q (q (ReplayFast.packedGroup 5 0x46006800900ca0044019801501ce00ba00ac02d110e29bc003802b15c216441f840118066051a006c02d001a007408680b30bba057c2ed89b8801b00b447c800d02be03ec07e80ff02360042009c0330029004601680f10a322b5c0aa88bc801b00240168889000e00b40a981850cb10026016800912f1000e01680c50245000600080028017005c00140058022000e00280c506c20014001804100e600140018041003d000e002800300721b14001c005018a05f4014800b0026000c06280048007000c06f400b800a0314002800d007e0014014800d0036008c0058005003210240ad816d131500660128021070a00644c840218032263a005c0250016008454583d315a5008e00280c50069006e006802900060014018801b018a2ac44c1816d02b61024013803d0029006e0188037081e002c0188023003600de55881c1002900c60188049018a260a018c4130046002c13585130ae2154c2cd80370062009a01bc51305960f642c481af04420ae419882df05ba0a6c19f87eb0a8a03bc13e4031818a01a2013c0c5155d00361db8003002a001401480030062003421c8307087200a4002803b004d0036011800b05ca03940068014806300a40028031087200da018c4130046002c2898030807f03145454039818a2ae2001c00302c60012010c40f003705bc00d400d838200e2001c003000a00340628128801b0014062803f000600a4002804507de00340f58021008615c403c82b913160b2c0b68113159d0116022802107dd0116171800d16760fbc021c325025d00fe00280c5000600a40948005007e003420983b71316030c0a7826f123d00fe011800d082609ac2898571076a08b4082835a80070014062800302f900f616581a3027a0e92001c005005200d40018019078900ee204815b02da0f12013c0230076009c16581450a4e00fc0d18325070600f4591403f8032263201dc0191311000e183800b0046133c56b80030a2e09ac2a98571037e0c5c01d800b0046133c56b80030a2e0c5c13585530ae206fc01f84090366272201fc18d123900ee0e0803b15aa2b3420481b280770704172803986ca030456840358052001401a803780920f1201ac4130016008c13585130ae2154c0188307037e00d44e5806513a500d60058027159201945674031804604b4172803102be0d944e68065139100c658e81191669006e0dd814d029e006a017c10f0985006e0ca801a80530014062807480370fc4570811b01b10066030800480270094141800d09b2032c03b40058032004c0028023044605e4102805a803308c4002401381a2001600d89f30036277400d892f0036) (ReplayFast.packedGroup 2 0x4401688f911c62104032800703c223d2007c033005a071c0038885001e21ea00ac009002a071c003802d0102222a00ac02d11ed004601688ee801b002c016800d0022005406a8017016a00640a0852d0a5e145c56b810914e1006601688fc802f04e4008802d024d00560088139005a049c016809d087d)) (q (ReplayFast.packedGroup 1 0x6016800100ce048a003c2310002019c039400182720004003802d13e5001e0168007033a067c00989ba800f00340a9800b081a002400a8033001e) (ReplayFast.packedGroup 0 0x5000600b40008007144d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16982 : (runProg 6 (evenMask 217) (s16982,get4 s16982 0) p16982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s16982 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6604,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1645 96),(R Z7545 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2892 u116 116),Z5053⟩,⟨⟨(R Z533 u9 9),(R (R (R (R Z6844 u55 55) u68 68) u98 98) u119 119),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1977,(R Z7784 u116 116),Z1977,Z1977⟩,Z3133,Z5265⟩,⟨⟨Z1005,(R (R Z7010 u70 70) u116 116),Z1005,Z1005⟩,(R u48 Z2248 48),Z3445,Z5744⟩,⟨⟨(R u32 Z1432 32),(R (R Z7373 u55 55) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2466 48),Z3763,Z6166⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6664 u116 116),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7696 u98 98),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2978,Z5083⟩,⟨⟨(R Z591 u10 10),(R Z6876 u68 68),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u48 Z2050 48),(R Z7806 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3189,Z5371⟩,⟨⟨(R u83 Z1191 83),(R (R (R Z7033 u55 55) u70 70) u119 119),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2312,Z3517,Z5816⟩,⟨⟨Z1485,(R Z7435 u77 77),Z1485,Z1485⟩,(R u112 Z2484 112),Z3860,(R (R (R Z6334 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨Z326,(R (R Z6722 u68 68) u70 70),Z326,Z326⟩,⟨Z1834,(R (R Z7727 u55 55) u119 119),Z1834,Z1834⟩,(R u51 Z3007 51),Z5144⟩,⟨⟨(R Z694 u10 10),(R (R (R Z6940 u70 70) u77 77) u116 116),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7838 u55 55) u116 116) u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z5502⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7154 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2351 48),Z3616,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7474 u77 77) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2645,Z3881,(R Z6400 u82 82)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R (R Z6792 u68 68) u77 77),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1924,(R (R Z7754 u98 98) u116 116),Z1924,Z1924⟩,Z3055,Z5203⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6991 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2203,Z3335,Z5662⟩,⟨⟨Z1363,(R Z7343 u98 98),Z1363,Z1363⟩,(R u48 Z2407 48),Z3672,(R (R Z6044 u70 70) u77 77)⟩,⟨⟨(R u96 Z1599 96),(R Z7521 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2769,Z4854,(R (R (R Z6554 u55 55) u98 98) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7553 u55 55) u82 82) u116 116) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2928 113),Z5060⟩,⟨⟨Z545,(R (R (R Z6852 u55 55) u68 68) u119 119),Z545,Z545⟩,⟨Z2010,(R (R Z7791 u55 55) u119 119),Z2010,Z2010⟩,Z3154,Z5278⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7016 u70 70) u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u48 Z2261 48),Z3452,Z5749⟩,⟨⟨(R u96 Z1446 96),(R (R Z7392 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2472 112),Z3823,(R (R Z6296 u77 77) u82 82)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6686,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u51 Z1782 51),Z7704,(R u51 Z1782 51),(R u51 Z1782 51)⟩,Z2988,Z5100⟩,⟨⟨Z622,(R (R Z6887 u70 70) u82 82),Z622,Z622⟩,⟨(R u112 Z2065 112),(R (R Z7812 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3210,Z5410⟩,⟨⟨(R u32 Z1215 32),(R Z7073 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2326,Z3525,Z5864⟩,⟨⟨(R (R Z1513 u77 77) u85 85),(R (R (R Z7447 u77 77) u98 98) u116 116),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,(R u113 Z2508 113),Z3866,(R Z6344 u77 77)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6737 u68 68),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z7736 u98 98),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,Z3029,Z5152⟩,⟨⟨Z724,(R (R Z6945 u70 70) u77 77),Z724,Z724⟩,⟨Z2141,(R (R Z7844 u55 55) u119 119),Z2141,Z2141⟩,(R u112 (R u96 Z3310 96) 112),Z5507⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7163 u55 55) u119 119),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u48 Z2362 48),Z3620,(R (R Z5990 u68 68) u98 98)⟩,⟨⟨(R u96 Z1548 96),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2713 113),Z4742,(R Z6512 u116 116)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6801 u68 68) u82 82),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1931,(R (R (R Z7764 u55 55) u98 98) u119 119),Z1931,Z1931⟩,Z3078,Z5224⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6995 u70 70) u98 98) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2218,Z3385,Z5679⟩,⟨⟨Z1390,Z7351,Z1390,Z1390⟩,(R u112 Z2429 112),Z3697,(R Z6084 u70 70)⟩,⟨⟨(R u96 Z1606 96),(R (R Z7529 u82 82) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2776,Z4904,(R Z6568 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z6638 u55 55) u119 119),Z146,Z146⟩,⟨(R u96 Z1654 96),(R (R (R Z7557 u55 55) u82 82) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2936 113),Z5066⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6860 u68 68),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z2021,Z7796,Z2021,Z2021⟩,Z3158,Z5303⟩,⟨⟨(R u21 Z1105 21),(R (R Z7022 u70 70) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 Z2280 112),Z3460,Z5785⟩,⟨⟨(R u96 Z1457 96),Z7397,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2476 112),Z3830,(R Z6314 u77 77)⟩⟩,⟨⟨⟨Z263,(R (R Z6696 u55 55) u119 119),Z263,Z263⟩,⟨Z1796,Z7711,Z1796,Z1796⟩,Z2993,Z5114⟩,⟨⟨Z634,(R Z6925 u70 70),Z634,Z634⟩,⟨Z2083,Z7817,Z2083,Z2083⟩,(R Z3236 u55 55),Z5455⟩,⟨⟨(R u96 Z1232 96),(R Z7122 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2342,Z3559,Z5869⟩,⟨⟨(R (R Z1517 u77 77) u85 85),(R Z7453 u77 77),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,(R (R (R Z2574 u82 82) u98 98) u116 116),Z3872,(R Z6370 u82 82)⟩⟩,⟨⟨⟨Z360,(R (R Z6769 u68 68) u98 98),Z360,Z360⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7741 u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3037,Z5178⟩,⟨⟨Z738,(R (R Z6957 u70 70) u82 82),Z738,Z738⟩,⟨(R u74 Z2166 74),(R (R Z7850 u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3322,Z5580⟩,⟨⟨Z1309,(R Z7296 u77 77),Z1309,Z1309⟩,(R u112 Z2376 112),Z3639,(R Z5998 u68 68)⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2748,Z4767,Z6530⟩⟩,⟨⟨⟨Z512,(R Z6830 u68 68),Z512,Z512⟩,⟨Z1943,(R (R Z7772 u55 55) u119 119),Z1943,Z1943⟩,Z3105,Z5247⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7002 u70 70),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2230,Z3395,Z5706⟩,⟨⟨(R u83 Z1404 83),(R (R (R Z7358 u55 55) u98 98) u119 119),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u112 Z2435 112),Z3706,(R Z6098 u70 70)⟩,⟨⟨(R u32 Z1629 32),(R Z7534 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2782,Z4926,(R Z6580 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z6652,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1658 96),(R Z7566 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2958,Z5070⟩,⟨⟨Z565,(R (R Z6871 u68 68) u116 116),Z565,Z565⟩,⟨(R u48 Z2039 48),Z7802,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3180,Z5307⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z7026 u70 70) u116 116),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2295,Z3491,Z5797⟩,⟨⟨Z1476,(R (R Z7406 u77 77) u82 82),Z1476,Z1476⟩,(R u112 Z2480 112),Z3847,(R Z6324 u77 77)⟩⟩,⟨⟨⟨Z308,Z6706,Z308,Z308⟩,⟨Z1818,Z7717,Z1818,Z1818⟩,Z2999,Z5137⟩,⟨⟨(R Z644 u9 9),(R (R Z6935 u70 70) u77 77),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7828 u55 55) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3264,Z5469⟩,⟨⟨Z1254,(R (R (R Z7133 u55 55) u98 98) u119 119),Z1254,Z1254⟩,(R Z2346 u77 77),Z3572,(R Z5879 u70 70)⟩,⟨⟨(R u32 Z1522 32),(R Z7458 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u51 Z2633 51),Z3876,(R Z6384 u82 82)⟩⟩,⟨⟨⟨Z379,(R (R Z6782 u68 68) u77 77),Z379,Z379⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7746 u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z3047 u115 115),Z5186⟩,⟨⟨(R Z773 u77 77),(R Z6985 u70 70),(R Z773 u77 77),(R Z773 u77 77)⟩,(R Z2183 u98 98),Z3327,Z5645⟩,⟨⟨(R u74 Z1339 74),(R (R Z7314 u82 82) u116 116),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2402 48),Z3665,(R (R (R Z6016 u55 55) u68 68) u119 119)⟩,⟨⟨(R u32 Z1579 32),(R Z7515 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2757 u50 50) u53 53),Z4779,(R (R Z6546 u98 98) u116 116)⟩⟩,⟨⟨⟨Z529,(R Z6836 u68 68),Z529,Z529⟩,⟨(R Z1971 u98 98),Z7780,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z3121,Z5261⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7006 u70 70),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,Z2236,Z3433,Z5727⟩,⟨⟨(R u32 Z1420 32),(R (R Z7366 u55 55) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2458 48),Z3758,Z6126⟩,⟨⟨(R u32 Z1638 32),(R (R Z7540 u82 82) u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R Z2864 u55 55),Z5001,(R (R Z6588 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z6606 u116 116),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1646 96),(R (R (R Z7548 u55 55) u82 82) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2921 113),Z5054⟩,⟨⟨(R Z534 u9 9),(R (R Z6846 u68 68) u98 98),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1990,(R Z7785 u116 116),Z1990,Z1990⟩,Z3145,Z5266⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z7011 u70 70),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,(R u48 Z2249 48),Z3446,Z5745⟩,⟨⟨(R u96 Z1440 96),Z7375,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2467 48),Z3764,(R (R Z6278 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6668 u116 116),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1765,Z7697,Z1765,Z1765⟩,Z2984,Z5091⟩,⟨⟨(R u74 Z595 74),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u112 Z2058 112),(R Z7807 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3206,Z5372⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7036 u70 70),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2313,Z3521,Z5834⟩,⟨⟨(R u21 Z1486 21),(R (R (R Z7440 u55 55) u77 77) u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2485 112),Z3861,(R (R (R Z6336 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6724 u68 68) u70 70),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7728 u55 55) u119 119),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3009,Z5145⟩,⟨⟨Z695,(R (R Z6941 u70 70) u77 77),Z695,Z695⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z7839 u55 55) u116 116) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5503⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7158 u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2352 48),Z3617,(R Z5958 u68 68)⟩,⟨⟨(R u32 Z1534 32),(R (R (R (R Z7475 u55 55) u77 77) u116 116) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2646,Z3882,Z6498⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6795 u68 68) u82 82),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1925,(R (R (R (R Z7755 u55 55) u98 98) u116 116) u119 119),Z1925,Z1925⟩,Z3056,Z5211⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6992 u70 70) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2204,Z3337,Z5671⟩,⟨⟨Z1376,Z7344,Z1376,Z1376⟩,(R u48 Z2408 48),Z3675,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R u96 Z1600 96),(R (R Z7523 u82 82) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2771,Z4858,(R (R (R Z6556 u55 55) u98 98) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z6624,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1650 96),(R (R Z7554 u82 82) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2930 113),Z5062⟩,⟨⟨Z548,(R Z6855 u68 68),Z548,Z548⟩,⟨Z2014,(R (R Z7792 u55 55) u119 119),Z2014,Z2014⟩,Z3155,Z5280⟩,⟨⟨(R u21 Z1098 21),(R Z7017 u70 70),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u112 Z2269 112),Z3454,Z5750⟩,⟨⟨(R u96 Z1450 96),(R (R Z7393 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2473 112),Z3827,(R Z6306 u77 77)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6688,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1783,Z7705,Z1783,Z1783⟩,Z2989,Z5101⟩,⟨⟨Z627,(R Z6892 u70 70),Z627,Z627⟩,⟨(R u112 Z2067 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3233 u55 55),Z5411⟩,⟨⟨(R u32 Z1218 32),(R Z7086 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2327,Z3540,Z5865⟩,⟨⟨(R Z1514 u85 85),(R (R (R (R Z7449 u55 55) u77 77) u98 98) u119 119),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u113 Z2515 113),Z3868,(R Z6346 u77 77)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z6744 u55 55) u68 68) u119 119),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1871,(R (R (R Z7737 u55 55) u98 98) u119 119),Z1871,Z1871⟩,Z3031,Z5160⟩,⟨⟨Z735,(R (R Z6950 u70 70) u82 82),Z735,Z735⟩,⟨Z2144,(R (R Z7845 u55 55) u119 119),Z2144,Z2144⟩,Z3317,Z5508⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7167 u55 55) u119 119),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u48 Z2363 48),Z3632,(R (R Z5992 u68 68) u98 98)⟩,⟨⟨(R u96 Z1556 96),(R Z7481 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2724 113),Z4751,(R (R Z6520 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R (R (R Z6802 u55 55) u68 68) u82 82) u119 119),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1932,(R (R (R Z7765 u55 55) u98 98) u119 119),Z1932,Z1932⟩,Z3101,Z5230⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R (R Z6997 u55 55) u70 70) u98 98) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2223,Z3392,Z5692⟩,⟨⟨(R u83 Z1397 83),(R Z7353 u98 98),(R u83 Z1397 83),(R u83 Z1397 83)⟩,(R u112 Z2430 112),Z3701,(R (R (R Z6086 u55 55) u70 70) u119 119)⟩,⟨⟨(R u96 Z1607 96),(R (R Z7530 u82 82) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2777,Z4910,Z6569⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6640 u55 55) u119 119),Z158,Z158⟩,⟨(R u96 Z1655 96),(R (R (R Z7562 u55 55) u82 82) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2937 113),Z5067⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6861 u68 68),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z2024 u119 119),Z7798,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3163,Z5304⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R (R Z7023 u55 55) u70 70) u116 116) u119 119),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u112 Z2285 112),Z3462,Z5787⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7401 u77 77) u82 82) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2477 112),Z3831,(R Z6318 u77 77)⟩⟩,⟨⟨⟨Z267,(R (R Z6698 u55 55) u119 119),Z267,Z267⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7712 u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2994,Z5122⟩,⟨⟨(R Z639 u9 9),(R (R (R Z6928 u55 55) u70 70) u119 119),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z2084,(R (R (R Z7819 u55 55) u116 116) u119 119),Z2084,Z2084⟩,Z3260,Z5459⟩,⟨⟨(R u96 Z1238 96),(R (R Z7124 u55 55) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2343 u77 77),Z3560,Z5870⟩,⟨⟨(R (R Z1518 u77 77) u85 85),(R Z7454 u77 77),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,(R u51 (R u49 Z2577 49) 51),Z3873,(R Z6374 u82 82)⟩⟩,⟨⟨⟨Z366,(R (R Z6773 u68 68) u116 116),Z366,Z366⟩,⟨Z1899,(R (R Z7742 u98 98) u116 116),Z1899,Z1899⟩,Z3041,Z5183⟩,⟨⟨Z740,(R (R Z6982 u70 70) u98 98),Z740,Z740⟩,⟨Z2168,(R (R Z7851 u55 55) u119 119),Z2168,Z2168⟩,Z3323,Z5586⟩,⟨⟨Z1316,(R (R (R Z7303 u55 55) u77 77) u119 119),Z1316,Z1316⟩,(R u112 Z2377 112),Z3641,(R (R Z6006 u68 68) u116 116)⟩,⟨⟨(R u32 Z1575 32),(R Z7486 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2749,Z4769,Z6532⟩⟩,⟨⟨⟨Z517,(R Z6831 u68 68),Z517,Z517⟩,⟨Z1948,Z7775,Z1948,Z1948⟩,Z3108,Z5253⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7003 u70 70) u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2231,Z3397,Z5707⟩,⟨⟨(R u83 Z1406 83),(R Z7360 u98 98),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u112 Z2436 112),Z3708,(R Z6100 u70 70)⟩,⟨⟨(R u32 Z1632 32),(R (R (R Z7535 u55 55) u82 82) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2784,Z4932,Z6582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R Z6656 u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1723,(R Z7690 u98 98),Z1723,Z1723⟩,Z2959,Z5071⟩,⟨⟨Z574,(R (R Z6872 u68 68) u116 116),Z574,Z574⟩,⟨(R u48 Z2041 48),(R Z7803 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3181,Z5309⟩,⟨⟨Z1148,(R (R (R Z7027 u55 55) u70 70) u119 119),Z1148,Z1148⟩,Z2304,Z3493,Z5811⟩,⟨⟨(R u21 Z1480 21),(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2481 112),Z3849,(R (R Z6326 u77 77) u116 116)⟩⟩,⟨⟨⟨Z309,Z6708,Z309,Z309⟩,⟨Z1821,(R Z7718 u116 116),Z1821,Z1821⟩,(R u51 Z3004 51),Z5138⟩,⟨⟨Z671,(R (R (R Z6936 u70 70) u77 77) u98 98),Z671,Z671⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7829 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u48 (R u32 Z3274 32) 48),Z5480⟩,⟨⟨Z1255,Z7140,Z1255,Z1255⟩,(R Z2347 u77 77),Z3613,(R Z5930 u116 116)⟩,⟨⟨(R u32 Z1523 32),(R Z7460 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u51 Z2634 51),Z3878,(R (R (R Z6388 u55 55) u82 82) u119 119)⟩⟩,⟨⟨⟨Z389,(R (R (R Z6783 u68 68) u77 77) u98 98),Z389,Z389⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7749 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z3049 u115 115),Z5189⟩,⟨⟨(R Z774 u77 77),(R Z6987 u70 70),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2189,Z3328,Z5649⟩,⟨⟨(R u74 Z1343 74),(R Z7315 u82 82),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2403 48),Z3666,(R Z6026 u68 68)⟩,⟨⟨(R u32 Z1580 32),(R Z7517 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2759 u50 50) u53 53),Z4802,(R (R Z6548 u98 98) u116 116)⟩⟩,⟨⟨⟨Z530,(R (R Z6839 u68 68) u98 98),Z530,Z530⟩,⟨(R (R Z1972 u70 70) u98 98),Z7781,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R (R Z3130 u53 53) u57 57),Z5262⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7007 u70 70),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,Z2237,Z3434,Z5733⟩,⟨⟨(R u32 Z1425 32),Z7367,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2461 48),Z3759,(R Z6146 u116 116)⟩,⟨⟨(R u32 Z1642 32),(R (R (R Z7542 u55 55) u82 82) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2865 u55 55),Z5003,Z6594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z6610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1647 96),(R Z7551 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2924 113),Z5056⟩,⟨⟨(R Z538 u9 9),(R Z6848 u68 68),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1999,(R (R Z7787 u55 55) u119 119),Z1999,Z1999⟩,Z3147,Z5267⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R (R Z7012 u55 55) u70 70) u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u48 Z2254 48),Z3447,Z5746⟩,⟨⟨(R u96 Z1444 96),Z7376,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2468 48),Z3813,(R (R Z6280 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6670 u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u51 Z1773 51),Z7698,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2985,Z5093⟩,⟨⟨(R Z616 u68 68),(R (R (R Z6880 u55 55) u68 68) u119 119),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u112 Z2061 112),(R (R Z7808 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3207,Z5381⟩,⟨⟨(R u32 Z1203 32),Z7057,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2314,Z3522,Z5849⟩,⟨⟨Z1499,(R Z7443 u77 77),Z1499,Z1499⟩,(R u112 Z2487 112),Z3863,(R Z6338 u77 77)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R (R (R Z6727 u55 55) u68 68) u70 70) u119 119),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7729 u55 55) u119 119),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u51 Z3016 51),Z5146⟩,⟨⟨(R Z697 u10 10),(R (R (R (R Z6942 u55 55) u70 70) u77 77) u119 119),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7841 u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u112 (R u96 Z3306 96) 112),Z5505⟩,⟨⟨Z1281,(R (R (R Z7159 u55 55) u116 116) u119 119),Z1281,Z1281⟩,(R u48 Z2360 48),Z3618,(R (R Z5970 u68 68) u77 77)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7476 u77 77) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2648,Z3885,Z6502⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R (R Z6796 u68 68) u82 82) u98 98),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1927,(R (R Z7756 u98 98) u116 116),Z1927,Z1927⟩,Z3075,Z5213⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6993 u70 70) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2205,Z3339,Z5673⟩,⟨⟨Z1383,Z7345,Z1383,Z1383⟩,(R u48 Z2411 48),Z3679,(R Z6058 u70 70)⟩,⟨⟨(R u96 Z1604 96),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2774,Z4900,(R Z6564 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z6628,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1651 96),(R (R Z7555 u82 82) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2933 113),Z5064⟩,⟨⟨Z557,(R Z6856 u68 68),Z557,Z557⟩,⟨Z2016,(R (R Z7793 u55 55) u119 119),Z2016,Z2016⟩,Z3156,Z5293⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z7018 u55 55) u70 70) u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u112 Z2273 112),Z3455,Z5751⟩,⟨⟨(R u96 Z1452 96),(R (R Z7394 u55 55) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2474 112),Z3828,(R Z6308 u77 77)⟩⟩,⟨⟨⟨Z261,(R (R Z6692 u55 55) u119 119),Z261,Z261⟩,⟨(R u51 Z1785 51),(R Z7706 u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2990,Z5104⟩,⟨⟨Z628,(R Z6896 u70 70),Z628,Z628⟩,⟨(R u112 Z2073 112),(R (R Z7814 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3234,Z5414⟩,⟨⟨(R u32 Z1221 32),(R Z7090 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2332,Z3553,Z5866⟩,⟨⟨(R Z1515 u77 77),(R (R Z7451 u77 77) u98 98),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3869,(R Z6348 u77 77)⟩⟩,⟨⟨⟨Z354,(R (R Z6765 u68 68) u82 82),Z354,Z354⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7738 u98 98),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3032,Z5167⟩,⟨⟨Z736,(R (R (R Z6953 u70 70) u82 82) u116 116),Z736,Z736⟩,⟨(R Z2159 u10 10),Z7848,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3319,Z5537⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7168 u55 55) u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2364 48),Z3635,(R Z5994 u68 68)⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2731 u85 85) u119 119),Z4757,Z6524⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R (R Z6804 u68 68) u82 82),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨Z1934,Z7769,Z1934,Z1934⟩,(R Z3103 u116 116),Z5236⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6999 u70 70) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2226,Z3393,Z5701⟩,⟨⟨(R u83 Z1400 83),(R Z7354 u98 98),(R u83 Z1400 83),(R u83 Z1400 83)⟩,(R u112 Z2432 112),Z3703,(R (R (R Z6088 u55 55) u70 70) u119 119)⟩,⟨⟨(R u32 Z1627 32),(R Z7532 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2778,Z4912,Z6574⟩⟩⟩,⟨⟨⟨⟨Z159,Z6646,Z159,Z159⟩,⟨(R u96 Z1656 96),(R (R (R Z7563 u55 55) u82 82) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2939 113),Z5068⟩,⟨⟨(R Z563 u67 67),(R (R (R Z6865 u55 55) u68 68) u119 119),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z2027 u119 119),(R (R Z7799 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3165,Z5305⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7024 u70 70) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u112 Z2286 112),Z3465,Z5788⟩,⟨⟨Z1466,(R (R Z7403 u77 77) u82 82),Z1466,Z1466⟩,(R u112 Z2478 112),Z3832,(R Z6320 u77 77)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6700 u55 55) u119 119),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7713,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2995,Z5127⟩,⟨⟨(R Z640 u9 9),(R Z6931 u70 70),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7823 u55 55) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3261 u119 119),Z5460⟩,⟨⟨(R u96 Z1242 96),Z7126,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2344 u77 77),Z3561,Z5871⟩,⟨⟨(R u32 Z1520 32),(R Z7456 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u51 (R u49 Z2578 49) 51),Z3874,(R (R Z6380 u82 82) u116 116)⟩⟩,⟨⟨⟨Z377,(R (R (R Z6775 u55 55) u68 68) u119 119),Z377,Z377⟩,⟨Z1905,(R Z7743 u98 98),Z1905,Z1905⟩,Z3044,Z5184⟩,⟨⟨Z749,(R Z6983 u70 70),Z749,Z749⟩,⟨(R u74 Z2169 74),Z7852,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3325,Z5597⟩,⟨⟨(R Z1330 u10 10),(R Z7309 u82 82),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2378 112),Z3651,(R (R Z6008 u68 68) u116 116)⟩,⟨⟨(R u32 Z1576 32),(R (R Z7512 u82 82) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2750,Z4773,(R Z6534 u98 98)⟩⟩,⟨⟨⟨Z518,(R Z6832 u68 68),Z518,Z518⟩,⟨Z1953,(R Z7776 u116 116),Z1953,Z1953⟩,Z3109,Z5259⟩,⟨⟨(R u83 Z967 83),(R Z7004 u70 70),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2232,Z3424,Z5712⟩,⟨⟨Z1409,Z7363,Z1409,Z1409⟩,(R u48 Z2456 48),Z3710,(R Z6110 u77 77)⟩,⟨⟨(R u32 Z1633 32),(R Z7537 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2785,Z4955,Z6583⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z6658 u55 55) u116 116) u119 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7692 u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2967 u50 50) u57 57),Z5072⟩,⟨⟨(R Z588 u10 10),(R (R Z6873 u68 68) u116 116),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u48 Z2045 48),(R (R (R Z7804 u55 55) u116 116) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3182,Z5362⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R (R (R Z7031 u55 55) u70 70) u119 119),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,Z2308,Z3495,Z5813⟩,⟨⟨(R u21 Z1483 21),(R (R Z7410 u77 77) u82 82),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u112 Z2482 112),Z3854,(R (R Z6328 u77 77) u116 116)⟩⟩,⟨⟨⟨Z317,Z6712,Z317,Z317⟩,⟨Z1822,(R (R (R Z7719 u55 55) u116 116) u119 119),Z1822,Z1822⟩,Z3005,Z5141⟩,⟨⟨Z679,(R (R Z6937 u70 70) u77 77),Z679,Z679⟩,⟨Z2110,(R (R (R Z7833 u55 55) u116 116) u119 119),Z2110,Z2110⟩,(R u48 (R u32 Z3280 32) 48),Z5490⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7142,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2349 48),Z3614,Z5951⟩,⟨⟨(R u32 Z1531 32),(R (R (R Z7464 u55 55) u77 77) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u51 Z2635 51),Z3879,(R Z6390 u82 82)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R (R (R (R Z6789 u55 55) u68 68) u77 77) u119 119),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7750 u55 55) u98 98) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z3050 u115 115),Z5192⟩,⟨⟨Z777,(R (R (R Z6988 u55 55) u70 70) u119 119),Z777,Z777⟩,Z2193,Z3331,Z5652⟩,⟨⟨(R Z1355 u82 82),(R (R (R Z7316 u55 55) u82 82) u119 119),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u48 Z2404 48),Z3668,(R Z6030 u70 70)⟩,⟨⟨(R u32 Z1581 32),(R (R (R Z7518 u55 55) u82 82) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2763,Z4812,(R Z6550 u98 98)⟩⟩,⟨⟨⟨Z531,(R (R Z6840 u68 68) u98 98),Z531,Z531⟩,⟨(R Z1974 u70 70),(R Z7782 u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z3131 u53 53) u57 57),Z5263⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z7008 u70 70),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z2238,Z3437,Z5738⟩,⟨⟨(R u32 Z1426 32),Z7370,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2462 48),Z3760,Z6150⟩,⟨⟨(R u96 Z1643 96),(R Z7543 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2866,Z5007,Z6598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6616 u55 55) u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1648 96),(R (R Z7552 u82 82) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2927 113),Z5058⟩,⟨⟨Z544,(R Z6851 u68 68),Z544,Z544⟩,⟨Z2007,Z7789,Z2007,Z2007⟩,Z3153,Z5272⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7014 u70 70),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R u48 Z2255 48),Z3449,Z5748⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7384 u55 55) u116 116) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2471 48),Z3817,(R (R Z6294 u77 77) u82 82)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6676 u55 55) u119 119),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u51 Z1775 51),(R (R Z7701 u55 55) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,Z2986,Z5097⟩,⟨⟨Z621,(R Z6883 u68 68),Z621,Z621⟩,⟨(R u112 Z2064 112),Z7810,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3208,Z5389⟩,⟨⟨(R u32 Z1209 32),(R (R Z7068 u77 77) u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2315,Z3524,Z5859⟩,⟨⟨Z1505,(R (R Z7444 u77 77) u98 98),Z1505,Z1505⟩,(R u113 Z2507 113),Z3864,(R Z6340 u77 77)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6729 u68 68) u70 70),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1869 u68 68) u116 116),Z7730,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,Z3026,Z5147⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z6944 u70 70) u77 77),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z2136,(R Z7842 u116 116),Z2136,Z2136⟩,(R u112 (R u96 Z3309 96) 112),Z5506⟩,⟨⟨Z1284,(R Z7160 u116 116),Z1284,Z1284⟩,(R u48 Z2361 48),Z3619,(R (R Z5974 u68 68) u82 82)⟩,⟨⟨(R u96 Z1546 96),(R (R Z7478 u77 77) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2712 113),Z3886,(R Z6510 u116 116)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z6798 u68 68) u82 82),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨Z1930,(R (R (R Z7759 u55 55) u98 98) u119 119),Z1930,Z1930⟩,Z3077,Z5217⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6994 u70 70) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2217,Z3378,Z5674⟩,⟨⟨(R u83 Z1388 83),(R (R Z7349 u55 55) u119 119),(R u83 Z1388 83),(R u83 Z1388 83)⟩,(R u112 Z2428 112),Z3684,(R (R Z6078 u70 70) u116 116)⟩,⟨⟨(R u96 Z1605 96),(R (R (R (R Z7527 u55 55) u82 82) u98 98) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2775,Z4903,(R Z6566 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6630 u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1653 96),(R (R Z7556 u82 82) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2934 113),Z5065⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6858 u68 68),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z2018,Z7795,Z2018,Z2018⟩,Z3157,Z5298⟩,⟨⟨(R u21 Z1102 21),(R Z7020 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u112 Z2279 112),Z3456,Z5752⟩,⟨⟨(R u96 Z1456 96),Z7395,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2475 112),Z3829,(R (R Z6310 u77 77) u98 98)⟩⟩,⟨⟨⟨Z262,(R (R Z6694 u55 55) u119 119),Z262,Z262⟩,⟨(R Z1787 u33 33),(R (R Z7708 u55 55) u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2991,Z5110⟩,⟨⟨Z632,(R (R (R Z6897 u55 55) u70 70) u119 119),Z632,Z632⟩,⟨(R u112 Z2074 112),Z7815,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3235 u55 55),Z5417⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7091 u55 55) u82 82) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2338,Z3557,Z5867⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7452 u77 77) u98 98),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u113 Z2553 113),Z3871,(R Z6358 u82 82)⟩⟩,⟨⟨⟨Z357,(R Z6768 u68 68),Z357,Z357⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7739 u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3035,Z5173⟩,⟨⟨Z737,(R (R (R (R Z6955 u55 55) u70 70) u82 82) u119 119),Z737,Z737⟩,⟨(R Z2162 u10 10),(R (R Z7849 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3321,Z5541⟩,⟨⟨Z1307,(R (R Z7169 u55 55) u119 119),Z1307,Z1307⟩,(R u112 Z2375 112),Z3637,(R Z5996 u68 68)⟩,⟨⟨(R u32 Z1573 32),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2734,Z4763,Z6526⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6829 u68 68) u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1937,Z7771,Z1937,Z1937⟩,(R Z3104 u116 116),Z5242⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7001 u70 70),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2229,Z3394,Z5704⟩,⟨⟨(R u83 Z1401 83),(R (R Z7356 u98 98) u116 116),(R u83 Z1401 83),(R u83 Z1401 83)⟩,(R u112 Z2434 112),Z3704,(R Z6090 u70 70)⟩,⟨⟨(R u32 Z1628 32),(R (R Z7533 u82 82) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2780,Z4916,(R Z6578 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6648,Z161,Z161⟩,⟨(R u96 Z1657 96),(R Z7564 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2946,Z5069⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6869 u68 68) u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R Z2028 u119 119),Z7800,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3179,Z5306⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z7025 u70 70) u116 116),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u112 Z2287 112),Z3488,Z5796⟩,⟨⟨(R u21 Z1474 21),(R (R Z7404 u77 77) u82 82),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2479 112),Z3842,(R Z6322 u77 77)⟩⟩,⟨⟨⟨Z300,Z6704,Z300,Z300⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7714 u55 55) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2998,Z5133⟩,⟨⟨(R Z643 u9 9),(R (R (R Z6932 u70 70) u77 77) u82 82),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7827 u55 55) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3262 u119 119),Z5463⟩,⟨⟨(R u96 Z1244 96),(R Z7128 u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2345 u77 77),Z3564,Z5872⟩,⟨⟨(R u32 Z1521 32),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3875,(R Z6382 u82 82)⟩⟩,⟨⟨⟨Z378,(R Z6778 u68 68),Z378,Z378⟩,⟨(R Z1918 u97 97),(R (R (R Z7744 u55 55) u98 98) u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z3046 u115 115),Z5185⟩,⟨⟨(R Z772 u77 77),(R Z6984 u70 70),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u74 Z2172 74),Z3326,Z5603⟩,⟨⟨(R u74 Z1336 74),(R Z7312 u82 82),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2385 112),Z3661,(R Z6012 u68 68)⟩,⟨⟨(R u32 Z1578 32),(R Z7514 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2754,Z4775,(R Z6536 u98 98)⟩⟩,⟨⟨⟨Z519,(R (R (R Z6835 u55 55) u68 68) u119 119),Z519,Z519⟩,⟨Z1958,(R (R Z7778 u55 55) u119 119),Z1958,Z1958⟩,Z3115,Z5260⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R (R Z7005 u55 55) u70 70) u119 119),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,Z2235,Z3427,Z5720⟩,⟨⟨(R u32 Z1419 32),Z7365,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2457 48),Z3756,(R Z6112 u77 77)⟩,⟨⟨(R u32 Z1636 32),(R Z7539 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2786,Z4957,(R (R Z6586 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R (R Z6660 u55 55) u116 116) u119 119),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7693 u55 55) u98 98) u119 119),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2970 u50 50) u57 57),Z5077⟩,⟨⟨Z590,(R (R (R Z6874 u55 55) u68 68) u119 119),Z590,Z590⟩,⟨(R u48 Z2048 48),(R Z7805 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3184,Z5368⟩,⟨⟨(R u83 Z1180 83),(R (R (R Z7032 u55 55) u70 70) u119 119),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2310,Z3496,Z5815⟩,⟨⟨(R u21 Z1484 21),(R (R Z7434 u77 77) u98 98),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2483 112),Z3859,(R Z6330 u77 77)⟩⟩,⟨⟨⟨Z322,(R (R (R Z6721 u68 68) u70 70) u98 98),Z322,Z322⟩,⟨Z1828,(R (R Z7723 u55 55) u119 119),Z1828,Z1828⟩,Z3006,Z5143⟩,⟨⟨Z680,(R (R Z6938 u70 70) u77 77),Z680,Z680⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7837 u55 55) u116 116) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3283 32) 48),Z5501⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7148 u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2350 48),Z3615,(R (R Z5954 u68 68) u70 70)⟩,⟨⟨(R u32 Z1532 32),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u51 Z2636 51),Z3880,(R Z6398 u82 82)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R (R Z6791 u68 68) u77 77),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7752 u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3051 u115 115),Z5197⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6990 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2202,Z3333,Z5658⟩,⟨⟨Z1360,(R Z7318 u82 82),Z1360,Z1360⟩,(R u48 Z2405 48),Z3670,(R (R Z6042 u70 70) u77 77)⟩,⟨⟨(R u32 Z1582 32),(R Z7520 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2764,Z4848,(R Z6552 u98 98)⟩⟩,⟨⟨⟨Z532,(R (R (R Z6842 u68 68) u98 98) u116 116),Z532,Z532⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R (R Z7783 u55 55) u116 116) u119 119),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3132,Z5264⟩,⟨⟨Z989,(R Z7009 u70 70),Z989,Z989⟩,(R u48 Z2243 48),Z3439,Z5743⟩,⟨⟨(R u32 Z1430 32),Z7372,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2465 48),Z3762,(R (R Z6154 u55 55) u119 119)⟩,⟨⟨(R u96 Z1644 96),(R Z7544 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2891 u116 116) u119 119),Z5051,Z6602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16982 ok16982)
