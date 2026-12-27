import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s16238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10805583994) (lf 90117) (lf 90117)) (node (lf 7449468943) (lf 909835983762571334) (lf 7449468943) (lf 7449468943)) (lf 8389369941) (lf 3539325)) (node (node (lf 15944059559947) (lf 2105426) (lf 15944059559947) (lf 15944059559947)) (lf 8389107741) (lf 68726792233005) (lf 9298275989428408090648)) (node (node (lf 47830836387863) (lf 141303082860652) (lf 47830836387863) (lf 47830836387863)) (lf 1646665) (lf 1056881) (lf 8043600158137004769310)) (node (node (lf 122606218076303) (lf 11006754852) (lf 122606218076303) (lf 122606218076303)) (lf 7583965201) (lf 3408193) (lf 9371900848231422787630))) (node (node (node (lf 11074117765) (lf 141296371925000) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 8188248174) (lf 7583703057) (lf 7583703057)) (lf 6376054815) (lf 7379409277394614468624)) (node (node (lf 7526974222789667537028) (lf 141297579933722) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12819325087) (lf 8523735087) (lf 6862963500321660567580)) (node (node (lf 10330573028833030774792) (lf 9127804936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1486237360156401674) (lf 3449251) (lf 9371864810638310735902)) (node (node (lf 1315079681179164676) (lf 13556940874) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 64327135158341) (lf 3244363) (lf 9371900852629469298742))) (node (node (node (lf 40133852274697) (lf 88520082178060) (lf 40133852274697) (lf 40133852274697)) (lf 11363716799950966136868) (lf 2105567) (lf 7379517363785671557136)) (node (node (lf 81605370723245044522893318) (lf 91270270304294) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 2105535) (lf 13872528070710259286072) (lf 8043618171436002656284)) (node (node (lf 120407060603027) (lf 9396207628) (lf 120407060603027) (lf 120407060603027)) (lf 100344827939109294114897932) (lf 3408153) (lf 8043618178033072422952)) (node (node (lf 26940786647049) (lf 891795197510860822) (lf 26940786647049) (lf 26940786647049)) (lf 118761685827734) (lf 3408225) (lf 9298276008120105762874))) (node (node (node (lf 1812045835) (lf 88520216494094) (lf 1812045835) (lf 1812045835)) (lf 16711622839) (lf 974887) (lf 6862891440528599253016)) (node (node (lf 44531361898505) (lf 1157536168196784198) (lf 44531361898505) (lf 44531361898505)) (lf 1459212463857246212) (lf 140754468700348) (lf 9372026939125384740892)) (node (node (lf 10478164998020239958028) (lf 891790798927478798) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 61028197556239) (lf 3522847) (lf 9298140892434703007788)) (node (node (lf 1417261) (lf 84670315085850) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 3424633) (lf 9298239990318203011150)))) (node (node (node (node (lf 1204363) (lf 10805641224) (lf 1204363) (lf 1204363)) (node (lf 104465417232550) (lf 108859570896966) (lf 104465417232550) (lf 104465417232550)) (lf 8389369885) (lf 3539327)) (node (node (lf 42333143965709) (lf 1319028) (lf 42333143965709) (lf 42333143965709)) (lf 16980091037) (lf 139104127393965) (lf 6862900449926877265948)) (node (node (lf 100615582834835) (lf 17247944820) (lf 100615582834835) (lf 100615582834835)) (lf 119310502125765) (lf 2105585) (lf 7822257243650597011486)) (node (node (lf 1318945) (lf 11140972582) (lf 1318945) (lf 1318945)) (lf 14027448465) (lf 3522881) (lf 9298276001523035996206))) (node (node (node (lf 1543577607) (lf 17248124940) (lf 1543577607) (lf 1543577607)) (lf 16174686383) (lf 17114587355) (lf 9150296708473952649232)) (node (node (lf 7527046286980976582788) (lf 1157536165915082788) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 516157) (lf 111225898279995991998988336) (lf 7379481341585722294300)) (node (node (lf 1269787) (lf 7453367386077380771848) (lf 1269787) (lf 1269787)) (lf 120410282221707) (lf 3383707) (lf 9298086841542593069086)) (node (node (lf 99517145063557) (lf 966738) (lf 99517145063557) (lf 99517145063557)) (lf 120960776315076) (lf 3391821) (lf 9372080996614564446262))) (node (node (node (lf 92919001325701) (lf 10805690382) (lf 92919001325701) (lf 92919001325701)) (lf 101717107859607) (lf 2105565) (lf 7600959357463881646096)) (node (node (lf 96217938911371) (lf 141298385190950) (lf 96217938911371) (lf 96217938911371)) (lf 1515697) (lf 69827377979451) (lf 9371783744745506291740)) (node (node (lf 6862900449933387776138) (lf 891789699415851020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 130305886871693) (lf 3244315) (lf 7600842279266732589100)) (node (node (lf 92919941079177) (lf 82471157612566) (lf 92919941079177) (lf 92919941079177)) (lf 5973385241) (lf 3514795) (lf 9371900864724097204300))) (node (node (node (lf 122891) (lf 10805788698) (lf 122891) (lf 122891)) (lf 8254890043) (lf 16174882985) (lf 6862900447727854010392)) (node (node (lf 82209907429036952849055752) (lf 141300532625478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 116561924391109) (lf 69827243728959) (lf 8043537107742221467678)) (node (node (lf 990895282853224588) (lf 78073245319182) (lf 990895282853224588) (lf 990895282853224588)) (lf 122609439695047) (lf 3424553) (lf 7822257252446690033710)) (node (node (lf 90673421238059478307602444) (lf 909834884250943556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 67626072694811) (lf 3539321) (lf 9372081013107238862932)))) (node (node (node (node (lf 2483101701) (lf 1157532865501102088) (lf 2483101701) (lf 2483101701)) (node (lf 104465350049934) (lf 129750291808338) (lf 104465350049934) (lf 104465350049934)) (lf 14832853149) (lf 6420169578360718196752)) (node (node (lf 95117487743115) (lf 1319034) (lf 95117487743115) (lf 95117487743115)) (lf 8523341883) (lf 138554371571884) (lf 8043492070646436053020)) (node (node (lf 118209782161559) (lf 639585921259388936) (lf 118209782161559) (lf 118209782161559)) (lf 14564270279) (lf 3227907) (lf 9297996769550045495326)) (node (node (lf 270353) (lf 108864805060676) (lf 270353) (lf 270353)) (lf 16174948497) (lf 3227973) (lf 8043618184630142189620))) (node (node (node (lf 2617368583) (lf 1157515273583230988) (lf 2617368583) (lf 2617368583)) (lf 16174686377) (lf 14966972575) (lf 6420241635954756255760)) (node (node (lf 25840603766799) (lf 141298250924068) (lf 25840603766799) (lf 25840603766799)) (lf 499761) (lf 1153054011597390000) (lf 9371729701549977747484)) (node (node (lf 32437539397643) (lf 74774710206472) (lf 32437539397643) (lf 32437539397643)) (lf 119860593516682) (lf 3244303) (lf 8855419026968287068190)) (node (node (lf 98967590576260) (lf 966772) (lf 98967590576260) (lf 98967590576260)) (lf 120960776315076) (lf 3227987) (lf 9298086856935755857978))) (node (node (node (lf 110512261243017) (lf 747686058359308302) (lf 110512261243017) (lf 110512261243017)) (lf 8120639543) (lf 1777825) (lf 7600977371862391160848)) (node (node (lf 927828394321764490) (lf 1157536168062566468) (lf 927828394321764490) (lf 927828394321764490)) (lf 2105521) (lf 1702429936633724986) (lf 8043699236229295472668)) (node (node (lf 8043618172539877081226) (lf 76973733691404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8117504253868195217548) (lf 3391773) (lf 8043618180232095678508)) (node (node (lf 11879653541) (lf 7453367395972985421850) (lf 11879653541) (lf 11879653541)) (lf 14564384981) (lf 3408241) (lf 9150666036628746534988))) (node (node (node (lf 614411) (lf 11141390374) (lf 614411) (lf 614411)) (lf 104466222637210) (lf 16107765928) (lf 7600842268271616311320)) (node (node (lf 7674638256168252850312) (lf 141300801126474) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1630279) (lf 115457138711704186097745982) (lf 7379481342685233922078)) (node (node (lf 52228882915351) (lf 10067279894) (lf 52228882915351) (lf 52228882915351)) (lf 999913480378728590) (lf 3309867) (lf 8043699246124900122670)) (node (node (lf 846773498580074636) (lf 107760059039812) (lf 846773498580074636) (lf 846773498580074636)) (lf 999920078253801626) (lf 3277179) (lf 9372026973210245202010)))) (node (node (node (node (lf 4630814725) (lf 1157554855733985288) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 129750157607020) (lf 3288702993) (lf 3288702993)) (lf 6376087631) (lf 8043483056850111528976)) (node (node (lf 112711552868493) (lf 141297311399958) (lf 112711552868493) (lf 112711552868493)) (lf 8523341871) (lf 69826572574799) (lf 9371657643955939688476)) (node (node (lf 963870386419851410) (lf 107761266884616) (lf 963870386419851410) (lf 963870386419851410)) (lf 13490495625) (lf 3318163) (lf 8043681222930297585694)) (node (node (lf 1319057) (lf 13288505414) (lf 1319057) (lf 1319057)) (lf 185823505596499) (lf 3342663) (lf 9372080995515052818484))) (node (node (node (lf 1122313) (lf 909815644810723340) (lf 1122313) (lf 1122313)) (lf 1532087) (lf 1056849) (lf 7527055287578597376016)) (node (node (lf 25840603750407) (lf 891803996489564198) (lf 25840603750407) (lf 25840603750407)) (lf 1564861) (lf 68727329169461) (lf 8043600157037493141532)) (node (node (lf 50031738740763) (lf 74774710485000) (lf 50031738740763) (lf 50031738740763)) (lf 42336231399437) (lf 3457297) (lf 9372026940224896368670)) (node (node (lf 12215189671) (lf 882787997719232534) (lf 12215189671) (lf 12215189671)) (lf 65426781003799) (lf 3391829) (lf 9150566947541339553850))) (node (node (node (lf 900812294652502148) (lf 88520216395790) (lf 900812294652502148) (lf 900812294652502148)) (lf 8120639529) (lf 974959) (lf 9371873810140984098832)) (node (node (lf 1187857) (lf 141300398456900) (lf 1187857) (lf 1187857)) (lf 46734412161093) (lf 68727329366077) (lf 8855419025868775440412)) (node (node (lf 10478020867438799962124) (lf 9530425358) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 44535523139599) (lf 3359007) (lf 8855364991469339918380)) (node (node (lf 163831125229612) (lf 882790197547794458) (lf 163831125229612) (lf 163831125229612)) (lf 14564368585) (lf 3506545) (lf 9372062994310682837068))) (node (node (node (lf 10403045515) (lf 13288874054) (lf 10403045515) (lf 10403045515)) (lf 4094074909) (lf 1941613) (lf 7822320290746845429784)) (node (node (lf 1269907) (lf 141303082762348) (lf 1269907) (lf 1269907)) (lf 117661570236615) (lf 2105473) (lf 9150368773764572102686)) (node (node (lf 86441664369572614550798358) (lf 111061009776666) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7583965261) (lf 3457327) (lf 8855364992568851546158)) (node (node (lf 1433647) (lf 107759925051460) (lf 1433647) (lf 1433647)) (lf 122060489179290) (lf 3391869) (lf 88520082333708))))) (node (node (node (node (node (lf 141837671120900) (lf 725156514947497992) (lf 141837671120900) (lf 141837671120900)) (node (lf 91277957943850287122137102) (lf 108859436449862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241820701) (lf 3359103)) (node (node (lf 42332338626571) (lf 17248911468) (lf 42332338626571) (lf 42332338626571)) (lf 12685058221) (lf 139104396091597) (lf 9372080980121890029592)) (node (node (lf 47832447000599) (lf 17247928430) (lf 47832447000599) (lf 47832447000599)) (lf 40136939708425) (lf 2105599) (lf 9371765731446508404766)) (node (node (lf 8191210140627843104918) (lf 11006820388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027448525) (lf 3440961) (lf 8855419035764380090414))) (node (node (node (lf 13221601413) (lf 88519813840904) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 8188248180) (lf 11879702701) (lf 11879702701)) (lf 8523603999) (lf 7526983229984559317008)) (node (node (lf 7527046280383705464964) (lf 1157532867380150308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12819292335) (lf 69826438094895) (lf 8043555121041219354652)) (node (node (lf 972878685320454294) (lf 7231799291609604079624) (lf 972878685320454294) (lf 972878685320454294)) (lf 1486237360290619402) (lf 3482023) (lf 8043708244528061857822)) (node (node (lf 1315079681447600132) (lf 13556957258) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 12544200349672429731908) (lf 3260747) (lf 9372026953419035902006))) (node (node (node (lf 79791760605864921497911300) (lf 141296640311308) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685058213) (lf 1826977) (lf 9371765723749927010320)) (node (node (lf 96216999387275) (lf 1157554857747251238) (lf 96216999387275) (lf 96216999387275)) (lf 1548465) (lf 13872528070710125068344) (lf 8855274910680699322396)) (node (node (lf 102814874558603) (lf 675616917301673996) (lf 102814874558603) (lf 102814874558603)) (lf 130305886871749) (lf 3424537) (lf 9372026945722454507560)) (node (node (lf 10920724719606218145800) (lf 909809595483504662) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 122060220711062) (lf 3440993) (lf 9372026963314640552008))) (node (node (node (lf 106507) (lf 141296774627342) (lf 106507) (lf 106507)) (lf 16711622825) (lf 581671) (lf 7379400274593406222360)) (node (node (lf 44531361882121) (lf 108862456348742) (lf 44531361882121) (lf 44531361882121)) (lf 117111747322053) (lf 1153060608667254972) (lf 9372080982320913285148)) (node (node (lf 121506572230797) (lf 891790799464349710) (lf 121506572230797) (lf 121506572230797)) (lf 61028197523471) (lf 3178789) (lf 9372026947921477763116)) (node (node (lf 3020201997) (lf 882795694300626980) (lf 3020201997) (lf 3020201997)) (lf 67626206978123) (lf 3449251) (lf 9372026966613175435342)))) (node (node (node (node (lf 9799024772) (lf 17248092168) (lf 9799024772) (lf 9799024772)) (node (lf 96768768655502) (lf 108859839332422) (lf 96768768655502) (lf 96768768655502)) (lf 14832853205) (lf 5829855753602429288464)) (node (node (lf 42334217707533) (lf 2105460) (lf 42334217707533) (lf 42334217707533)) (lf 4228341815) (lf 138554573168844) (lf 7379409283991684235292)) (node (node (lf 118207768879251) (lf 17247977588) (lf 118207768879251) (lf 118207768879251)) (lf 13490512069) (lf 3162371) (lf 8043618172535514284062)) (node (node (lf 270367) (lf 11141021734) (lf 270367) (lf 270367)) (lf 14027432137) (lf 3547567) (lf 9372062977818008420398))) (node (node (node (lf 2617319431) (lf 1157507577001721868) (lf 2617319431) (lf 2617319431)) (lf 11879686313) (lf 14967038159) (lf 9297870661063897497616)) (node (node (lf 1171471) (lf 90170758676516) (lf 1171471) (lf 1171471)) (lf 516153) (lf 13577380161132323012656) (lf 7527055294175667142684)) (node (node (lf 17044376608779) (lf 882780301137838088) (lf 17044376608779) (lf 17044376608779)) (lf 119860593524939) (lf 3211529) (lf 9371873817837565493278)) (node (node (lf 98967590600869) (lf 950382) (lf 98967590600869) (lf 98967590600869)) (lf 14765719765) (lf 3457357) (lf 8043681238323460374586))) (node (node (node (lf 92919001391241) (lf 17248141326) (lf 92919001391241) (lf 92919001391241)) (lf 12819292327) (lf 1810593) (lf 7822320286348798918672)) (node (node (lf 113811198697611) (lf 141298385207334) (lf 113811198697611) (lf 113811198697611)) (lf 1515681) (lf 68727731871803) (lf 7527172387765978988572)) (node (node (lf 8043492070650799079562) (lf 891789699952721932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 121509793800333) (lf 3277083) (lf 8855220876281263800364)) (node (node (lf 11342766245) (lf 82471560265750) (lf 11342766245) (lf 11342766245)) (lf 8120901705) (lf 3539297) (lf 9298122895628379537484))) (node (node (node (lf 5033287691) (lf 17248239642) (lf 5033287691) (lf 5033287691)) (lf 4228341787) (lf 16711753897) (lf 7379409281792660979736)) (node (node (lf 79724190736521) (lf 108862456643654) (lf 79724190736521) (lf 79724190736521)) (lf 112163609419908) (lf 69827243663455) (lf 6862963501421172195358)) (node (node (lf 1302559) (lf 84672461881366) (lf 1302559) (lf 1302559)) (lf 113813078204559) (lf 3506473) (lf 8855274920576303972398)) (node (node (lf 130304007577765) (lf 909834884787814468) (lf 130304007577765) (lf 130304007577765)) (lf 67626072629275) (lf 3187075) (lf 9372026971011221946454)))) (node (node (node (node (lf 4630585349) (lf 1157533965012746248) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 7919747154) (lf 3288719405) (lf 3288719405)) (lf 14832804045) (lf 6862891436130552741904)) (node (node (lf 112709673787531) (lf 2105466) (lf 112709673787531) (lf 112709673787531)) (lf 4228309039) (lf 1135039063399170220) (lf 8855148809891132719132)) (node (node (lf 118209782145171) (lf 82472499068936) (lf 118209782145171) (lf 118209782145171)) (lf 13490512009) (lf 3252619) (lf 9371783745845017919518)) (node (node (lf 1319071) (lf 13154238532) (lf 1319071) (lf 1319071)) (lf 50033618231379) (lf 3260741) (lf 9371864822732938641460))) (node (node (node (lf 4764852231) (lf 1157516373094875148) (lf 4764852231) (lf 4764852231)) (lf 16174686353) (lf 778333) (lf 7600833256674315042832)) (node (node (lf 43432789811215) (lf 90170758971428) (lf 43432789811215) (lf 43432789811215)) (lf 466993) (lf 68727597867093) (lf 6862999529118679597084)) (node (node (lf 50029725442059) (lf 74774576218120) (lf 50029725442059) (lf 50029725442059)) (lf 1679437) (lf 3293455) (lf 9150566932148176764958)) (node (node (lf 1368103) (lf 999542) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 3277139) (lf 9371873833230728282170))) (node (node (node (lf 756688309946753156) (lf 1157516373229092878) (lf 756688309946753156) (lf 756688309946753156)) (lf 3825639449) (lf 2105553) (lf 9371864802941729341456)) (node (node (lf 927837190414786698) (lf 107762944720964) (lf 927837190414786698) (lf 927837190414786698)) (lf 2105505) (lf 68727732084845) (lf 9371864809538799108124)) (node (node (lf 1286173) (lf 76974002192396) (lf 1286173) (lf 1286173)) (lf 8707854109071898132620) (lf 3440925) (lf 7600977387255553949740)) (node (node (lf 11342749833) (lf 882790194863439898) (lf 11342749833) (lf 11342749833)) (lf 14564384969) (lf 3441009) (lf 9298239989218691383372))) (node (node (node (lf 9597722763) (lf 17248337958) (lf 9597722763) (lf 9597722763)) (lf 4094124077) (lf 16644636840) (lf 9371765728147973521432)) (node (node (lf 7674638256168252833928) (lf 17247879250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 5839069255) (lf 115457138711701987074490430) (lf 7600842271570151194654)) (node (node (lf 52228882915343) (lf 10067296278) (lf 52228882915343) (lf 52228882915343)) (lf 999913480378695822) (lf 3326251) (lf 9298077843139431333934)) (node (node (lf 1062952877965025444) (lf 107760327475268) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 122060556427418) (lf 3309947) (lf 9372063014101892137072)))) (node (node (node (node (lf 9463472261) (lf 88519813742600) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 129750291824748) (lf 7583703085) (lf 7583703085)) (lf 8523604059) (lf 9371648630159615164432)) (node (node (lf 112711552835717) (lf 1157516374034399258) (lf 112711552835717) (lf 112711552835717)) (lf 8523341855) (lf 69826572574767) (lf 6862945485923151052828)) (node (node (lf 31337759301641) (lf 108860778528776) (lf 31337759301641) (lf 31337759301641)) (lf 7969930299079227113608) (lf 3326211) (lf 7600977379558972555294)) (node (node (lf 1351717) (lf 13288521798) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3424585) (lf 9371846809433940754486))) (node (node (node (lf 13745036271623) (lf 88520081948684) (lf 13745036271623) (lf 13745036271623)) (lf 1499283) (lf 106390194915959185433296928) (lf 8043564121643404345360)) (node (node (lf 43433863667727) (lf 1157533967026012198) (lf 43433863667727) (lf 43433863667727)) (lf 1564857) (lf 8523817079) (lf 9371765730346996776988)) (node (node (lf 10404369013426366930954) (lf 74774978936840) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 59928551710733) (lf 3490065) (lf 9298275992726942973982)) (node (node (lf 12215238823) (lf 882787998256103446) (lf 12215238823) (lf 12215238823)) (lf 119311441649815) (lf 3539285) (lf 9298140900131284402234))) (node (node (node (lf 900812294652559497) (lf 141296774529038) (lf 900812294652559497) (lf 900812294652559497)) (lf 8120639513) (lf 909383) (lf 9372026932528314974224)) (node (node (lf 9346855575561) (lf 141300398473284) (lf 9346855575561) (lf 9346855575561)) (lf 11953868503918762827780) (lf 114852675792889672658288700) (lf 9150566931048665137180)) (node (node (lf 10478164982626875817996) (lf 675618017350172686) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 61028197556295) (lf 3408159) (lf 9298086849239174463532)) (node (node (lf 163830319906826) (lf 891797395997245466) (lf 163830319906826) (lf 163830319906826)) (lf 14564368537) (lf 3539313) (lf 9372081008709192351820))) (node (node (node (lf 13624270987) (lf 17248600134) (lf 13624270987) (lf 13624270987)) (lf 8389107765) (lf 68727060930637) (lf 9371846792941266337816)) (node (node (lf 1237015) (lf 141303082811500) (lf 1237015) (lf 1237015)) (lf 13826064583) (lf 1056895) (lf 9297942726354516951070)) (node (node (lf 86441664369572614550798350) (lf 10335666202) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 5436448785) (lf 3391797) (lf 9150512897748741242926)) (node (node (lf 3288719399) (lf 107760059269188) (lf 3288719399) (lf 3288719399)) (lf 6241869901) (lf 3416479) (lf 1319041))))) (node (node (node (node (node (lf 1138821) (lf 1157502079175065608) (lf 1138821) (lf 1138821)) (node (lf 105015105872015) (lf 108859570667590) (lf 105015105872015) (lf 105015105872015)) (lf 8389369933) (lf 3383707)) (node (node (lf 42333143932939) (lf 1319022) (lf 42333143932939) (lf 42333143932939)) (lf 12685058205) (lf 139104396091565) (lf 6346391615862070296604)) (node (node (lf 10256777031044749778950) (lf 17247944814) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12101460473106039078920) (lf 2105597) (lf 7379535385880762466334)) (node (node (lf 8191210140627843104910) (lf 11006853156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14027448521) (lf 3473729) (lf 9371927869829187059758))) (node (node (node (lf 13221798021) (lf 725157614727577612) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 14967070935) (lf 8043492064049366286352)) (node (node (lf 7527046286980976582794) (lf 1157533966891794468) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12819292319) (lf 1974385) (lf 9297933718055750565916)) (node (node (lf 7969822190145161576584) (lf 675614718278418440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 120410416455883) (lf 3514795) (lf 8855364983772758523934)) (node (node (lf 99517413531813) (lf 13556990026) (lf 99517413531813) (lf 99517413531813)) (lf 12544308438262711230532) (lf 3293515) (lf 9298276005921082507318))) (node (node (node (lf 79791760605869319544422404) (lf 88520082276364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 103366442524836) (lf 1810649) (lf 8043618164838932889616)) (node (node (lf 113809185431691) (lf 91270270533670) (lf 113809185431691) (lf 113809185431691)) (lf 1548449) (lf 140754200232120) (lf 9150422815860589019164)) (node (node (lf 102815008776331) (lf 882782500161093644) (lf 102815008776331) (lf 102815008776331)) (lf 112713566560397) (lf 3490073) (lf 9372080988917983051816)) (node (node (lf 10920724719606218129416) (lf 82470754730006) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8120901719) (lf 3473761) (lf 9372081006510169096264))) (node (node (node (lf 5033271307) (lf 10805755926) (lf 5033271307) (lf 5033271307)) (lf 16711622809) (lf 16712081609) (lf 8043483061248158040088)) (node (node (lf 82209907429036952849072140) (lf 1157554859894734918) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 112713432342661) (lf 69827243729007) (lf 6862945487022662680606)) (node (node (lf 990895282853224602) (lf 78072708218894) (lf 990895282853224602) (lf 990895282853224602)) (lf 61029271330831) (lf 3227941) (lf 9372080991117006307372)) (node (node (lf 7315234853) (lf 891820486144081988) (lf 7315234853) (lf 7315234853)) (lf 67626072694859) (lf 3473785) (lf 9372081009808703979598)))) (node (node (node (node (lf 1089541) (lf 1157515273314795528) (lf 1089541) (lf 1089541)) (node (lf 104465417232526) (lf 108859839397958) (lf 104465417232526) (lf 104465417232526)) (lf 14832853197) (lf 7379382255796850196496)) (node (node (lf 42334217805837) (lf 1319030) (lf 42334217805837) (lf 42334217805837)) (lf 4228341807) (lf 138554573168812) (lf 7526983236581629083676)) (node (node (lf 100615985504407) (lf 17247977590) (lf 100615985504407) (lf 100615985504407)) (lf 110514274869385) (lf 3187075) (lf 8855274911780210950174)) (node (node (lf 270365) (lf 11141038118) (lf 270365) (lf 270365)) (lf 14027432081) (lf 3178821) (lf 9372080992216517935150))) (node (node (node (lf 4764803079) (lf 725164211797442572) (lf 4764803079) (lf 4764803079)) (lf 11879686289) (lf 14967038111) (lf 9371657637358869921808)) (node (node (lf 17043571204107) (lf 1157554857613033508) (lf 17043571204107) (lf 17043571204107)) (lf 516145) (lf 13577380161132188794928) (lf 7600842270470639566876)) (node (node (lf 32437673631771) (lf 882780301674709000) (lf 32437673631771) (lf 32437673631771)) (lf 113263389532298) (lf 3244301) (lf 8043735266125826129950)) (node (node (lf 94569275629700) (lf 966766) (lf 94569275629700) (lf 94569275629700)) (lf 14497259716) (lf 3490125) (lf 8043699252721969889338))) (node (node (node (lf 110511187435657) (lf 1157509776159227918) (lf 110511187435657) (lf 110511187435657)) (lf 12282290327) (lf 1777873) (lf 8043681215233716191248)) (node (node (lf 113811198828687) (lf 91270270631974) (lf 113811198828687) (lf 113811198828687)) (lf 2105529) (lf 69827243499579) (lf 8043681221830785957916)) (node (node (lf 8043618172539944263826) (lf 76973733462028) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 130305886822541) (lf 3326235) (lf 9371729710346070769708)) (node (node (lf 12416524455) (lf 82471291879446) (lf 12416524455) (lf 12416524455)) (lf 5973286937) (lf 3285391) (lf 8855419052257054507084))) (node (node (node (lf 221195) (lf 11007172644) (lf 221195) (lf 221195)) (lf 8254873627) (lf 16644964552) (lf 7600770210677578252312)) (node (node (lf 114908697043081) (lf 111061479604298) (lf 114908697043081) (lf 114908697043081)) (lf 116561655931012) (lf 69827243663423) (lf 8043555122140730982430)) (node (node (lf 17044242358287) (lf 111060741341206) (lf 17044242358287) (lf 17044242358287)) (lf 999913480378728646) (lf 3162411) (lf 9371783754641110941742)) (node (node (lf 130304812884133) (lf 909834885056249924) (lf 130304812884133) (lf 130304812884133)) (lf 121510733373595) (lf 3219847) (lf 9298276023513268551766)))) (node (node (node (node (lf 2483134469) (lf 88519813513224) (lf 2483134469) (lf 2483134469)) (node (lf 3288719377) (lf 8188182610) (lf 3288719377) (lf 3288719377)) (lf 16980353237) (lf 7379400270195359711248)) (node (node (lf 112711552835723) (lf 1157516373765963798) (lf 112711552835723) (lf 112711552835723)) (lf 4228309023) (lf 8523751535) (lf 9150296715071022415900)) (node (node (lf 118209782210711) (lf 90169080578056) (lf 118209782210711) (lf 118209782210711)) (lf 14027399365) (lf 3260675) (lf 7600959365160463040542)) (node (node (lf 1319069) (lf 13154304068) (lf 1319069) (lf 1319069)) (lf 185823237144659) (lf 3293509) (lf 9372026952319524274228))) (node (node (node (lf 2617434119) (lf 891801246301208588) (lf 2617434119) (lf 2617434119)) (lf 12282405011) (lf 778329) (lf 9371720687753653223440)) (node (node (lf 43433863553039) (lf 90170759004196) (lf 43433863553039) (lf 43433863553039)) (lf 1056817) (lf 68727597867061) (lf 8043591149838238384156)) (node (node (lf 50031738724379) (lf 74774710435848) (lf 50031738724379) (lf 50031738724379)) (lf 59928820162635) (lf 3408145) (lf 9298140884738121613342)) (node (node (lf 100617059377319) (lf 7453367393773962166294) (lf 100617059377319) (lf 100617059377319)) (lf 65426781003847) (lf 3293523) (lf 8043735281518988918842))) (node (node (node (lf 900803498022609028) (lf 909815644944941070) (lf 900803498022609028) (lf 900803498022609028)) (lf 8120639541) (lf 1712289) (lf 8043708236831480463376)) (node (node (lf 927837191354318991) (lf 107762944950340) (lf 927837191354318991) (lf 927837191354318991)) (lf 9445588753034933305504) (lf 68727731888189) (lf 8043708243428550230044)) (node (node (lf 33537051025421) (lf 82472901722126) (lf 33537051025421) (lf 33537051025421)) (lf 8707854109071898083468) (lf 3473693) (lf 8043699245025388494892)) (node (node (lf 6789194545579406164104) (lf 882790196742488090) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16711885015) (lf 3457393) (lf 9372026965513663807564))) (node (node (node (lf 10403029131) (lf 13154656324) (lf 10403029131) (lf 10403029131)) (lf 4094124061) (lf 136355549610152) (lf 7379535382582227583000)) (node (node (lf 10403111059) (lf 17247944786) (lf 10403111059) (lf 10403111059)) (lf 12027664488512367419398) (lf 140754602934462) (lf 8043564129339985739806)) (node (node (lf 52231030431771) (lf 10067329046) (lf 52231030431771) (lf 52231030431771)) (lf 7583965263) (lf 3391789) (lf 7822347324439237607470)) (node (node (lf 1062952877965025420) (lf 1062957271581818948) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 999920078253801626) (lf 3342715) (lf 9372081028500401651824)))) (node (node (node (node (lf 11074084997) (lf 141296371875848) (lf 11074084997) (lf 11074084997)) (node (lf 3288670225) (lf 7919796334) (lf 3288670225) (lf 3288670225)) (lf 6376087583) (lf 6346391609265000529936)) (node (node (lf 112711552966797) (lf 909815645750247450) (lf 112711552966797) (lf 112711552966797)) (lf 12819325111) (lf 62129856700463) (lf 7379454319987958022172)) (node (node (lf 10330573028833030774806) (lf 9127706632) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1663051) (lf 3350935) (lf 8043699237328807100446)) (node (node (lf 29140078370853) (lf 13288554566) (lf 29140078370853) (lf 29140078370853)) (lf 48933972369477) (lf 3457353) (lf 9371864823832450269238))) (node (node (node (lf 13745036271621) (lf 141296640081932) (lf 13745036271621) (lf 13745036271621)) (lf 1532051) (lf 1827037) (lf 9150368766067990708240)) (node (node (lf 81605370651179753903570950) (lf 909818394999078950) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1564849) (lf 8523800663) (lf 7379535384781250838556)) (node (node (lf 10404369013426501148682) (lf 107761535320076) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 100344237589254090412032012) (lf 3522833) (lf 9372080983420424912926)) (node (node (lf 1384489) (lf 891795196973989910) (lf 1384489) (lf 1384489)) (lf 999917878962077846) (lf 3318163) (lf 9371927876426256826426))) (node (node (node (lf 1138699) (lf 88520216461326) (lf 1138699) (lf 1138699)) (lf 12416639157) (lf 909351) (lf 9372080975723843518480)) (node (node (lf 26939175854093) (lf 107762945048644) (lf 26939175854093) (lf 26939175854093)) (lf 1459208065542299652) (lf 114852675792889672121417788) (lf 9298140883638609985564)) (node (node (lf 10478164998020239958042) (lf 882783599672721422) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 43435743043599) (lf 3440927) (lf 9371873825534146887724)) (node (node (lf 163831125213194) (lf 891797396534116378) (lf 163831125213194) (lf 163831125213194)) (lf 16711885001) (lf 3252619) (lf 9298140911126400680014))) (node (node (node (lf 13624369291) (lf 13557309514) (lf 13624369291) (lf 13624369291)) (lf 4094009373) (lf 68727060930605) (lf 9371864807339775852568)) (node (node (lf 17044108140551) (lf 141303082827884) (lf 17044108140551) (lf 17044108140551)) (lf 14362935495) (lf 1056893) (lf 6862999530218191224862)) (node (node (lf 86441664369572614550765582) (lf 10335731738) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 7583965257) (lf 3424565) (lf 9298086850338686091310)) (node (node (lf 3154436111) (lf 107760327704644) (lf 3154436111) (lf 3154436111)) (lf 8389369947) (lf 3441021) (lf 17247879201))))) (node (node (node (node (node (lf 1204357) (lf 725157614459142152) (lf 1204357) (lf 1204357)) (node (lf 855780697969049742) (lf 108859436679238) (lf 855780697969049742) (lf 855780697969049742)) (lf 6241755165) (lf 3408255)) (node (node (lf 24740957921293) (lf 2105454) (lf 24740957921293) (lf 24740957921293)) (lf 16980091053) (lf 132507057627309) (lf 6420178592157042720796)) (node (node (lf 87421443301523) (lf 10805526638) (lf 87421443301523) (lf 87421443301523)) (lf 114912455614661) (lf 2105593) (lf 7527109338470707314718)) (node (node (lf 8191210140627843072142) (lf 11140743206) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 16174948559) (lf 3506497) (lf 9372026949020989390894))) (node (node (node (lf 1006706695) (lf 10805673996) (lf 1006706695) (lf 1006706695)) (lf 11879702673) (lf 14967070927) (lf 8855148803294062952464)) (node (node (lf 7527046286980775231620) (lf 909817295487451172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12819226783) (lf 62129856946257) (lf 9371720694350722990108)) (node (node (lf 972878685320454280) (lf 675614718815289352) (lf 972878685320454280) (lf 972878685320454280)) (lf 113813212455051) (lf 3547567) (lf 9150512888952648220702)) (node (node (lf 95119098552453) (lf 901202) (lf 95119098552453) (lf 95119098552453)) (lf 120960776315076) (lf 3342667) (lf 9372062982216054931510))) (node (node (node (lf 110510650499205) (lf 141296640409612) (lf 110510650499205) (lf 110510650499205)) (lf 12416639143) (lf 1810641) (lf 7527172381168909221904)) (node (node (lf 113811198713999) (lf 141298385141798) (lf 113811198713999) (lf 113811198713999)) (lf 2105533) (lf 69827377979483) (lf 9297996768450533867548)) (node (node (lf 120407194820747) (lf 882782500697964556) (lf 120407194820747) (lf 120407194820747)) (lf 130306960629963) (lf 3522841) (lf 7527055302971760164908)) (node (node (lf 101716168335525) (lf 82471291600918) (lf 101716168335525) (lf 101716168335525)) (lf 8120901717) (lf 3490145) (lf 9298086866831360507980))) (node (node (node (lf 1812062219) (lf 17248206870) (lf 1812062219) (lf 1812062219)) (lf 1531963) (lf 16712081577) (lf 6420178589958019465240)) (node (node (lf 82209907429036952849072136) (lf 108862456578118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 117111478853765) (lf 69827243728991) (lf 7379454321087469649950)) (node (node (lf 8117414157133615939724) (lf 78073245089806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912858300615) (lf 3309861) (lf 9371756733043346669614)) (node (node (lf 7315234829) (lf 909834882371895364) (lf 7315234829) (lf 7315234829)) (lf 50033349713947) (lf 3506553) (lf 9372026969911710318676)))) (node (node (node (node (lf 872488965) (lf 1157516372826439688) (lf 872488965) (lf 872488965)) (node (lf 855780697969049742) (lf 111058593923146) (lf 855780697969049742) (lf 855780697969049742)) (lf 16980353243) (lf 5829873768000938803216)) (node (node (lf 81000834017446539126980612) (lf 2105462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4228341791) (lf 131957301805228) (lf 7600770212876601507868)) (node (node (lf 118208171548823) (lf 76974940848136) (lf 118208171548823) (lf 118208171548823)) (lf 14027399367) (lf 3195139) (lf 9150422816960100646942)) (node (node (lf 270361) (lf 11141070886) (lf 270361) (lf 270361)) (lf 16174948553) (lf 3195205) (lf 9371765743541136310324))) (node (node (node (lf 1543626759) (lf 738678858970333196) (lf 1543626759) (lf 1543626759)) (lf 16174686381) (lf 17114587343) (lf 7379454313390888255504)) (node (node (lf 25839664226315) (lf 90170758905892) (lf 25839664226315) (lf 25839664226315)) (lf 499769) (lf 16175177905) (lf 8855220867485170778140)) (node (node (lf 50029859676187) (lf 891787500795248648) (lf 50029859676187) (lf 50029859676187)) (lf 119860459298954) (lf 3211535) (lf 8043744273325080887326)) (node (node (lf 98967322140804) (lf 999534) (lf 98967322140804) (lf 98967322140804)) (lf 14765695172) (lf 3162451) (lf 8043708259921224646714))) (node (node (node (lf 110512261177481) (lf 738678859104550926) (lf 110512261177481) (lf 110512261177481)) (lf 3825655833) (lf 2105561) (lf 9371846788543219826704)) (node (node (lf 783713206245908618) (lf 141298385240102) (lf 783713206245908618) (lf 783713206245908618)) (lf 1450145) (lf 1702428837122097210) (lf 7600977378459460927516)) (node (node (lf 8043618172539944263818) (lf 76973599473676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8707854109071898132676) (lf 3375389) (lf 9371765739143089799212)) (node (node (lf 11342766217) (lf 82471560331286) (lf 11342766217) (lf 11342766217)) (lf 8120901657) (lf 3375473) (lf 9298140910026889052236))) (node (node (node (lf 5033385995) (lf 17248321572) (lf 5033385995) (lf 5033385995)) (lf 12819325083) (lf 16644964520) (lf 8043492068447412797464)) (node (node (lf 7674638256168252850316) (lf 141300801060938) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 116561924366468) (lf 115457138711704186634616894) (lf 6862972508620426952734)) (node (node (lf 34636696870935) (lf 10067230742) (lf 34636696870935) (lf 34636696870935)) (lf 8191291231262545068174) (lf 3244331) (lf 7600959373956556062766)) (node (node (lf 130303739076749) (lf 107759522168900) (lf 130303739076749) (lf 130303739076749)) (lf 122060556427466) (lf 3244411) (lf 9298239996915272777818)))) (node (node (node (node (lf 4630618117) (lf 141296371646472) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 8188248146) (lf 7583703087) (lf 7583703087)) (lf 6376087639) (lf 7600761199080276983824)) (node (node (lf 95118293082253) (lf 88520753037334) (lf 95118293082253) (lf 95118293082253)) (lf 4228243487) (lf 7584210991) (lf 9297870667660967264284)) (node (node (lf 819742003801809042) (lf 91268592222216) (lf 819742003801809042) (lf 819742003801809042)) (lf 14564270277) (lf 3293443) (lf 7896107270340352737310)) (node (node (lf 1319065) (lf 13288456262) (lf 1319065) (lf 1319065)) (lf 185823505580115) (lf 3342661) (lf 9298276004821570879540))) (node (node (node (lf 4764917767) (lf 1157533965281181708) (lf 4764917767) (lf 4764917767)) (lf 1499317) (lf 761937) (lf 7379481334988652527632)) (node (node (lf 25840603750411) (lf 141298251022372) (lf 25840603750411) (lf 25840603750411)) (lf 96718788214909369626001440) (lf 66528305913909) (lf 7379517370382741323804)) (node (node (lf 32437673615371) (lf 74774978871304) (lf 32437673615371) (lf 32437673615371)) (lf 59928551710789) (lf 3440913) (lf 9371927861033094037534)) (node (node (lf 11678318759) (lf 8707745990788493377558) (lf 11678318759) (lf 11678318759)) (lf 47834326425623) (lf 3342675) (lf 8855419042361449857082))) (node (node (node (lf 900812294115631236) (lf 88520216166414) (lf 900812294115631236) (lf 900812294115631236)) (lf 3825541145) (lf 9445732885817342951584) (lf 9150512881256066826256)) (node (node (lf 927837191354310794) (lf 141300398407748) (lf 927837191354310794) (lf 927837191354310794)) (lf 1613893) (lf 68727329366109) (lf 8043735265026314502172)) (node (node (lf 51129237069837) (lf 9530359822) (lf 51129237069837) (lf 51129237069837)) (lf 1695823) (lf 3490077) (lf 9371864818334892130348)) (node (node (lf 1342104577880981514) (lf 882790197279359002) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 14564384921) (lf 3482023) (lf 9298276018015710412876))) (node (node (node (lf 13624254603) (lf 17248583748) (lf 13624254603) (lf 13624254603)) (lf 8389107771) (lf 136355549610152) (lf 8043618169236979400728)) (node (node (lf 1237139) (lf 17247977554) (lf 1237139) (lf 1237139)) (lf 118211393167559) (lf 140754602934462) (lf 8855220868584682405918)) (node (node (lf 34636696838159) (lf 108861986488346) (lf 34636696838159) (lf 34636696838159)) (lf 5436465169) (lf 3506477) (lf 8043708253324154880046)) (node (node (lf 8707709976289488437388) (lf 1062957272118689860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 120960977551514) (lf 3375485) (lf 9372081032898448162936)))) (node (node (node (node (lf 13221568645) (lf 88519813791752) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 8188231790) (lf 7583703081) (lf 7583703081)) (lf 8523604055) (lf 6862900443329807499280)) (node (node (lf 6346382602072256233604) (lf 141297579900954) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819325103) (lf 8523735119) (lf 8043537106642709839900)) (node (node (lf 84628054252200188107210760) (lf 9127772168) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1486230763086635018) (lf 3416479) (lf 9298077834343338311710)) (node (node (lf 1315075283132653572) (lf 13556891722) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 51132995625029) (lf 3162443) (lf 9371873831031705026614))) (node (node (node (lf 22541666230281) (lf 1157554856002420748) (lf 22541666230281) (lf 22541666230281)) (lf 102266796671122) (lf 1827033) (lf 9371729694952907980816)) (node (node (lf 81605370723237347941498886) (lf 1157536166049300518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1564833) (lf 8523800631) (lf 7527109337371195686940)) (node (node (lf 102814874558611) (lf 9396142092) (lf 102814874558611) (lf 102814874558611)) (lf 100344827939109294114947084) (lf 3211543) (lf 9371765736944066543656)) (node (node (lf 22542605918217) (lf 891795197376643094) (lf 22542605918217) (lf 22542605918217)) (lf 122060287959190) (lf 3375457) (lf 9372026955618059157562))) (node (node (node (lf 1006739467) (lf 141296774594574) (lf 1006739467) (lf 1006739467)) (lf 12416639129) (lf 974919) (lf 5829873772398985314328)) (node (node (lf 26939175854089) (lf 141300398506052) (lf 26939175854089) (lf 26939175854089)) (lf 1459212463588810756) (lf 114852675792886373586534460) (lf 9371927859933582409756)) (node (node (lf 85837127663781805736280076) (lf 882783600209592334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 52232104534031) (lf 3490079) (lf 8855419034664868462636)) (node (node (lf 163831125229578) (lf 84670314856474) (lf 163831125229578) (lf 163831125229578)) (lf 16711884953) (lf 3408249) (lf 9371927887421373104206))) (node (node (node (lf 1155085) (lf 1318994) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 62129722466349) (lf 9372026936926361485336)) (node (node (lf 30238650343447) (lf 129753177604204) (lf 30238650343447) (lf 30238650343447)) (lf 14362984647) (lf 1056889) (lf 7379517371482252951582)) (node (node (lf 87421577519247) (lf 107763145932836) (lf 87421577519247) (lf 87421577519247)) (lf 5436416017) (lf 3350935) (lf 9371873826633658515502)) (node (node (lf 7449468967) (lf 107760327770180) (lf 7449468967) (lf 7449468967)) (lf 6241869853) (lf 3506557) (lf 10805583988))))))
set_option maxRecDepth 524288 in
private def p16238 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a1bec2c704890c1600d81f6843f0b4416381f282a7054c0f0847d010e02a441f421b8a12141c282850309f2113c22487a90f461e9c10f879b06fa0f2c3d084770e9e086c23e84ad0ba614842cd859d0bc20c122cec59d00fe140c3818673043e1e6c22982d305a200e402080f30c85167628185090f46087c3cd837d0a0e1e9c28287a908ee1d3c23e84f9043612b42e8851f0aea2a3447d84b50f1e09fc16682c703d2066c12244778a06141c3d3821f0a0a1ea416682c70b3a12d43c782450a12141c0d284768bc30b5c1d8459d8a06141c3d387030ce6096c28487a3043e1e6c1e5837d151a14143d484f908a6112447d84c308f617943ce85230b3a297418285e105ae0d5252ec5030e0619cc10f879b0072010454386428e071c0c3d0821f151a113c22482d1058e0ec452e882105d602540fa47038f42140c28487a30a0e1e9c54685050f52113c22482d3059a0b1c3a7847d11f612d43c783b1048a049c00f86bb83a606b22f0c07f0a0614243d185070f4e087c3cd83cb06fa13e412d84c30bc21484381818f0a6e1aec04b8643044203a2381c07f0a0614243d185070f4e087c3cd83cb0a0a1ea427c8a8b0e0611ec32180990f39208622782d3059a28cc09147a18a06141c3d385050f521e84259888a90330694122421f8a0614243d185050f52087c3ce847b151a220a3cfc01305b9087e546821f11051cfe03b800a843f087c01c8a8d0a0614243d185050f52114c227844908fa1cfc3a78a870c861e7c1aa807f013a1aec40c83b10f411c0e28285030f520a0420485090f460e0411081910a0e1e9c27c82d30e05206628285030f520a0420485090f460e0411081910a0e1e9c27c82d309660f1c381c4c30bbe178428f85210aa214dc2e1815f01ca10ec09481730156050c381479f8a0614143d4873f0a0e1e9c27c82d705c61e8425983c70802130c2ef851f0b720e921bac07d0015087e54685030a121e8c28287a908a611241ba847d08f61d3c3ce873f043e2a5c1aa807f0132027432186bb0322088420482810f3e14d428f855102c11cfe28185070f4e113c16982cd04b61cfc0938672843f140c28387a70f4214143d484b31042140c28387a70f420f1c28287a9096613e426185e10a4214dc28487a306ea11ec3ce847d0e9e2a342298449043e1e7c18c83548f3f01fc04c864303222a521baca8d0a06141c3d385090f4614143d484f910320c4c18c821f06ea174c29085e10e7e1e7c3d084b3078e130a39fc25904b61cfc02886728f3f2a3440c831906f3113c22483b086eb2a3428185090f4613e42298449088212b41bc837507021e743cf864306aa03ac1b9421f843e088439f804f0c852a5e54685030a121e8c28287a905c61e7423d831910312a561c080e8951b140c28387a70a121414227844909162a341e383cb0f421e6c549c2e307512a46110838109592a3e13d84de951b1424282848b091a140c22482d3058e2a3454786bb013a05a2547c4790a06141c3d385090f4614143d484f9089e0b4c16684090502137c54585f90566096412d851f0e7e19cc2e88127095a01441be879a951b140c28387a70a0a1ea4227844909660eac3d04a8b8502102426184df0bbe2a262fd85f8950f114c16982d1013203ca542c5070a1211ba541c5670b2b16f42ca45478a4e151a540c5070a1211b253fc1350996228253ec4b5111522b641f81e3115929ee035831e94f30e642d9c0030b66173428a42a180f2002a0a2c2a1028a0612352ca7904ee09cc3524a798d4209fc3634a7789fe0f1420b843a94eb0e2c53a4143858211040c2413f828604fc0054285850a06540a081648ccf02d4059866694eb0b8c18d486d80ea002a0a7c3d9075505360a7800902990c261c2842710da0c2422b832507b20bba437c2e308260d42436c40b081a0bba338c86f10da0b52336c66d016219c23b7c581056d0c261c2830908ad1c5638a80b501661bc238ac71501621dba184c30906dd29ce23089948b8f01d404f45ad8a4e172a292c5250b8e10ea1a0c27f080a12040f483410aee17242d646038c0a180a29fc5ed0a7d22de1cb88b5827a16c42a4c5dd0a9120c6418882f05a908ae1158283034a07c2439c8b5116e0b522bec197024a113c16a455382c209042a985e30af921c6438887305a928e618f8a3903b904960cb812494e315bc2d84a6f8b7a17ca536c45d127d29ae2ee853089e713ec2794a698bf61542533c2b70baa175c2c24a658b6217be2ee85ee8fc3142428285030fca126c3f04a638892110407c83f294c30b44160820894bf006c1aa4a5d85a20b1c012802303ed296e22982d305a202640774a5994820c8a288c5110005295e038832314ab28e40ef4a5380d207f40ef45eb80e617aa28ec51d0ae514662b885178006146428b4a51864628e4516452f8bda14ba2d0c01f001515be2ee85a08a2715bc0cf85130ac9293e284850514852936011834505dd292e2b1856c949328d42d745b58b7a16d2523c5cd0b652916185846c94870d0c24545eb8046002a2b1c5eb0ac5290600185a1147f17742884a3d80e20c8251dc019033d28e62b88a378b7a169251ac5eb0b1928ce07b800a9463000c2b185eb0a1528be039800a945b01b40ef4a2b8bba15ba514c46108ba24123f7c47f09021fba513c46308ba23a2512c1ff1131) (q (ReplayFast.packedGroup 6 0xb4c16880510cb603cc025804d08e9014628185070a121fcc06f87eb01ba1e5409280c904b201443a140c98a06142406e879501be1fac2c0818d0a0a140c28487f5050213e409282b70b82113c16982cd058e049c02880c9003a0912064c2d3059a113c09380d900ae208428185070a121fcc1e285050fea10240c6809109f2114c22080c90e72108414b843b0f0e0dec1bb80a30fc619cc0658327061a0dba064c5090a061104169810d04360a2c14987bf0f0e03240a2405185a60b3422781270072140c28385090fe60f142e085350a0a1fd4204818d09f2014402487c306fe10ec53b80e708421fc40558739020e051c0a140df8a0614242c085050fea0a040c685070fe613e408781110e72086c1288295056e140c28480dd0f2a141c22782d3059a049c06f81250cb6012c23a412581221424281821d04321d0c115876281bf1424281804d00a2196c10e874281bb16042ad85410a0a140c28487f50502063404885070fe613e422982d305a2095409f867f028210d41e283cb0fd61f0c33e810f02221ce410d8295056e05f405580ef0cb6037c2848503089e0b34156821d01ba1d0c0be80510e72043c09240df8a06142428387f302820f2c3e183c50fd610d42a0813f0cfe09542c0855b0a0a1fd4140818d012213e4415810f02221ce410d8295056e05f410e80df0e86014440241418a06142428387f304aa14143fa84b50bbe13e4261413f84aa06341e7811c8123141428185090fea141c3f9807f0af619fc0c783cf04b61e6c381879b0e9e140c284847f0e7215ec33f818f08920b4c1638165025201d409f809100161efc2fb8141051e14a43f88559083a05e2048c5050a0614243fa85070fe602443ca84b504f61d3c27c8075027e002c3df81410fe20ff426584da8f3b063c20486428f371424281857b0cfe11fc39c81010fd603ec3c9c44f08820efa048c091059a0b1c2f082448bab063c2ea45438bc6150a3a7c0210a0a140c284874e88ff11fc28185090e42002c01085050e9f1fd428387f3059a0b1c3ce472188820b4c16080f701f2060a381c6e10812190c2ce811c8b07160c15b447f85a601cc23f40918f421c840488a32840f147c2ef84c281231424282850305a60b44160807300ea1e4c10381430f0e1ce4058865b0126024404b8493043e1c0c46147218a0614242bd867f0e421d3c3c987a1001614143fa85070fe61e6c284850308820b4c160823501f2086c0c180ff0e710df6166837c8f43142428382d1059a008400d81d508dd1e76122879b94fa1e523c9c5050a0614243fa844908820b1c160807300ea01dc13883f510c61efc26587f08e9f1c8428185090af619fc229844f08820b4c16882cd058202ac0c38739020205b43f5874f0f26002c010801b0046075407884810cb60c6c05982f70fc51e4e03a870311351d3e07c886a8e432254284850314c228943c347038a12140c16882c1015607f410387868da70fac3f8457b8cfa03dc369867d01f601fc284850308921104169800b00e601d403b857b02861b8439c8703043604443f584210e421d3a3c7c201118d1d3e28285030a121fd41408409031a0b1c160815f0a9e14a42ac8179051e09c43df47038a0a140c28487f5050210240c6844908820a543a7815f0a9e14a42ac8179083a1c0a3a7c5030a1211242208721825e1c0e1fa87f08da7113c16982cd0036049a2bdc44905a60b1c2bd467d85a60b3422781228ce71424281845308920b4c16882c706a20ca403d807d064e1fc4077816702861f8c32d86e10e7202cc097884c8a8b17242a2465380f6002a321c28102c1181625a8a8e8b8710ec29cc5430bc6170a291c5230a7117ee3028558828f051c00545d5824216740b0457586e20bfa23fc0750285087e28485050a06087c23f87f48aa703cc32d453d91b60cdc478447f88fe1d9210fc5090a06087a240c5090a0e11d210fc47b09021d8a0bbc5090a0e114c227831b08d9025e04b859b0a0614243ea85050fb605dc23e821f0ead09fe18c82ea83432a0c0d042418a12141c0e7846e82ef166c44141538a4e14f2051c2d1012e140c2cd85050fb614243ea82c703ee1d5c23e88ac812f2a14283850908da054c03f819b0a0614143ed85090faa025c01c804f0ca60644110838101d214d428f857501461e4c0d2875708fa09fc0f440a38a06025c028867d009e194c28387d90a0a1f6c25a8176812f140c28387d90a0a1f6c2278449012e12cc1d587c8812f054c010807f0336141c28187d90a0a1f6c22982d305a2028c32980f100e6025c36980a708120a040d2879304aa06342a9409782a6166c28185050fb614243ea80970eae11f444140a382a6008422482d3058e036412081a50152028c2bdc07502c90906281844f05a60b343c985d502ef141c28187d9079e095428287db04f614243ea8381044206440a9807f033613e422082d3058209042bd851f0a6a15042c080e5023a0adc05580fb02ee061c39041538a06141c284844905a60b1c0b486d302a611ba2eac1270cf9054e28185d50f26166c28287db0a121f5422982d305a206940d481d30eae03cc0a986528bc3142428381cb08dd175628185050fb6141c3ec84b50a12141c23781cb1192117448145d385ba1746541819e8b3b15442fd85408b371414284848a8a43148c2ea44778122) (ReplayFast.packedGroup 6 0xc362688a650731046607a817f02310b9e2b984d10afe17d2172c4cd099603ca169c2950fbe13243ee42ad91f20d6c47242958a0a140c3d787b3098e1ec2149c071147109fe3a584990e9109ee24c878284b31d442648760809b013412ac4a3093a00e2026c50900a212643b586af099a0132128c6390ca202ec311422b8456189405d863a845702cc05a86f4843f1f3c3e6847d0ea9086e38a8648840f05b401780c1000628fc29841e7885213da0c3c38b081a115a0b4c5010955059610b84a882bb0a0426e4147803e09fa0a2c1910112101c0b0410f831a09f40438160821b096c1e7843b0a720472079c5050a06113c079844907621fa4445814510ed03ce284850701e60c6423640f3821a05740a380731052222c2828503089201e416382d302ce1b8c0a085070fee114c22782d1059a03cc093880b0cba1a0c01f80410112021c3a287c50fb61d9453a822b021d057628285030a0e1fdc1698453089e0b4416682c7003e008c01280f3048a049c32e87990d06222c40584b700821fa417387c4828f002c28285030a0e1fdc169844f059a2a044458319024e1a0c0a387e9096e1e6411a80f70e421ea443380ff0e79051e2278449075505062848507148904962e882de821b05040868a81061604944454141821a141428185070a120b4c22982d102821974078831308d9050608681410626050400e80d903a6015a0a0c10d0a0a140c227844902821f14445830b076221dc3f48145874222020a0c5030a0a0b4c166844f024e05043414143868a01dc05041418082202a086c84b10f60434443413f88061752086c5050a06114c22083630219049628285030a0e1fdc2278449059a0b1c12283b1021f1e6425b87e8821b0dcc3f241078b9214ea071c2210702039206fc5c90aad028e05186df0d9204e434c40a381461c4c09787bc81bb0b8c1aa40cb8a4e1582064ca670959028e09a812d0e6d014628180510d61024613681dc80a31414281878d0f0a29fc3b6404d826a2282025c04b0c36023431a404b8112022c35340398a12140c22482d3058e024401c81690dc100e604885030a12114c16982d1007203cc32d804b012e0224414404b8a06141c28487f305a20b0416382cd009603ec01c857d0cfe114c169809101e6196c02685050fea014425984b50fce1e5443787c309020104402808710321d8a028c45301220134224835308f2140c28385090fe60b4416082c7059a012c07d80390afa19fc12d83cf0a0a1fd427c8a8a8073140c284803901be19fc28287f508120a0402885070fe60f3c0514051809603ec2848503089e0b4c16681290191013602580fb0a0a140c28487f50502102428387f3089e0b4c16680dd0252013401c80510fce032c1e380a3831a096c090859d02b9014602680dd0a12140c07187f100fa113c2248a630b420ea2026c5090a06038c3f88a630a12140c028804d0fcd014628185070a121fcc16882c1058e0b3402580fb0afa19fc12d83cf0a0a1fd427c84b3040e0142026c0dd00fa002c1cd85030a120b4416082c7059a012c07d857d0cfe114c169809101e6196c071800d020e1f0c0208805102e02241cb80a30b5e013428688110b1a0b82083c44f08920b9c1d440e3809603ec2818509089e110416982c101c6106420e84170fc61ce43f5818706d60ef2080c1f10919038e06e8129009603ec04885090a06113c16982cd024620a433f85030a0e14243f9825b079e14143fa82810812063404884f908a60b4c168815d0aa2147c2a085c1024210ec01c80e30aa5037e02580fb0cf903762818509009603ec169844f059a032606480cb824619fa064c5030a120b04220804b01f60b4c0c18739089e04041df87ea809b1424281801f05ca0322025c5050a0614243fa84090a0e1fcc27c82cd058e012c28f85f9009a032c23c8605048a1e52065c04d0122142428182d1059a0b1c16081f70ec6032c06e81e51061037606585030a12024416382d1009a07dc0f387628197140c284804d0096147c2fc85050fea102428387f309f218141be8794809b141428480cb0916142428185050fea141c3f982810096147c2fc840909f2032c23c84df09661f9c026844f08922a4a065c04d0096147c2dc85050a0614243fa84090122141c3f984530892032c1aa82d705c61f9c25983c70749032e04b80cb012e024416882c7107e07d410f40cb8122142428182d1058e02340fa8762809b01340e98480809b012c28f85510a0a140c28487f50812063404885070fe6114c16982d101e6196c06584b50f2a190c0438763034a120428185090096147c028804d0fcd032e28485030096147c02887e70bf2154428287f50502102427c84df08f2140c284845305a20b4c04880f30cb614143fa8409031a1124321808901460d5417180c98f86140c284845305a20b4c04880f30cb6113c16681271016010433f40518a06142422982d105a60244079865b0bf216e42a885050fea0a04204818d0a0e1fcc27c844909660f1c26f84790c860e9404482d706aa028a026c5030a12114c16882d3012203cc32d804b0a3e16a42a885050fea0a04204818d089211041bc82d705c6025c044837b02be0cf4094831d108e0fd4369404b8a0614240c685070fe61504025867f079e096c08e404b889e0b4c16681230122140c283850908a6))) (q (ReplayFast.packedGroup 6 0xb1c160819100fa01ec194816704e2013414a88f71216218c1d082010ee901362848255009a09ec02841918882113c08082ff077e03dc282850909160d2424682d1058e002c0f88165834e2a1204cc2d70a121414246848b0202114c227844908820d4404c809b012a002c39080f7019e0efc2ba40db85ae0064054409d91261394447404f8a0a1424245804f11de0d244218a4f11ae005c1998905120623cc1d082e10b26291c51488c7037609342f18898809f0c742848505091a122c08084790a0e140c2298441120a013c1b8885b14b60d8c0dd82ff0f2603ec0888115013a036c31e84bb0c7d036e23c85050a12122c2468453063a1104027837110b6296c1b1810103760bfc3c980fb0222045404e87fd0a0e140c27c816506b20d7c05d860b0c4e18b4314862b0532096c1e780da82cb11e4282850909161234229831d0882013c1b8885b14b60d8c08081bb05fe1e4c07d8111022a027448285070a06195c25d865881b7085c0b285cf0bb2176c3018190813b1ff40f083330a12141c282850309f2146c04e80b5074a0e6c14c82150162096c3928729070212a42ed82bd04ee0a4a04ec7fd0a12141c28284f908320d641af83b50166096c1e786f70df6088425485d90a8a149408f840901b61a1c04e88428833142428385050a0613e43bf87790efa1dec1c082210952173c2ec85db0c061bcc12d83cf08460a6c0c8c2bd0a4a13540c8436388322412027c905063a013c1b1841988c2231a1b1c1b7039e1424282848d09162a1c1b1841900e6026c067872100151066080831d0a1214142458453089215ec1a843638202142428382f708d9013e08085090a0a123424582fb05fe0d8c0dd81b70832013c543441988820b0406980d500f204540c1436382020bec2848505091a122c229844905a20b34542814106260d440f781d48203108447484190a12141416882c70bc2040421085ed09260d8c42d817708a611041b685ea892710842f088b102ee17b447785070a1211bc0de850505a20b1c24985f903e1124e03885090a0a124c199834d063e210c2cf81e30ac614aa210c5ed08a611041b682d1058e181421085e103e209fc22d88a503c620da210c45b0841186e10081ff10a5181622e860508b622ea302c5090a0a05dc2fcc34d091517ae03985eb0e42035a13fc5090a0617dc13f874c8bef095428485030eb2126c3ae45f180c6076a2f6ca4f0a12141c2828453089e0b44163846d091a122c237831b0692074c0f8420b8416083411281b887af00ac01a8922824f045c1eb81268bc70ee41ca45df945616f22eec51903b90a0e0e581b8848f071c12381b884470a0c11182d48baf20f441d82d48bab14640ed45d18742262a1edc3db02451736117849c8b9703dc4dc45c983a60c4c23845c5872a0c042e0c3b305f916fe0e581b68b0f161c2d3457d863215f22dec013005214422dcc1f903bd02a648a801312fd02960548005014916ce518819e8b5f00440da84f48b5b0984240430f861e0bea2d5c565145607722b4c56905c116a62b88595146e0b74289c513063d09262b482dc839b073412481b88b4b0e1c24e45a1864629c41cb458d829606540b184568a770f9c29d43c7878e15c22c5c5b30729162622c89888b0f14740ed4585860e0bea2c0c30b05f515fe0df85568afb007c17645158a2a0ada2bdc30b05f915e61ea84808ae7292c0ed4569946a000a2b0c26714a5157e0fe81da8ab30cdc3cf45578022067a2a9c3230aa30ecc2a6c35705fd152e1f382fb05fa0d5c1d9853b864629c4293453985f616c41ab856f064513d60dd81b903f206f427a451386020d5c17d44f58a26076a047c02701b6003c28884f5011d14d612681ba8a67167c2d385630a3a067c298c1db0a5b06f40fc81b68a5700540cf4529872a2924170452787ce0e620c7c52109c101361f0804c821b063c086451f89fa2a2a09fc3c9027d146e333866c82cb14040b2415d89fa0572278c4ff0c0906360c68642898713fc26144c189fe13020afc18d02bd05660c6815882b706340ad4161831a0582277c4fb09dd064627d84f081d3064407440e583220392090c18f024104760c7811c823f063c08f44db89fa136a26ec4fd09b912a628084a88a2b17242af44b18afe12c2287c57f0a9914362eb85aa8a17175c2bc44f78b9a152a27ac5dd0a59138e2f6852a8877172c21d44e18b8a10ea26fc5c1087513162df843a856f161c15b44b78b0a0ada001c50b000512c628d8002895b143c0014179831605e20bdc18b02f5039e0c880e682fb062c0be41e78a06079a0a1c0230285038e0c880e28957140454844a384aa1f82078c19901e103be0cc80ee82cf06540b341838326060a24ec5090961049e0cb81268247065c09144818a0e13120c2c193030911fe28184f488eb141427144118a0a1382142c411050910d62f1856888530adc21d85ad0b110af615b858b0b1108460bf80d08417082c15e8210840f019c1034177848205da210c45d1175106623188c6882f116c46343cb89a229bc2d242d38a2a000a14ac29505ca141428182d2878f16f429943b58df202cc31e43a58e5602c432c439b8e4e02c432b438b89661e021bbc5cd0be10d8e1b1837711d10df60fe878e86c70d841b188e086f323a41da88f286ef0d74477436f89ca028a19ec07114a1) (q (ReplayFast.packedGroup 6 0x20e0cc81950106021430a40c78712031a0d8c02103de06c216ac3e907310b4618982fa843f00cc1ae821f0a210b36110838102d10b1e1e1843f07810b061f4839683db0f641e882fc83d707b40f5804c855b0e54152ca4905bd08160398205019e0a940dd427f80f60dac196425d876e0e52016c1b90546097401641a9835206da130c1cb04c206e2063c227018e03ba0c5c3a1031503ce17d82ff084a03ca13dc413012d09a618182dc848310bc23f422387ca088a11cc1cf036d03ce1e980f2845b0d841914223864629c41cc421f8ade29ea107c1cb08e507260cc8197003a07220fdc193032e0e2a0e4c1c900a5062e0c582e0834316dc1ca419180d212c20c5ca49072d049600c812482bf10245448a6909ba09b40af418786860cb2091c3df024505962ce811c81e3029c050822d01e100b60168222822b00b42c640f3805a061a04ec02d0611025e0168456809b0b54016c893005a03cc04b8165112600b40798097009a134c1664097809a062c47c402d813a241425d809d120600b404e8905009a23e444985070a0a134c3e08239012d00b6449809d120a139c27485070a0a1324134826d097600b404bc4bf0f4900b6482802d0a0e141416882c1046e1e5c08a87ed06f2025c44c824d05fe08241b581910f1104563fe85070a0a13e4227844105a20b041df8115022203ec126873b0d020824463817904a61e240fd85148317134c481417787361cd20a0c12f0d8d03360d082de812f23cc1dc8904811f0e8429440458da21c7409687ac80871a1437681350dd500b601688928073148c2aa402d809a00b41668042805b010c2298449009a00b40a0834f0072139429e80450086114c224804d005a05041a78441011e0fbc04b408f808a010c2298449009a00b40a0834f007213b427585090a0e11b41d2850509f20b4416083e307d6131c3e987d70936129c24c87730f8e083c06682f701561c7c3e5818b02f60f1404740978072142416882c10f9a126c1048770808b010c2298449009a00b40a0834f0072139402240398072025a022c5e108a61124026802d02820d3c22082d1058e05dc0f983ef0a12141402287550ec211ec3af41778086114c224804d005a05041a785090a0a14f404b84c7092a1f4a022c1e10a1214143f7821e80872414016814111ae141c016831f08a611240268141069e0e942828337012e05dc2298449009a00b40a0834f074a0c7c19b80970a0e1424237846d00860c040de88b104aa11f425d87d080870e9401681410a12141c236831308de06f41808453089201341a7831f0bc2142428385051206235c40e88c709a60cdc009802b0ab21f4c3eb858f09c60114021846104b60f3c1c08221098205a429085e482ef12ec3eb40cb84da077a016ca2708a611041b6802d082e22ea016c2c705a201342f081f304821424283846f074a01c406582ad005a0d641ad81e5102616bc13f402d819601341d282ad0a12141c12085e100e211bc0de88e9103a22c401681e5002216ca065c5090a0e09042f083a5058e0b4402681f308de06f428280cb103a23e445881e500221d643ad819f08f60df2065c3a5009a09ec0bb82d70bc20904283850908de06f4065856508b6204c45281e50aad032e03882c705a201340f98a2b0ade013c191833b066a0e9c17280cb0bee076a1d3c1df03ba084c25181e50681064630d8190874b23bc22c88f0842301e4108439b8f7604b436e433d87d609b419e421f8a12141410f438b849a045a1bec04f146e159a1b7c3e7072d0d8e037832286bf006416e435991520d6c452431f809a23e201cc03908f603ca173c4e506190b3622c88fc85330f1c0604295898e1c4a149c077068a0cb213dc45b11c9085e037854a83230df442d40cb809a0b4416682c7058224040f28872811f032c21d404d809a0c04540404d809a07e428485070a0a0b441638191028211b418c848d091607841a681f10bc2023c10b8813106e22ec03885f1001e00ac28c421788c620cc40780710be2003c0168518811f0b440c88141058e1424282848d09160d340f885e1011e085a0c8c04d05a20b040c88177041106462cd83330a0e1424237804d032206d42f0846d0626023c282827b11a2228c408807100220a4c27a427b8a0e142423781910bc211b418981bd0a0a09ec149c1e1091909ee047804d03f20954454880d00e2004c0ed82dd146a15b212ac0190ba507662c88a2b03b1085e4708463117d08560388587063d0646530804c830b14640ef408f8a12141424685050a12122c1a4804d05a20b1c160808f0411059e17381de82030ddc268409987ca0e62027c071063d0136027804d0942125c01c404d82020504026804f0132236c27288de813302640dd804d0a0e140c079878b11b212d411b87668133026402681010282141c281878b01e6113c22488d9074e0e2a0b2c459121102660278099009e139422e88ca81331174467408f8bc207c2028c05f011d01360808099009a0dac282850909160c9c1928349009e123416882c703e2014407c81650015014622482c70582059c138805104020b0422081850a06218c42f836f1099014616082c704e211240b382d7089e0e9c02881911216139448441918322139447a889f074209b43b4419188b22432026c44905ae113c1d385050a12122c04c8349009e) (ReplayFast.packedGroup 6 0x654348828f04f209dc16e86db04b60f3c0ca819304b2110c15f88ff08fe028c0c981950d22108c27e81990c32062418286d904420e0415e84290bd2135c261430588aa0b3c24e42dd84f2096447f8195033218640c982dd0db211ec23e80450d460b944118041007e1b34235869e85cb066422a844b032e0b94235831914be014a172c199058a0b3c0cb805b00aa074c18242dd832a066430c819708ce119434f805b007e208a157c443057e11fa12cc443057e11fc12c42ad8332064c30f82210e190aae0c981950e1e04bc3624141832606540a042a9832606540cb8661025e19a214cc6db025a1cca149c12d08121cd213cc193032a065c337812d0cc9096622582c508ea06640c9819508aa028c13c82690c8a0a4c14c8219044209642e687b685330654360844b058a11d43dd84090502064c38584230536065c33b81990c8a13ec0c48299057a182427982a90f6e12ec3dc84650f560dfc1e684288553062415e85db03320b34322429983261c2c21181970cee066432284fb0312095c12d87410f72119c3db838108d605a43d585d9079a1492149c193032a028c22582c508ea09e41348455059e127424a87b684f3064c0ca84cd099205da134c193032a131c0a0c1410e2102761a2802305260cbc13f809d05d5079e0e781b900b211cc12f812283ab0bec17f830107660ab20cfc1e3033d0706034855e837f0d0c19741a380da12c20cec06f0a75062e17e838505fd05f614c81de82f70b541f488b482f3004c1344165804e0d8452c415b803628ba0acc39714ca133a0a1c187084e0cba000c00106b1040e1858470810306640ca82c508aa112c167834f014a05640f940398412033a000c06303320654000814302ca0202000c001064a0204031817902060bc4228845502ca006c18d815b007105e60cc819500ba02840b2c45b1081056e181845b103505660cc819500420282040c05d010204cc43c40ad87720b9a040c0691091017e16782bf041900e6040803880030f84056805d065a0ccc02f8199032a050c43a88890002062a02fc05d0332064c068815900be21220acc82500be209a041c19903260342040c199032a020c32380810d9504ce0cc819302570dac068411b88c6116c462410388b6235207ec199032606540038102815b02b40cc8193032a0174034885700c6049408d80fc824b0b2c16282cf057e175a07ec451033206541628455059e050c07e81f30692028413f801b063600e446988e30606205207ec1990326065407e80a482370084081c0a101fb0c9406840b7816e01a442a40b780d62122057c303007102b603888ec810b01c4036889c807306640c980390c42065c30681950c2a209c00d802105ba001c002800d05960b1416782bf10121fec43a8671015a0b94042864b08060f2405780b701fa05e421181e70c9d03f60cc81930c42065c30681950c2a062415f812b03ce193c211817d004e0cd40d18257038209e4070c11d019b150c2c140b78ab61574534854302c20abc08e40af85520aac0b28160815b06640c98621032a18540a5864d025e21a2042c2cb104e0b1415f82cf004219c400d8809001a001401c82dd10ea02140df8871037a06dc0fc81c10332064c31081970c1a03f408d87fb032a18540c482e50c96100c0568511034628ac13c819d02c2037c15b828f03ad02b60ca81990072185416e82e50c96100c15f81930c4204ac0ad854f0bf601a40f3864f08460a6c0bd40858332064c31081970c1a03fc32080fd058a0b2c16782bf0ce218bc19a81d5036a033c31b80b7109100e6413801b00420b740038005001a0b2c16282cf057e202443a867101c200ec01f8103015e10dc1ff8403019a049413c8219010a0cd4056812b01ca00e40ac4085901200fc01d82c505960b3c15f867110ea064c37380850e3102be0028007104e008400d80e10206202401f803b058a0b2c16782bf0ce20b7443a800d0326065418480af02961c64434813306690c260028007104e008400d80e10206202401f803b05ba21d416282cb059e0afc338800d03260654057814b066a04ac4344103901200fc1658193032a0b3c0cb868b0d3a075408181b5022e1adc07f8864820706540c9868b0332033c18486a8815f209c00d880901c200fc01d82c50596008416782bf0ce20b7443a8007000a00340c9833b0dce02160ea833508a2110c0cc8193032e02bc0da81170dfe2194081871700d221240688071010a21f2057c1990326033c37880af10910cee43a82c505960b3c15f86710332064c0ca8335015a04ac424815b01a21554286833b04aa0784052832506b301c443e433b8332065416282cf06660dec05281f300e211e419f43358332065400182490ac60ccc19a819e81c3065c0ca8663032619ac0708129025a19d419bc2c5057e09c2184c0b11091090614084da81c3065c0ca866305ba209c228844b075219e4201815b14d221fc43a839d000a001c0c988690292099c0a583e10cd61fec00d88090312224412080b1015a03840b3842309bd09060c98005032e19ac2218199057e2124068824108fe0c22120c197032619ac15f854f0bf605ec21182410cf5068e00185630332065412481a306660cd60f080a4863f06640cb81bd007e016c4014309853619ea172c45108960ea216ec023104d0216192827f0779)))) (q (q (ReplayFast.packedGroup 6 0xa32072c0ab03260534070812d0886065422a82bf06ca1c8c1b982f70e5e107c08740e38312038413a876f028a0af430084b70a4606640c9814d025a189406e84790886065415f80e301ca10cc043808900860114244817702ea13720a2c19903260534070812d0c4a09d406e8479032a0dec1c08045051a120c24381770086021c0af40e3896e10a4291815701c903860cb867702aa096427f81990c8a064c385814d03120b1422580e30f6e038414c40e383261c2c0a68443032a0afc071829b021d038e0cb867702aa09641e7814501c60a040cc864501ba062427f84790a3e130c3dd85e9090a0af410c875082ab05140718281033219140cb8677029a037423c8189066a1ffc06487b708ce11943a0805b007e207a0a2c1970cee096c12c82570e820acc162844b08ce1edc208815502ed038e162844b05320ab412c84b30f6a12d43c881970cee096c0a281990c8a038c3a8808704320a0406e847908a20b2c162844b048a0ec40cd82e303d21eac1458576855b066432280e30ea208640aa87b709fa0a040cb8677029a062419a846708ca1d043d5825705160ada0a2c1990c8a038c3a8821902aa1edc04381970cee06543d680a5028a09642338465063e1d020a2c1990c8a0dec0718751010e086422882cb058a112c25a84b30f221ed412283b103360b5c1a040e38332191416582c501c605dc0a2821d04421d043db846704b212d440c8790828b038c0bb8409033219140c9870b01ba11e4221845502aa1edc24387ad06f602240a285230a1a039419f80ab01660ab20a2c1990c8a0374071817702aa1edc24387ad050215540a24155881213f40cc8645032e19dc0c9870b029a037423c8189032a03841c08259066a12ac2ec85db0a42041c0aa874108d60abc3d580a3079a108c27040e38502066432280dd090a12243db87ad0112101c071855502c1038e0cc86450702088406e847908861154291850d0a42038c19f84a901560d84156c31d06e21eba140c2c508960a0414cc4110f750326110838101910a560ca81990c321b040a680dd0432088435184850519063e1c0818f09550a360c981950db204b43984155807e095c0748155057909660a682590f7105de0a68193032a05da12cc193032a0a62129c19903261c8c32a80b10eed09060178a58842b01dc1a4832e83ef110c22a8370838b06640cb81d300a5070e28c85f0836701ec0cc8193021906961b082010429037606e814d832606540a6886882eb11fc0b4c1690996132439b4169852a1c2a086c1f9019d037622182bf08fe043406e81390326065409a83050d2609640518495120d043e23f80a281bb06640c98455059e043c30f80dd0702127438640dd88aa0b3c24e810d0552037415583cf0312064c0ca810f0d120ffc19d82af0146106c29285d90332187c3868495059904862a3812081bb0cec0c9810f021a06540d280dd02ea106c0da40dd8326043c0ca810d05520f241e687090e0a0abc05180dd08ca0ab40c9870d034a066430f82cf057e11ac372803f04ae03a429b8107086a17640e181690366126c10486ee81bb064c0cc861f032a1a2422a844b00fe022406e8706834b064c0cc861f07020dfc38684650e0905d60868193032a043c34483ff0332187c15481890a4a137c21d85ff0ad629a40a9854702ea1c3423384650dca1c1412b82da82eb04340c98195021e1a241ff81990c3e0aa412c82c508aa112c252822102ea11d40a0815d08f611f43838043038a1c240d286fd04a61e7416d807f01ba1c120d2c1930332187c16582c503ee01fc074803f048a069437241f7858a115422582cf03ee0d540d282e308e107160c981990c3e065434482c5059e12e40c686fd00fe07dc0cd81a50dca00fc12b81c482eb064c0ca8689058a112c12084750e21043e162844b08ea06640ca810d025e184c18286c3070208840c982af014613ec087841d055209640c4814107fa23fc23e847b0d421afc0ba82ab04b60f3c214852509b2179c26141758332065430982e51046010401f86bd08d61a6a087c19503260b72086c10f08aa0b3c086849d0f6d04360cb810f0cee04c43dc833b032a1b040cc864503261c2c0c482c508960a34070c221079e096c140810d02ea05c4070410d850210241c08221079e096c214816f02190cee12c8800866b064c385819505bb0a6c0da428d88ea0e6a145c545079a0b6a087c19304f20b74096810f079e1ccc098c45105961202087c19305ba04b40ca810f0dd204c40dac2af0145033612b80cc826309e412b8199032604b43128275031213ec14880cc821f064c16e812d04f2043c127825b0e021ccc08ec4510b59043e16e812d0326043c146828b0dea1c040da82cf057e0822087c2dd025a06640c9862508aa0b3c08782210239043e0c482dd025a04c413a85830a8609e4087812085b7010409041318326140427f873108ce1cca087c19305ba04b422a82cf021e140408ec49d0e61043e16e8193025a09e40cc8625007604c401e84b10b2e16dc020871904ea09640c48195057a160c15b85bb0a86037c08e8145008a043c39682db02570b8c46e410f828a06640c984550896100c087816100fe01441aa835310920b5c03d812b074621e41db839885bb0654162844b05ba11d436e40cd807e08740668120861312ec27742dd8326) (q (ReplayFast.packedGroup 6 0x169c096c527076604b20afc15f037505760f2815c82ab145c0aa4219801203ca0fdc0f912ed07a60f281c5805e08042ea41b58a1615520d0c4f70279067e22e89aa81fb03f417040f3808a03ca0c7c5b70b2e04d207ec0fd072d0636017819081e709fc1b580f2831303dc4db418381ee26d20bec0f712d9023e1db808e82ef0d5c06b417587420dba0b9c45b133d05a6218818282bf07e4516415d8a6228ea0abc57103b905562b881c080ab03dc4b8405380aa014c18081bd04a9054e4cb814d88b2266a0a2c0111231050e1d089988283116c4c9413f854e060a09cc567026f165451b851306bd04d62e282de81db03b41b8413386620cb4212840d07e50166003831300b1027e0ca8199013d04c601b8516825f134c26740a7850a029a096c54d06c504ae0e781b882470a7414f81ba8243073c02c411f8b6e165c1ca82f305bd047618883bb05f901be03784b0822b0c4c17e410f875e11141d640fd87c203f2083c32d01e703cc19840ff806e0edc0d181a081fb0ccc19740e986020922073c06b043d0396034817c81c701d408a40e1803a071204ec0770139037e00a819e81bb0d0c0a140cd801203f2064c0f703f5028e204818c808b01ec099404384ca048a01fc3f9087a0fda01ec40f082100ee0a68195032606d401e814d007600fc09a8193032e065409c865f04b60f3c0cc860f09fe037423c8189099a106c14880450d2e0ff413b84dd0bfe180429282bd06f60e0410c868d0d26121c0214045807e0a4401d803d029a04d40c98197032a04e432f825b0332183c27f80dd08f2062402283fb0d1a120c2448693008609cc064404581ba053401d803f026a04e402282910836133401e8193032e065432f83cf09fe06242628603061101160ca81990326183c1bd83810d1a120c349403f80760534162844b007e0ff4071403f8332065401d814d014604bc309803f0d86107401e82a9079e13fc06e84790312063a01fc19500760534051812f083a00f415483cf09fe0374221819303120afc06f803f0d36038421d852502a617fc07386a1008a1afc24180e5019a0502073c0df032a11e416582c5090a050427888190d6501160cc81950c26086404580e900820112072c0df08f2065424384830d4a13740a040e180760534051812f032a00fc34d81990c260dfc022c4690d7900fe06e814d007604bc06f8199032a184c20e803d0552096c1e784ff0886064c0c482bf008a0dec35f8483028200fc066c4c7021d00fe09781950332184c0c482a9083a037c022837b0d7e120c0a084870d4a00fc10e8479019a13740b785fd0a86047a06fc19507fa0fec0a084830d7d011601f821d008a10ec0a980e6819b06640ca861308f2062421b837b0d7e121c24186a502820af430084dc814700f40a6803b0552096c06e84510332064c0ca844b0c3e1a2406686e5007e0abc05180e501c20dec1c087070e1a121c021827d010e211409f834d07621c22066c03b0326065434483ff0332187c01e814d0552096c1e784ff01ba11e40c482af0146106c06f80cd0e0903960a6803b0326065405180e108361a241ff803d05520f3c27f80dd08f20624162844b0a4a17fc0ae80e388220502070c2c50896104413440cd8326066430f818908d2033206fc04106fe048421d40cd831e1c3201ec14d007600f409a8193025e04c4387403d807605340988193032a0aac09c8694807705340cc8195019a1b0430c803b043a088434f828d01c60374066803b029a065436081990c320884146803d052a05dc10c86a3090e1b44202837b05660ad40c98691032e199423c8189079e037c08f80ff02e21ae429285ff09e208dc35a40df819a00ec14a8177032a066430c82190d4603740a686c104420a3424386d1080a0ac423c85411512037c26e404582da05cc2e1811e807b06540cc8619043a1a7c0cb8665008211a4366403b80760b142258410807703840ca80cd0d8205340c98691026e066430c8177023a101420080450dae037c096803b01ca039a01dc197032a19940cc8619008200f401d86cd049204aa072c195019a1b040bb827709fa064c348828f032e199422882cb0312041c07282b6825b064c0ca814d023a03340bb84010dae101402286910332186406e84510886115422580ab01661b541b88343075104760bb811d01bf110c15f8193032a05340bb80cd01be1b0208ec195019a1b0413b84fd03261a4414781970cca037423c84510596062426e8601057a039612d848104b103860ca80cd0d82064c348828f032e19940cc8619029a037423c8189087210dc1bd8381008a0a34243848302ee1a9407084dd0c020af412b825b0d3e038e233825881c305342218193032a0afc06fc4c9021d03360a680e101be038c13580cc81c706640c9814d01c204b431280dd032a140427e828d0e6a120c242871d014a02243fc40df88860afc23f819903260534070812d0c4a088414680dd032a086402184870e3a0224242829302ee09e423c816902ba17fc06f879c819b05340708279019a0f3c0988258819b064c0a680e1025a09e4066824f04b61c0408e8258819b06640c9814d01c204b4312827504f2037423c8189032a12dc3b782b70a420a2c0a280cd01c603942148293080e011424180c9051903960a680e1025a064c374871901ba11e407284a908d2) (ReplayFast.packedGroup 6 0x2d438d40af88a2115417880ae806306640ca809f00620282057c31b015d02ee199824881670d0c175408d88be22ca045c07d029102260cc8193019a0224045808d0c3a02ec318408b8332064c0ca86110176183a044c193032a022c05980890d09033607a8089019903d60cc81950c66023430b405380a6110c0c98195089602041f780f901c301e40a5409b88be2232029c05304d2026a066c193032a1ab4058868e8137026c44240ab80f2033a04dc0cd013601e4040c2bf058a110c22583f10101026e04d80aa819b026c16782bf041206640c980cf01571174428409b888611540558371059e0afc10480cd0136117445e88c107ca2332066c44308960fba04dc199032608ac129409586ae07e452b405f8886112c1fa803880a70b3c162823d03e1014616b81e10666064c0ca82c508aa112c15f803106a2014c04a8325064e00ec02f803b04ce0b2c0cc8193058a0b3c15f803f013603d444b821b102a175c014805100c6145c42b8571019e07e40eb409b866e00ea04ac05300620784199819903260254004803f01a2215c09280511029025604a82cf058a00c40f881a703ea121c22882cb090211ba04ac44b08aa0b5c0188351058a0afc005837506520206138803a80bf052c138405380620b3c16280e103e100c602980e100be025404d81e1006100e601d84510886064c1628455057e0702018c0390436002c01f88c10062215a01cc19903260b3c15f803880bf025416b805303de020404d81e1066606640c981c900be194c02280cf019a00fc0fc803b04ce238c40a81d902f1017e02f81f28437004c40441f38b7e014a0d2c45508860dcc16b8451063606640c988e7103621641818715034a18dc05d8620834b06640c9821a80a7025404d8053058a0b3c0f983490465014e16b81e108aa112c18e834f06a207bc04d8095034a014a12cc4430332064c22a836d01a108f6228844303260b1422a844b057e0fbc01d81c1847a038c13841a5801600fc455807100320a12029c44b08aa0b5c18e8351012a026c1a781ef0666014a05bca41009d014e0cc8193059e0afc10480cf03c2069402980b6834b22bc0d2884e816f0c7405b8259034a206c462857f1496070212cc859100e21440ff85730afd014e0f080528467002c01f88ec80a706640cb80528463104c1d5422588560efa063c0c700b508660dc82250375085e03a807707e9084e15d82b9048906d61c881b48407080c10983e707d227b2109c9f307d6279a101c9d913a60f944e841fb8ba2261a0f3c2c7077e0f4c17d4169819e05a406941b5846603ba0d8c2a3045201320d7c48f09160a1c20a841082fb102c1e88425012d05ee0328339064105d6215837082e30bb417583d104f505be1a282ea82c70fa40d04161874203f20a8c07d053d030606083e104ce05ac0a8415988b2255a0aac38f0b9904ee22d891c82670b4408a8313039e10ac23983d5077d043e4d78459127503f62db859701f903ce03d80f2814f001c00480a682031164503405588be015207fc4730462127207dc45d132d028e1f08214812301b4048403f807e028c0fd845b02c5028e07d845f08c6116c12d83b7006e028c1cf89af00da0fa413682d502f60c342d885b702de05c42a48a2b034613cc09d81dd002e181c13e8a6902c1028e1db825d01fe16c400b80190a9228ac051898f035e2612051c06d07d209b4065817b02b204ec0ee829702da028c10981b5040503ee01f899d028609b41f482c10b6228ac2f780cb09a212844cb40e5938211644de406f92c6116c4b4405588b626b201fc05500de05d407c823d01f600fc10c813306ae0a2c017820102da03941368280807f0b5c087803f02a903ee036899f135a26bc10c83b904da255c0b6817a80df015407d807102ea085c0378299020205f44c44101842e040414d417d800e079c48e417581f2058c22c897c82ab26844d283a1054904b61d081d4814f08541a481ef014e06c2037c3e7002600a42de806f0ade16dc096405580aa055407b825b02fa01b410c825912aa0fa4136820104d613940b3405581ee055410b83131226004c0ba8054820309b408042a587d209b43da429d805e01ac28b410b8692124202cc02f00d60a72021c043022a074c0858058852316244c641d5852207520c7c3a1031d0a7e1b38369012e0d1c1f6832e853b0f9414ac4b114f2169c2a9410187ca01c414a83b305fe0d5c1918a570b4612840804135874204d214dc31312410a6622e831312390a561f28399061a16c42b7849f06450886038832282eb08840ba42938a3a08720bac3a1054a05d20b2c3e500d60592148c3e506ae1682147c0f7138d032e03680ca851b255c145c45912b10a1611d84f4850311644d9427f86d60bfa13cc45912dd09de22c89a684eb12f42684133801204ca139c459133d00c603480308343019c017816d03420b4a135c0f712e509a602f85be84cb0ee453c425b81ee25ba12cc0f712e9058e07c897a81e3058c078423588ba267a099c13305fd010e0e9831300860162089c113037106be00381cb037208d40d741e78626079a021c04308e500b62df81cb035e00b40d6420786c2081a0aac0f701f225aa018c03102a9095e22c898284ab11744d3424f88b226a2103c201040d08de10081de84430c0410b421f885a034210ec3e70b6e))) (q (q (ReplayFast.packedGroup 6 0x454030842b01d9003618b809e80030034000410d80320512084c01100520a52083c03307ca2962082c02700d60a5207fc0ff13ad02061f2808082070ee40148a7881d303a422c845f13b503be077897c81ff11644ea40ef88b225ea074c9dd08b62782071c3cb044103160028000809f00740e982d1009e172403080c503690096012800081c301c4006829481bf15ec2c083b306ae088a018c387071e00c201eca43037e123c143803c8043008439f40db888e11341d5830705d20e0c2c240b38616026a02ec0350686023c02e81bf0656001417b80b281b309b40b140bd80c628c405e40d585da08c417540d3805e033a050c5c50141033e1d083b90b15015e02b82d9023d029606c80a480cb14b403240cd867201c40648137037a15c40db81f900c9032603883390272037a061c01b0e7d02f600a852d01bd02ee4fe845913fd02de1498090816b27c422c89ee816311644af40af88b2264a049c00905fe087c049401580c60052055c0690389021e1ee808680f701b403d406580ca069a050c01905bd027e011816e800f001c000409d854e0a8c08b409b81fe11b202bc4b10b32169c02b811e812f16542da8134812b01cc075816880030c2c000409381a204fc069408f86ce1612000c2fd00020bea046c2fd044a0bea045c11305f900b6258818e8027004c006802d01b5004e0098917002f117448e400f801e005c009890e801f2464007893c803f073c00f408380d608b202bc2f507260c8a022c2ff0316109c20581ed008900e61ee8480803f06dc18c801f0afa051c01c8057071a002c0618093010502260348236810f11341ea82fd06e5021615c82c30419020e11380ee81030d84035824080ff291408182630af215ea00ac1e3002a070a03dc26d02cd000621582eb07060002027c01b009e074c021847700c30c4c02b4001800205c202fc00103610176000817c805b0004016405380020542028c001020d0136000809c809700040f540458002025a020c001009900d61a18034807304ac090810904be0f6a01bc01b10d900d618582e880630d0c0c3800505d5000604d88790886032422883bf0af600dc01c80530326065403e80f902960c940418443019211441df8031000221d4199803505a20be402580e8806b00dc0188193032a014c03e887501f2052c16782bf00720c94041820d006a08e443c845b034900d601b8193032a014c03e887501f2052c0008039064a020c19980350a2215a45158849016207ea018c053006e01f443a800d006201ea01bc041006e03242288443077e0bf2020c053007201041a4807b006e011402e887506660c04189804b04910106434887500a6112c22a803906aa01dc066821b006e0114025805d0666092418084ad0a7e144453580e100a221240b682fb00be0d5c02080bc80bf0c0407085c10209014601c805310ea1154225835500ee0334404403780a600e443a805108aa112c01b835500fe01dc066805f013d00de43c805300720d24070805d10ea01440cc8197006e01ec258859700c2013c040830100b6073c08d408190ea00e4199835f01190186070887500ba014c01c834900f60ccc0308303103e023c40a407b807221d4028800d0032005c009882f0d76200a030c0e1006e21d405d803880bb21a4033806100ba014c01c887500a2209c42480cd013e011402fc809015e21e2029c05f0002014c042405f80f6112c22a803900be0d4203dc44b0326065422a803906a201d4029807b0292099c1f08333112221f451e85a30b4e0ddc28e84d103be1284442404b80960382029c03908a2110c0cc8193032a1154225835100a6038c00385c680f706640ca80070249013e00e86ba809700a4017880680770fac0d0403990ea00ec01c804b00f621f4040805300c60ce4045804f010e169c044851d0b71022e07c80630332064c1ab8849016a03541f081f914aa05ea043c199032a19443a980870d9d02260408199032602ac0fb407b8096014c01c801700c600ec070802f012a07e40fe808906ae01ec19c80b680f722f40db81bd00f616fc453407b80c6078c2d580de809700e400b806300760384025808b00f6216422c885c812b018c00b80e1011700bc0c2404b83f201ec01c8443057e11fc442820103fe2184428885d09ca16fc03f8199032a0b1416781f1109e012c0f1875680f700e401d8199032601ec08680450116239c22c88ea8117018c00b80ce807300ec0708193032a02840458039104a025441a8037026201ec0d98185000201b40e0882c82630254040807904b1033e0708037030902560cc8193008a020441c80f900f202d406880cf07c2025201cc0a101c2110c0cc81950896029401c821703c2014c00080cd0262011440385df03b904c601c800101c204c443c40a1888606640ca844b001a209c01c82170141022e070802f00d200ec0cc8195011602940f085dc811701a4070802f0a2e15c40ef8201108100d60708035006e22e201dc2670076110c0c9819508960fcc1f780f9011504c60988156838303e40a541a783c6076a0bcc0330a2d033600d80cd00a2027a092c0530b8d03d607c82a081c32194064c88d01920b2c16282cf057e118443840cd8332065400d80a0816b064c0ca80e08163064c0ca8561029102260cc8193032a022412880b10e8e021c35540b18162) (ReplayFast.packedGroup 6 0x2e01d82071429002613b8005800a25640ac800580020064002803300150016002899b00020014005800d00d6006400883a1025a00244e78027049a04ac0874011939a288c50e824d02ca04ac49c400d80320034506808114110036017801900d612b4297829d0ae206342d3803f019a01645108953005e081c08c80ee8017001400189a2800b117c0024009803212c404440058002000c00c8069002a0014077800901ca11645008a0b009e252403a803f0022002a004c001007e002402e801900ca00fc22c89cb12860f9403a80370016249401380e08013000c02e811e800b000400a806900320024072824d08b2282c021800d000900260048000802b0064034802f08b2033c4d54003802a000c4b3800301a2005600a800300360a3c001805d138d006e00a800308b2022c4e2401580060374001800104ee28145098a1700d2006401782010242277c00d8a1100fa0144029844506ae0804034802f015612b400a81e10a5e253408580bf0692104414480a4803700640594005804e26fc497824d0255000e02a828d000200fc0018005003601744e0401b800a00040018459141626f4503824d001a276c0228011849a00fc10c81bb0372083404e8049010900361d0826d023a0b02002c0010006001401f805d139a0e8400c80890322006c06440058002000c01f8459001a01741d08019011200140c8400d80ba2722004c0690032116400480470742025c0138571001a09b41f480cb017222da006c01b126d002603489c9143e0934021812b004e24ca001c03f00320b5c01780030012283450480d9015627740f1807d1296030c0368022801301a400c80d30201000e00c818d0006165c00c85b7026a26c2001c02f003201a42888a2b0006158c0ae818d0b2e16dc09a826508b20f8400c8a19017a08544a74005804e006c0714001800a050400040058002001400f8072800b000406e801f00020bc4002845f005201ba002c00105e2004403782f1000a0bc403481790ae2116c004807b126a079404880e9001a01fc4a84005868600c400282eb05de044c23484af037206dc125820c80530bc40b9807700f5004622f8001805200044c88011003e246a000c0010052043400dc05b003500060008029807a00a401e80b1006a019a021c26d07d2145c53c85f304e900f60a9803d00ce02d401e801b00ce020c092804307ca1164082892a810727ec4f589ff02ca24b201ec035016a00d401e8083010e26ec045c0f700b9021e22c85cb00ba26e2041c995005e01a422c80bd04ca028c4a2403d806a01a401e808309ea0934076408383ca26dc0c4805c807b02bc04189fa806b04c40628581061600f401a808d010e026a041c0b313ed00ce035803280af29ac041403386ba00cc258805701cd01de1ae806b020d01ce008813a804701dc50189e5125e050c0138072801b008c00680d5149a0c54075814e811316dc2cb80a080b704540e7812b062604cc045811100b611c406181b480ff009c00880bc80e7064407e406d83220582033c57b0b02036c0ba404780ce00b2014c96108b2258a004c45f08b6286a003c047005200fc078800700120224077820301ee02ec03f806d012a023c10e80930a3a01ca047c03f13d227ac0478182812b02a404a821d0a3a032c0fc823b0375025601f892913d6040c0c1407f84ae278a004c089000e03c4014803f00120dac13f82fb07660f4c07b83bf085a035c0fc80bb00fe03fa044c0f90051001e0788007005101fe16a85b11456032a03dc0ad144101ce1368117011202544a2404f87ca078c299817a805300a4023c24f134d00a6078807901e600a4077806d008e0f9c060826d016e08740f1850f0a3a04f4065816b03f214d4027808912de24fc1dc807302ee0672027c9730212027a023c9a3133e269427283e900f6023c0fc853512d900a6078807901ea03cc091807101820f9402780e10052037c03f83b908b20264111891d0a720d5c023407f813e03344ca404f80fe013a091c273134501e612b8980808f011c03c411d8b6228ac0af4117928e27fc0f18090812b018c04a40f180aa054a06ec45b01b900e601c847081bb117c50940ad88b60532047c26d015901fe07a80f901e209340bf81170371017612685350416048c109823e808b03e41ba403d811e15ec01e8580806b01740df8045006900f608e805d00fd00c60c380dd007a00c41b941178092045a041ca2b0ade020a08cc0750105021607c81cd049a04640dd8219010a0834122826f047d046607c80f1839a09340bf8127023103ae0118075069603c2071c911005e2492060c281135d02261f284e505ce1544071408380e2020c1b0820101820222068c45912c9031e4b2845912cd02560f181dc80cb01c4032407980f2084417f80d10302079a00dc11506260b44099812b039e08e4088801b018d01b6038806d12f1024e09480eb012608141ab809503f20cf2098c367061d049622c89e8807300e4237412184da061208fc4591385046e009899281530434054404f84f225ca021c45913f90076021801d009e002a089c343035d00f61a1803c810f10fc04340b380d207a203fc07f016616941648480816302c44ae40ed937211644dd40c9924e009c4ad403b84da00ea032c339019216a4032409f923e056c4a0406188c603ea00dc01b05a2)) (q (ReplayFast.packedGroup 3 0x1401c8229035100262268481041d001e22e8461135900160e881ad045e00e2001c00500c209540018007001203dc07c80a7003a00fc1eb845d023627f44fc89d513ea068c13683e90bea04ba004c0050042000a003c04d00c1000e001801d00c1000e12a806100060024003802b002d00260318a6c800f11740078993005a26aa002c23500c20954002819f08ba26bc1d0807103aa0074009400594e6000e231802501f5000600380790002001406340018002001406e4001800a00245028005001200044e3828f00b900060048005000600040178a0f00d60064509800b019a03bc4a680f900ea00dc02b85bd1261) (ReplayFast.packedGroup 2 0xe0a44000819b00f2000c0058009048e072c14181ab0496090c002400b80f2000c12381cb0b7e0a0c01c824b00be012c12181aa800701e40018290800b001402040098016072c01c815500121732005c00b04c20554107400b838e002a002c1cb0009002e130846e800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16238 : (runProg 6 (evenMask 217) (s16238,get4 s16238 0) p16238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h85 h89 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s16238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5951 u125 125),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1164 21),(R Z7772 u119 119),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2360 48),Z3879⟩,⟨⟨Z249,(R (R (R Z6208 u10 10) u74 74) u105 105),Z249,Z249⟩,(R u32 Z1535 32),Z2754,Z5054⟩,⟨⟨Z519,(R Z6688 u125 125),Z519,Z519⟩,Z1818,(R u48 (R u32 Z3284 32) 48),Z5253⟩,⟨⟨Z765,(R (R (R Z7211 u10 10) u74 74) u119 119),Z765,Z765⟩,(R u48 Z2050 48),Z3615,Z5571⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6020 u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),(R (R (R Z7851 u119 119) u123 123) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2408 48),Z4774⟩,⟨⟨Z295,(R Z6348 u125 125),Z295,Z295⟩,(R u96 Z1601 96),(R u51 Z2805 51),Z5091⟩,⟨⟨(R Z591 u10 10),(R (R (R Z6763 u10 10) u74 74) u125 125),(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R Z1896 u33 33) u53 53),Z3333,Z5284⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z7269 u10 10) u74 74) u122 122),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2144,Z3665,Z5692⟩⟩,⟨⟨⟨Z159,(R Z6086 u119 119),Z159,Z159⟩,(R Z1333 u10 10),(R u112 Z2475 112),Z4839⟩,⟨⟨Z326,(R Z6422 u105 105),Z326,Z326⟩,(R u96 Z1647 96),(R Z3077 u52 52),Z5143⟩,⟨⟨Z651,(R (R (R Z6915 u10 10) u74 74) u123 123),Z651,Z651⟩,Z1950,Z3433,Z5368⟩,⟨⟨Z1001,(R Z7368 u123 123),Z1001,Z1001⟩,(R (R Z2239 u105 105) u123 123),Z3759,Z5750⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6166 u125 125),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1446 96),(R u51 (R u49 Z2590 49) 51),Z4910⟩,⟨⟨Z360,Z6572,Z360,Z360⟩,(R (R Z1737 u33 33) u50 50),(R (R Z3207 u122 122) u125 125),Z5189⟩,⟨⟨(R Z697 u10 10),(R Z7141 u119 119),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1993,Z3467,Z5501⟩,⟨⟨Z1095,(R (R Z7484 u119 119) u123 123),Z1095,Z1095⟩,Z2295,Z3860,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5962 u10 10) u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1196 u85 85) u119 119),(R (R Z7792 u119 119) u123 123),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2364 48),Z3886⟩,⟨⟨Z262,(R (R (R Z6222 u10 10) u74 74) u122 122),Z262,Z262⟩,(R u96 Z1561 96),Z2780,Z5062⟩,⟨⟨Z541,(R (R Z6704 u122 122) u123 123),Z541,Z541⟩,Z1846,(R u112 (R u96 Z3310 96) 112),Z5261⟩,⟨⟨Z777,(R (R (R Z7223 u10 10) u74 74) u119 119),Z777,Z777⟩,(R u112 Z2065 112),Z3619,Z5584⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6036 u10 10) u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1236 96),(R u112 Z2430 112),Z4781⟩,⟨⟨Z299,Z6372,Z299,Z299⟩,(R u32 Z1627 32),Z2864,Z5105⟩,⟨⟨Z618,Z6840,Z618,Z618⟩,Z1906,Z3341,Z5290⟩,⟨⟨Z923,(R (R (R (R Z7276 u10 10) u74 74) u105 105) u123 123),Z923,Z923⟩,(R (R Z2184 u74 74) u105 105),Z3672,Z5707⟩⟩,⟨⟨⟨Z181,(R (R Z6102 u10 10) u74 74),Z181,Z181⟩,Z1394,(R u112 Z2479 112),Z4860⟩,⟨⟨Z340,(R Z6440 u122 122),Z340,Z340⟩,(R u96 Z1652 96),Z3109,Z5147⟩,⟨⟨Z665,(R Z7005 u119 119),Z665,Z665⟩,Z1960,Z3445,Z5423⟩,⟨⟨Z1018,(R (R Z7392 u119 119) u122 122),Z1018,Z1018⟩,(R u48 Z2255 48),Z3763,Z5801⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6174 u10 10) u74 74),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u21 Z1475 21),(R u116 Z2673 116),Z4926⟩,⟨⟨Z379,(R Z6588 u119 119),Z379,Z379⟩,(R (R Z1759 u97 97) u114 114),Z3224,Z5203⟩,⟨⟨(R Z723 u74 74),(R (R Z7168 u119 119) u123 123),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2014,Z3510,Z5535⟩,⟨⟨Z1121,(R Z7744 u119 119),Z1121,Z1121⟩,Z2314,Z3864,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5992,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z7825 u105 105) u123 123),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u112 Z2378 112),Z4754⟩,⟨⟨Z276,(R (R (R Z6230 u10 10) u74 74) u125 125),Z276,Z276⟩,(R u32 Z1576 32),(R (R Z2785 u114 114) u117 117),Z5068⟩,⟨⟨Z548,(R Z6744 u119 119),Z548,Z548⟩,(R u116 Z1852 116),Z3321,Z5266⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7248 u10 10) u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2076 112),Z3635,Z5603⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1245 96),(R u112 Z2436 112),Z4799⟩,⟨⟨Z308,(R Z6388 u119 119),Z308,Z308⟩,(R u32 Z1633 32),(R Z2890 u119 119),Z5114⟩,⟨⟨Z626,(R (R Z6867 u105 105) u123 123),Z626,Z626⟩,(R (R Z1923 u97 97) u117 117),Z3385,Z5303⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R (R (R Z7290 u10 10) u74 74) u122 122) u123 123),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R Z2188 u74 74) u122 122),Z3701,Z5730⟩⟩,⟨⟨⟨Z187,Z6118,Z187,Z187⟩,(R u32 Z1420 32),(R u112 Z2483 112),Z4868⟩,⟨⟨(R Z348 u67 67),Z6540,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1656 96),(R (R Z3131 u53 53) u57 57),Z5160⟩,⟨⟨Z670,(R (R Z7032 u119 119) u123 123),Z670,Z670⟩,Z1972,Z3452,Z5459⟩,⟨⟨(R u116 Z1028 116),Z7445,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2269 112),Z3827,Z5811⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z6182 u10 10) u74 74),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R (R Z1516 u85 85) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4971⟩,⟨⟨Z404,(R Z6624 u123 123),Z404,Z404⟩,Z1765,Z3235,Z5225⟩,⟨⟨Z737,(R (R (R Z7185 u10 10) u74 74) u122 122),Z737,Z737⟩,(R Z2027 u119 119),Z3524,Z5554⟩,⟨⟨(R Z1142 u85 85),(R (R Z7752 u105 105) u123 123),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R Z2343 u105 105),Z3870,Z5865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),(R (R Z7843 u119 119) u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2403 48),Z4763⟩,⟨⟨Z289,(R Z6280 u119 119),Z289,Z289⟩,(R u32 Z1581 32),Z2795,Z5072⟩,⟨⟨(R Z564 u67 67),(R (R Z6754 u10 10) u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u116 Z1860 116),Z3326,Z5272⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7262 u10 10) u74 74) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3651,Z5652⟩⟩,⟨⟨⟨Z141,Z6070,Z141,Z141⟩,(R u121 (R u89 Z1293 89) 121),(R u48 Z2468 48),Z4817⟩,⟨⟨Z317,Z6414,Z317,Z317⟩,(R u96 Z1643 96),Z2965,Z5133⟩,⟨⟨Z634,(R (R Z6881 u122 122) u123 123),Z634,Z634⟩,Z1931,Z3395,Z5309⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7358 u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2205,Z3708,Z5744⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6154 u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1431 32),(R u51 (R u49 Z2586 49) 51),Z4882⟩,⟨⟨Z353,(R Z6560 u122 122),Z353,Z353⟩,Z1723,Z3176,Z5183⟩,⟨⟨(R Z692 u10 10),(R (R (R Z7051 u10 10) u74 74) u123 123),(R Z692 u10 10),(R Z692 u10 10)⟩,Z1981,Z3460,Z5484⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7452 u125 125),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R u112 Z2279 112),Z3831,Z5815⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6198 u10 10) u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1531 32),Z2734,Z5014⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z6676 u119 119),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,(R (R Z1812 u97 97) u115 115),Z3264,Z5232⟩,⟨⟨Z747,(R (R Z7194 u10 10) u74 74),Z747,Z747⟩,(R u48 Z2044 48),Z3540,Z5562⟩,⟨⟨Z1148,(R (R Z7763 u119 119) u122 122),Z1148,Z1148⟩,(R (R Z2347 u105 105) u125 125),Z3874,Z5879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5954,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1173,(R (R Z7779 u105 105) u122 122),Z1173,Z1173⟩,(R u48 Z2361 48),Z3880⟩,⟨⟨Z251,(R (R Z6216 u10 10) u74 74),Z251,Z251⟩,(R u96 Z1556 96),Z2774,Z5056⟩,⟨⟨Z522,(R (R Z6692 u119 119) u122 122),Z522,Z522⟩,Z1822,(R u112 (R u96 Z3300 96) 112),Z5257⟩,⟨⟨Z773,(R (R (R Z7213 u10 10) u74 74) u123 123),Z773,Z773⟩,(R u112 Z2058 112),Z3616,Z5577⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6026 u125 125),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),(R (R (R Z7852 u122 122) u123 123) u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2411 48),Z4775⟩,⟨⟨Z296,Z6364,Z296,Z296⟩,(R u96 Z1603 96),Z2807,Z5097⟩,⟨⟨(R Z614 u74 74),Z6769,(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R Z1897 u33 33) u53 53),Z3335,Z5287⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R (R Z7270 u10 10) u74 74) u123 123),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R Z2158 u10 10),Z3666,Z5704⟩⟩,⟨⟨⟨Z164,(R Z6088 u119 119),Z164,Z164⟩,(R u89 Z1338 89),(R u112 Z2476 112),Z4848⟩,⟨⟨Z329,Z6432,Z329,Z329⟩,(R u96 Z1649 96),(R Z3078 u52 52),Z5144⟩,⟨⟨Z652,(R Z6928 u119 119),Z652,Z652⟩,Z1956,Z3434,Z5414⟩,⟨⟨(R Z1014 u52 52),(R Z7373 u119 119),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R Z2241 u105 105) u123 123),Z3760,Z5785⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6168 u125 125),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u96 Z1457 96),(R u51 (R u49 Z2591 49) 51),Z4911⟩,⟨⟨Z366,(R Z6574 u105 105),Z366,Z366⟩,Z1749,(R Z3208 u125 125),Z5192⟩,⟨⟨Z706,(R Z7143 u123 123),Z706,Z706⟩,Z1996,Z3488,Z5505⟩,⟨⟨(R u21 Z1101 21),(R Z7527 u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2303,Z3861,Z5834⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R Z5964 u10 10) u74 74),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z1197 u85 85) u119 119),(R (R Z7793 u119 119) u125 125),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 Z2375 112),Z4734⟩,⟨⟨Z263,(R (R (R Z6224 u10 10) u74 74) u122 122),Z263,Z263⟩,(R u32 Z1573 32),(R (R Z2781 u114 114) u117 117),Z5063⟩,⟨⟨Z542,(R (R Z6708 u122 122) u125 125),Z542,Z542⟩,(R u116 Z1847 116),Z3317,Z5263⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7224 u10 10) u74 74) u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2067 112),Z3620,Z5585⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1238 96),(R u112 Z2432 112),Z4782⟩,⟨⟨Z300,(R Z6374 u105 105),Z300,Z300⟩,(R u32 Z1628 32),(R Z2865 u52 52),Z5106⟩,⟨⟨Z620,(R Z6844 u119 119),Z620,Z620⟩,(R (R Z1918 u97 97) u117 117),Z3352,Z5291⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R (R Z7287 u10 10) u74 74) u119 119) u122 122),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3675,Z5712⟩⟩,⟨⟨⟨Z184,(R (R Z6104 u10 10) u74 74),Z184,Z184⟩,(R u89 Z1397 89),(R u112 Z2480 112),Z4861⟩,⟨⟨Z342,(R Z6444 u123 123),Z342,Z342⟩,(R u96 Z1653 96),Z3115,Z5148⟩,⟨⟨Z666,(R Z7007 u123 123),Z666,Z666⟩,Z1968,Z3446,Z5427⟩,⟨⟨(R u116 Z1019 116),(R (R Z7394 u119 119) u125 125),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2259 48),Z3764,Z5805⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6176 u10 10) u74 74),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u21 Z1480 21),(R u116 Z2674 116),Z4927⟩,⟨⟨Z380,(R Z6594 u123 123),Z380,Z380⟩,(R (R Z1761 u97 97) u114 114),Z3225,Z5211⟩,⟨⟨Z724,(R (R Z7173 u10 10) u74 74),Z724,Z724⟩,Z2016,Z3514,Z5538⟩,⟨⟨Z1134,(R Z7746 u123 123),Z1134,Z1134⟩,Z2315,Z3866,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5996,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1203 32),(R (R (R Z7828 u105 105) u119 119) u123 123),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2385 112),Z4757⟩,⟨⟨Z277,(R (R (R Z6232 u10 10) u74 74) u125 125),Z277,Z277⟩,(R u32 Z1577 32),(R Z2786 u114 114),Z5069⟩,⟨⟨Z554,(R (R Z6748 u10 10) u74 74),Z554,Z554⟩,(R u116 Z1854 116),Z3322,Z5267⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7253 u10 10) u74 74) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2084,Z3637,Z5624⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6052,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1247 96),(R u48 Z2456 48),Z4805⟩,⟨⟨Z309,(R Z6394 u123 123),Z309,Z309⟩,(R u32 Z1636 32),Z2958,Z5116⟩,⟨⟨Z627,(R (R Z6878 u119 119) u122 122),Z627,Z627⟩,Z1924,Z3388,Z5304⟩,⟨⟨Z936,(R (R (R (R Z7292 u10 10) u74 74) u123 123) u125 125),Z936,Z936⟩,Z2189,Z3703,Z5731⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6120,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1425 32),(R u112 Z2484 112),Z4875⟩,⟨⟨(R Z349 u67 67),(R Z6542 u105 105),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1657 96),Z3163,Z5164⟩,⟨⟨Z671,(R (R Z7036 u123 123) u125 125),Z671,Z671⟩,Z1974,Z3454,Z5473⟩,⟨⟨(R u116 Z1031 116),(R Z7446 u105 105),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2273 112),Z3828,Z5812⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6184 u10 10) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1521 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5001⟩,⟨⟨Z405,(R (R Z6640 u105 105) u119 119),Z405,Z405⟩,(R u51 Z1773 51),Z3236,Z5227⟩,⟨⟨Z739,(R (R (R Z7186 u10 10) u74 74) u123 123),Z739,Z739⟩,(R Z2028 u119 119),Z3525,Z5557⟩,⟨⟨(R Z1143 u85 85),(R (R Z7753 u105 105) u125 125),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R Z2344 u105 105) u125 125),Z3871,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6014 u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1216 32),(R (R Z7844 u119 119) u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2404 48),Z4767⟩,⟨⟨Z292,Z6300,Z292,Z292⟩,(R u32 Z1582 32),Z2796,Z5077⟩,⟨⟨Z573,(R (R Z6755 u10 10) u74 74),Z573,Z573⟩,Z1866,Z3327,Z5277⟩,⟨⟨Z883,(R (R (R Z7263 u10 10) u74 74) u123 123),Z883,Z883⟩,Z2136,Z3654,Z5671⟩⟩,⟨⟨⟨Z146,(R Z6074 u105 105),Z146,Z146⟩,(R u121 (R u89 Z1296 89) 121),(R u48 Z2471 48),Z4821⟩,⟨⟨Z320,Z6416,Z320,Z320⟩,(R u96 Z1644 96),(R u51 Z3004 51),Z5137⟩,⟨⟨(R Z643 u9 9),(R (R Z6883 u123 123) u125 125),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1934,Z3397,Z5310⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7360 u123 123),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2224,Z3715,Z5745⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6156 u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1432 32),(R u51 (R u49 Z2587 49) 51),Z4900⟩,⟨⟨Z354,(R Z6564 u123 123),Z354,Z354⟩,(R Z1734 u33 33),Z3181,Z5184⟩,⟨⟨(R Z693 u10 10),(R Z7066 u123 123),(R Z693 u10 10),(R Z693 u10 10)⟩,Z1989,Z3462,Z5486⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7457 u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u112 Z2281 112),Z3832,Z5816⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6200 u10 10) u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1532 32),Z2748,Z5020⟩,⟨⟨Z512,(R Z6680 u122 122),Z512,Z512⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R u48 (R u32 Z3274 32) 48),Z5233⟩,⟨⟨Z748,(R (R (R Z7198 u10 10) u74 74) u119 119),Z748,Z748⟩,(R u48 Z2045 48),Z3564,Z5563⟩,⟨⟨(R u21 Z1149 21),(R (R Z7764 u119 119) u123 123),(R u21 Z1149 21),(R u21 Z1149 21)⟩,(R u48 Z2350 48),Z3875,(R (R Z5887 u10 10) u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5956,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1191,(R (R Z7780 u105 105) u123 123),Z1191,Z1191⟩,(R u48 Z2362 48),Z3881⟩,⟨⟨Z256,(R (R (R Z6218 u10 10) u74 74) u119 119),Z256,Z256⟩,(R u96 Z1557 96),Z2775,Z5058⟩,⟨⟨(R Z534 u9 9),(R (R Z6696 u119 119) u123 123),(R Z534 u9 9),(R Z534 u9 9)⟩,(R Z1844 u52 52),(R u112 (R u96 Z3306 96) 112),Z5258⟩,⟨⟨Z774,(R (R (R Z7214 u10 10) u74 74) u125 125),Z774,Z774⟩,(R u112 Z2061 112),Z3617,Z5580⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1232 96),(R u112 Z2428 112),Z4779⟩,⟨⟨Z297,Z6368,Z297,Z297⟩,(R u96 Z1604 96),Z2840,Z5100⟩,⟨⟨Z616,(R Z6775 u119 119),Z616,Z616⟩,Z1899,Z3337,Z5288⟩,⟨⟨Z920,(R (R (R Z7271 u10 10) u74 74) u125 125),Z920,Z920⟩,(R Z2162 u10 10),Z3668,Z5705⟩⟩,⟨⟨⟨Z165,(R Z6098 u125 125),Z165,Z165⟩,(R (R Z1359 u74 74) u122 122),(R u112 Z2477 112),Z4854⟩,⟨⟨Z330,(R Z6434 u119 119),Z330,Z330⟩,(R u96 Z1650 96),(R (R Z3101 u122 122) u123 123),Z5145⟩,⟨⟨Z658,(R Z6997 u119 119),Z658,Z658⟩,Z1957,Z3437,Z5417⟩,⟨⟨(R Z1015 u52 52),(R (R Z7379 u105 105) u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2248 48),Z3761,Z5788⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6170 u10 10) u74 74),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1458 96),(R u116 Z2671 116),Z4916⟩,⟨⟨Z377,Z6584,Z377,Z377⟩,Z1751,Z3222,Z5197⟩,⟨⟨(R Z720 u74 74),(R (R Z7154 u105 105) u119 119),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1997,Z3491,Z5508⟩,⟨⟨(R u21 Z1102 21),(R Z7738 u122 122),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2312,Z3862,Z5837⟩⟩⟩,⟨⟨⟨⟨Z35,Z5976,Z35,Z35⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z7796 u123 123) u125 125),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2376 112),Z4741⟩,⟨⟨Z267,(R (R (R Z6226 u10 10) u74 74) u123 123),Z267,Z267⟩,(R u32 Z1574 32),(R (R Z2782 u114 114) u117 117),Z5064⟩,⟨⟨Z544,(R (R Z6712 u123 123) u125 125),Z544,Z544⟩,Z1848,Z3318,Z5264⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7225 u10 10) u74 74) u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2071 112),Z3632,Z5586⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6042,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1241 96),(R u112 Z2434 112),Z4783⟩,⟨⟨Z302,Z6384,Z302,Z302⟩,(R u32 Z1629 32),(R Z2866 u52 52),Z5107⟩,⟨⟨Z621,(R Z6846 u123 123),Z621,Z621⟩,(R (R Z1920 u97 97) u117 117),Z3375,Z5293⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R (R Z7288 u10 10) u74 74) u119 119) u123 123),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R (R Z2186 u74 74) u105 105) u122 122),Z3677,Z5720⟩⟩,⟨⟨⟨Z185,Z6112,Z185,Z185⟩,(R u89 Z1400 89),(R u112 Z2481 112),Z4863⟩,⟨⟨Z346,(R Z6446 u125 125),Z346,Z346⟩,(R u96 Z1654 96),Z3121,Z5152⟩,⟨⟨Z667,(R (R Z7020 u105 105) u123 123),Z667,Z667⟩,Z1969,Z3449,Z5430⟩,⟨⟨(R u116 Z1024 116),(R (R Z7395 u122 122) u123 123),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u48 Z2260 48),Z3823,Z5807⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6178 u10 10) u74 74),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u21 Z1486 21),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4929⟩,⟨⟨Z392,(R Z6602 u105 105),Z392,Z392⟩,(R (R Z1762 u97 97) u114 114),Z3226,Z5217⟩,⟨⟨Z735,(R (R Z7180 u10 10) u74 74),Z735,Z735⟩,(R Z2024 u119 119),Z3517,Z5541⟩,⟨⟨Z1139,(R Z7747 u125 125),Z1139,Z1139⟩,Z2330,Z3868,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6002 u105 105),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),(R (R (R Z7829 u105 105) u119 119) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2386 112),Z4758⟩,⟨⟨Z283,Z6244,Z283,Z283⟩,(R u32 Z1578 32),(R u51 Z2792 51),Z5070⟩,⟨⟨Z557,(R (R Z6750 u10 10) u74 74),Z557,Z557⟩,(R u116 Z1856 116),Z3323,Z5269⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7255 u10 10) u74 74) u123 123),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3639,Z5649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6066,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u89 Z1283 89),(R u48 Z2457 48),Z4812⟩,⟨⟨Z310,(R Z6398 u125 125),Z310,Z310⟩,(R u32 Z1640 32),Z2959,Z5122⟩,⟨⟨Z628,(R (R Z6879 u119 119) u123 123),Z628,Z628⟩,Z1927,Z3393,Z5305⟩,⟨⟨Z967,Z7354,Z967,Z967⟩,Z2203,Z3704,Z5733⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6138,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1426 32),(R u112 Z2485 112),Z4878⟩,⟨⟨(R Z351 u67 67),(R Z6554 u119 119),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1658 96),Z3168,Z5167⟩,⟨⟨Z679,(R (R Z7037 u10 10) u74 74),Z679,Z679⟩,Z1976,Z3455,Z5476⟩,⟨⟨Z1036,(R Z7449 u119 119),Z1036,Z1036⟩,(R u112 Z2274 112),Z3829,Z5813⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6194 u10 10) u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1522 32),(R u116 (R Z2679 u115 115) 116),Z5002⟩,⟨⟨(R u65 Z443 65),(R (R Z6648 u105 105) u123 123),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1787 u33 33),(R (R Z3260 u123 123) u125 125),Z5230⟩,⟨⟨Z740,(R (R (R Z7187 u10 10) u74 74) u125 125),Z740,Z740⟩,(R u48 Z2038 48),Z3528,Z5559⟩,⟨⟨(R Z1145 u85 85),(R Z7759 u119 119),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2345 u125 125),Z3872,Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6016 u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1218 32),(R (R (R Z7849 u119 119) u122 122) u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2405 48),Z4769⟩,⟨⟨Z293,Z6318,Z293,Z293⟩,(R u96 Z1599 96),Z2797,Z5078⟩,⟨⟨(R Z588 u10 10),(R (R (R Z6760 u10 10) u74 74) u119 119),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1871,Z3328,Z5280⟩,⟨⟨Z894,(R (R (R Z7264 u10 10) u74 74) u125 125),Z894,Z894⟩,Z2138,Z3656,Z5679⟩⟩,⟨⟨⟨Z152,(R Z6076 u105 105),Z152,Z152⟩,(R u121 (R u89 Z1299 89) 121),(R u112 Z2472 112),Z4823⟩,⟨⟨Z322,Z6418,Z322,Z322⟩,(R u96 Z1645 96),(R u51 Z3016 51),Z5138⟩,⟨⟨(R Z644 u9 9),(R (R Z6907 u10 10) u74 74),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1946,Z3399,Z5312⟩,⟨⟨Z989,(R Z7366 u119 119),Z989,Z989⟩,(R Z2237 u105 105),Z3756,Z5746⟩⟩,⟨⟨⟨Z194,(R Z6162 u123 123),Z194,Z194⟩,(R u96 Z1440 96),(R u51 (R u49 Z2588 49) 51),Z4903⟩,⟨⟨Z356,(R Z6566 u125 125),Z356,Z356⟩,(R (R Z1735 u33 33) u50 50),Z3182,Z5185⟩,⟨⟨(R Z694 u10 10),(R Z7133 u119 119),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1990,Z3463,Z5487⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7459 u123 123),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R u112 Z2285 112),Z3854,Z5830⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6202 u10 10) u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1533 32),Z2749,Z5028⟩,⟨⟨Z517,(R Z6684 u123 123),Z517,Z517⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R u48 (R u32 Z3280 32) 48),Z5236⟩,⟨⟨Z749,(R (R (R Z7200 u10 10) u74 74) u123 123),Z749,Z749⟩,(R u48 Z2047 48),Z3566,Z5564⟩,⟨⟨(R u21 Z1160 21),(R (R Z7765 u119 119) u125 125),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2351 48),Z3876,(R Z5938 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5958,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1195 u85 85),(R (R Z7791 u119 119) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2363 48),Z3882⟩,⟨⟨Z261,(R (R (R Z6220 u10 10) u74 74) u119 119),Z261,Z261⟩,(R u96 Z1560 96),Z2776,Z5059⟩,⟨⟨Z539,(R (R Z6698 u119 119) u125 125),Z539,Z539⟩,Z1845,(R u112 (R u96 Z3309 96) 112),Z5259⟩,⟨⟨Z775,(R (R (R Z7220 u10 10) u74 74) u105 105),Z775,Z775⟩,(R u112 Z2064 112),Z3618,Z5583⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6034 u10 10) u74 74),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1235 96),(R u112 Z2429 112),Z4780⟩,⟨⟨Z298,Z6370,Z298,Z298⟩,(R u96 Z1606 96),Z2843,Z5101⟩,⟨⟨(R Z617 u74 74),(R Z6777 u123 123),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1901,Z3339,Z5289⟩,⟨⟨Z921,(R (R (R (R Z7274 u10 10) u74 74) u105 105) u119 119),Z921,Z921⟩,(R (R Z2183 u105 105) u122 122),Z3670,Z5706⟩⟩,⟨⟨⟨Z180,(R Z6100 u125 125),Z180,Z180⟩,(R u89 Z1388 89),(R u112 Z2478 112),Z4859⟩,⟨⟨Z336,(R Z6436 u119 119),Z336,Z336⟩,(R u96 Z1651 96),Z3108,Z5146⟩,⟨⟨Z659,(R Z6999 u123 123),Z659,Z659⟩,Z1958,Z3439,Z5422⟩,⟨⟨Z1017,(R (R Z7381 u105 105) u123 123),Z1017,Z1017⟩,(R u48 Z2254 48),Z3762,Z5794⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6172 u10 10) u74 74),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1466,(R u116 Z2672 116),Z4923⟩,⟨⟨Z378,(R Z6586 u119 119),Z378,Z378⟩,Z1753,Z3223,Z5198⟩,⟨⟨Z721,(R (R Z7156 u105 105) u123 123),Z721,Z721⟩,Z2004,Z3495,Z5520⟩,⟨⟨(R u21 Z1105 21),(R Z7741 u105 105),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2313,Z3863,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u119 119),(R (R Z7801 u105 105) u123 123),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2377 112),Z4751⟩,⟨⟨Z270,(R (R (R Z6228 u10 10) u74 74) u123 123),Z270,Z270⟩,(R u32 Z1575 32),(R (R Z2783 u114 114) u117 117),Z5065⟩,⟨⟨Z545,(R (R Z6714 u10 10) u74 74),Z545,Z545⟩,(R u116 Z1850 116),Z3319,Z5265⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7226 u10 10) u74 74) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2073 112),Z3633,Z5597⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6046,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1242 96),(R u112 Z2435 112),Z4789⟩,⟨⟨Z303,(R Z6386 u119 119),Z303,Z303⟩,(R u32 Z1632 32),(R u116 Z2879 116),Z5111⟩,⟨⟨Z622,(R Z6853 u122 122),Z622,Z622⟩,(R (R Z1922 u97 97) u117 117),Z3384,Z5298⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R (R (R Z7289 u10 10) u74 74) u119 119) u125 125),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R (R Z2187 u74 74) u105 105) u122 122),Z3697,Z5727⟩⟩,⟨⟨⟨Z186,Z6114,Z186,Z186⟩,(R u32 Z1419 32),(R u112 Z2482 112),Z4867⟩,⟨⟨(R Z347 u67 67),(R Z6448 u125 125),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1655 96),(R (R Z3130 u53 53) u57 57),Z5157⟩,⟨⟨Z668,(R (R Z7031 u119 119) u122 122),Z668,Z668⟩,Z1971,Z3451,Z5453⟩,⟨⟨(R u116 Z1025 116),(R (R Z7397 u123 123) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2261 48),Z3826,Z5809⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6180 u10 10) u74 74),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u89 Z1504 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4932⟩,⟨⟨Z403,(R Z6616 u119 119),Z403,Z403⟩,(R (R Z1763 u97 97) u114 114),Z3234,Z5224⟩,⟨⟨Z736,(R (R (R Z7184 u10 10) u74 74) u119 119),Z736,Z736⟩,Z2025,Z3521,Z5543⟩,⟨⟨Z1140,(R (R Z7750 u105 105) u119 119),Z1140,Z1140⟩,(R (R Z2342 u105 105) u125 125),Z3869,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6004 u105 105),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1210 32),(R (R (R Z7832 u105 105) u123 123) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2402 48),Z4760⟩,⟨⟨Z287,(R Z6266 u105 105),Z287,Z287⟩,(R u32 Z1580 32),(R u51 Z2794 51),Z5071⟩,⟨⟨(R Z559 u67 67),(R (R Z6751 u10 10) u74 74),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u116 Z1858 116),Z3325,Z5271⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7261 u10 10) u74 74) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3641,Z5650⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6068,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u89 Z1284 89) 121),(R u48 Z2462 48),Z4816⟩,⟨⟨Z314,(R Z6400 u125 125),Z314,Z314⟩,(R u32 Z1642 32),Z2962,Z5128⟩,⟨⟨Z632,(R (R Z6880 u119 119) u125 125),Z632,Z632⟩,Z1930,Z3394,Z5306⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7357,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2204,Z3706,Z5743⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6142 u105 105),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1430 32),(R u112 Z2487 112),Z4880⟩,⟨⟨(R Z352 u67 67),(R Z6556 u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1712,Z3175,Z5173⟩,⟨⟨Z680,(R (R (R Z7049 u10 10) u74 74) u119 119),Z680,Z680⟩,Z1977,Z3456,Z5480⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z7451 u123 123),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R u112 Z2275 112),Z3830,Z5814⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6196 u10 10) u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1523 32),(R u116 (R Z2680 u114 114) 116),Z5007⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z6652 u105 105) u125 125),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,Z1796,(R (R Z3262 u119 119) u123 123),Z5231⟩,⟨⟨Z741,(R (R Z7193 u10 10) u74 74),Z741,Z741⟩,(R u48 Z2039 48),Z3533,Z5561⟩,⟨⟨Z1147,(R Z7761 u123 123),Z1147,Z1147⟩,(R (R Z2346 u105 105) u125 125),Z3873,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6018 u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1219 32),(R (R (R Z7850 u119 119) u122 122) u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2407 48),Z4773⟩,⟨⟨Z294,(R Z6344 u123 123),Z294,Z294⟩,(R u96 Z1600 96),(R u51 Z2804 51),Z5083⟩,⟨⟨Z590,(R (R (R Z6762 u10 10) u74 74) u123 123),Z590,Z590⟩,(R (R Z1894 u33 33) u53 53),Z3331,Z5283⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R (R Z7268 u10 10) u74 74) u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2141,Z3661,Z5686⟩⟩,⟨⟨⟨Z158,Z6084,Z158,Z158⟩,(R u89 (R Z1301 u81 81) 89),(R u112 Z2473 112),Z4825⟩,⟨⟨Z323,Z6420,Z323,Z323⟩,(R u96 Z1646 96),(R u51 Z3017 51),Z5139⟩,⟨⟨Z650,(R (R (R Z6913 u10 10) u74 74) u119 119),Z650,Z650⟩,Z1948,Z3424,Z5362⟩,⟨⟨Z992,(R Z7367 u122 122),Z992,Z992⟩,(R (R Z2238 u105 105) u123 123),Z3758,Z5749⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6164 u123 123),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1445 96),(R u51 (R u49 Z2589 49) 51),Z4904⟩,⟨⟨Z359,(R Z6568 u125 125),Z359,Z359⟩,(R (R Z1736 u33 33) u50 50),Z3184,Z5186⟩,⟨⟨Z695,(R Z7135 u123 123),Z695,Z695⟩,Z1992,Z3465,Z5499⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z7472 u105 105) u123 123),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u112 Z2287 112),Z3859,Z5831⟩⟩,⟨⟨⟨Z247,(R (R (R Z6206 u10 10) u74 74) u105 105),Z247,Z247⟩,(R u32 Z1534 32),Z2750,Z5053⟩,⟨⟨Z518,(R Z6686 u125 125),Z518,Z518⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u48 (R u32 Z3283 32) 48),Z5248⟩,⟨⟨Z761,(R (R Z7205 u10 10) u74 74),Z761,Z761⟩,(R u48 Z2048 48),Z3613,Z5565⟩,⟨⟨(R u21 Z1161 21),(R (R Z7768 u123 123) u125 125),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u48 Z2352 48),Z3878,(R Z5943 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16238 ok16238)
