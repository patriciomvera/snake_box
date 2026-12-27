import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s17310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882780298319003656) (lf 57349) (lf 57349)) (node (lf 4228309031) (lf 107756703268900) (lf 4228309031) (lf 4228309031)) (lf 69826438094895) (lf 1080953531370700830)) (node (node (lf 81000834017446539126980612) (lf 11140382732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819292335) (lf 1071964470836281412) (lf 12819292335) (lf 12819292335)) (lf 2105593) (lf 918844286085726280)) (node (node (lf 7969822190145161576596) (lf 8560172033800502018062) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 59928551710789) (lf 3359035) (lf 7527091320773662916632)) (node (node (lf 32438747504683) (lf 135249996840982) (lf 32438747504683) (lf 32438747504683)) (lf 6241755165) (lf 3473789) (lf 10805133338))) (node (node (node (lf 4630683653) (lf 7305793433487435923464) (lf 4630683653) (lf 4630683653)) (node (lf 8120639529) (lf 606244) (lf 8120639529) (lf 8120639529)) (lf 132507192107217) (lf 1144006675268616232)) (node (node (lf 113811198828687) (lf 13288128524) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548449) (lf 1108015263993659462) (lf 1548449) (lf 1548449)) (lf 3211529) (lf 1135020366734786638)) (node (node (lf 86441664369572614550798350) (lf 129751902421006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 131405666967695) (lf 3227975) (lf 7527055294175667142684)) (node (node (lf 26941189349391) (lf 891795194558070806) (lf 26941189349391) (lf 26941189349391)) (lf 1712289) (lf 819744752043212816) (lf 13154656324))) (node (node (node (lf 22541666230281) (lf 130851011411976) (lf 22541666230281) (lf 22541666230281)) (node (lf 12752224443) (lf 108862791794726) (lf 12752224443) (lf 12752224443)) (lf 13872528070709319761976) (lf 918829992434565166)) (node (node (lf 936845490254913672) (lf 81373390077966) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1468220762355195910) (lf 16510681192) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 3490073) (lf 7526956208386795044880)) (node (node (lf 29140078370853) (lf 8560036929110215540756) (lf 29140078370853) (lf 29140078370853)) (lf 14027448521) (lf 3424599) (lf 74769206878216)) (node (node (lf 3288719377) (lf 294938) (lf 3288719377) (lf 3288719377)) (lf 136905372803301) (lf 819744752580083736) (lf 1044909887320064008))) (node (node (node (lf 1006739467) (lf 129749620047884) (lf 1006739467) (lf 1006739467)) (node (lf 12684992669) (lf 108856617779242) (lf 12684992669) (lf 12684992669)) (lf 14020102025498287898684) (lf 837769597188259894)) (node (node (lf 30238650327047) (lf 9529671694) (lf 30238650327047) (lf 30238650327047)) (lf 110514274869385) (lf 3326245) (lf 7600761203478323494936)) (node (node (lf 26940786663461) (lf 1108015260638216212) (lf 26940786663461) (lf 26940786663461)) (lf 1540279456911376406) (lf 3441009) (lf 108856349040652)) (node (node (lf 16174686377) (lf 1071965570347876378) (lf 16174686377) (lf 16174686377)) (lf 62129722466349) (lf 918823944650850332) (lf 6124985639985762959368)))) (node (node (node (node (lf 1138821) (lf 1071931485487136776) (lf 1138821) (lf 1138821)) (node (lf 135801968320663) (lf 344100) (lf 135801968320663) (lf 135801968320663)) (lf 140203773255855) (lf 774711505823563816)) (node (node (lf 43432789811215) (lf 129749620178956) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325167) (lf 129755526299716) (lf 17114325167) (lf 17114325167)) (lf 3227907) (lf 1117002669690388552)) (node (node (lf 1270046982634954762) (lf 8707754993589701623822) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 130306155323589) (lf 3440961) (lf 6346391615862070296604)) (node (node (lf 1417261) (lf 8560036930209727168534) (lf 1417261) (lf 1417261)) (lf 6376054815) (lf 3408255) (lf 10804871204))) (node (node (node (lf 13221666949) (lf 891787497976676360) (lf 13221666949) (lf 13221666949)) (node (lf 12416639129) (lf 135255500324900) (lf 12416639129) (lf 12416639129)) (lf 132507057856721) (lf 900814494413422636)) (node (node (lf 927837191354318991) (lf 135255500324876) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9445588753034933305504) (lf 1071984262045827146) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3244303) (lf 138549404860502)) (node (node (lf 104464343359630) (lf 16509943822) (lf 104464343359630) (lf 104464343359630)) (lf 130855844044942) (lf 3490121) (lf 7527091324072197799966)) (node (node (lf 61027123585067) (lf 1044917583901966358) (lf 61027123585067) (lf 61027123585067)) (lf 1925283) (lf 927831143100301328) (lf 1071965573770756166))) (node (node (node (lf 79791760605864921497911300) (lf 1071934784021839884) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094124061) (lf 127554489745446) (lf 4094124061) (lf 4094124061)) (lf 1153058410315186392) (lf 1116988376039227438)) (node (node (lf 1243008891927830532) (lf 6124994650483552600078) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 13826064583) (lf 3391773) (lf 6420169578360718196752)) (node (node (lf 1315079681447600132) (lf 1044916484390076436) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 16174948557) (lf 3440993) (lf 891801246032773128)) (node (node (lf 7583703085) (lf 108856349114394) (lf 7583703085) (lf 7583703085)) (lf 136905372803241) (lf 89620398915608) (lf 5460875831733246869512))) (node (node (node (lf 1812062219) (lf 108856349065228) (lf 1812062219) (lf 1812062219)) (node (lf 1564735) (lf 130849266286634) (lf 1564735) (lf 1564735)) (lf 1720445434923302974) (lf 100066497577014)) (node (node (lf 100066162573463) (lf 1071934784022020110) (lf 100066162573463) (lf 100066162573463)) (lf 114912455598217) (lf 3309863) (lf 6420178589958019465240)) (node (node (lf 57727112241161) (lf 1062931982679490582) (lf 57727112241161) (lf 57727112241161)) (lf 8120901719) (lf 3252619) (lf 88520215838734)) (node (node (lf 483381) (lf 1071984262045827098) (lf 483381) (lf 483381)) (lf 139104396091621) (lf 1134996726765027356) (lf 81372987424776)))) (node (node (node (node (lf 1089541) (lf 7305658325498614562824) (lf 1089541) (lf 1089541)) (node (lf 1107989974220062870) (lf 1062957271447273508) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1144045712696787118) (lf 837761900606865448)) (node (node (lf 81605370723245044522893318) (lf 891820483057057804) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 401441) (lf 16510386244) (lf 401441) (lf 401441)) (lf 3293443) (lf 112161125482572)) (node (node (lf 85837127663781805736280076) (lf 1044913185855455246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 15839371460) (lf 3547567) (lf 7600770212876601507868)) (node (node (lf 59926403964941) (lf 1071939182068580374) (lf 59926403964941) (lf 59926403964941)) (lf 778321) (lf 3539327) (lf 130852689133604))) (node (node (node (lf 4764803079) (lf 108860778528776) (lf 4764803079) (lf 4764803079)) (node (lf 16711622837) (lf 15972810788) (lf 16711622837) (lf 16711622837)) (lf 9445818464107209818288) (lf 1080958479508570156)) (node (node (lf 82209907429036952849072140) (lf 15972810764) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 178125984538628) (lf 15838576714) (lf 178125984538628) (lf 178125984538628)) (lf 3457297) (lf 1144046257687216240)) (node (node (lf 270365) (lf 82473304375316) (lf 270365) (lf 270365)) (lf 5436465225) (lf 3244363) (lf 9150666016837537234984)) (node (node (lf 131403384938639) (lf 129752439291926) (lf 131403384938639) (lf 131403384938639)) (lf 15906676933) (lf 1134996725959720976) (lf 135255500324897))) (node (node (node (lf 110511187435657) (lf 82465788182540) (lf 110511187435657) (lf 110511187435657)) (node (lf 8389107757) (lf 130853024677926) (lf 8389107757) (lf 8389107757)) (lf 1153058409375531192) (lf 837768497676632116)) (node (node (lf 12147957909) (lf 675618014397382670) (lf 12147957909) (lf 12147957909)) (lf 48933166964805) (lf 3440927) (lf 6420241635954756255760)) (node (node (lf 1324083581899038726) (lf 8560172037099036901396) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 16174948497) (lf 3211625) (lf 88520215609356)) (node (node (lf 11879702701) (lf 344090) (lf 11879702701) (lf 11879702701)) (lf 1080992018976014504) (lf 734173611149213724) (lf 7305550239107557474312))) (node (node (node (lf 5033385995) (lf 130849265975308) (lf 5033385995) (lf 5033385995)) (node (lf 4228309023) (lf 1071986461069115434) (lf 4228309023) (lf 4228309023)) (lf 17114718399) (lf 900822190994817082)) (node (node (lf 1253401) (lf 747675608435441678) (lf 1253401) (lf 1253401)) (lf 7969930299079227113608) (lf 3162411) (lf 7600770210677578252312)) (node (node (lf 89464347826477860678565896) (lf 82466190950422) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8120901657) (lf 3449251) (lf 1071934784021995534)) (node (node (lf 4094074917) (lf 15972810778) (lf 4094074917) (lf 4094074917)) (lf 9298240007368016167116) (lf 783715955963707422) (lf 7305586267904576503816)))) (node (node (node (node (lf 1409392645) (lf 91268592222216) (lf 1409392645) (lf 1409392645)) (node (lf 8120639543) (lf 1044943972181000228) (lf 8120639543) (lf 8120639543)) (lf 111225898279995991998988336) (lf 92369916182568)) (node (node (lf 96217938927759) (lf 135253084110860) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564849) (lf 127556637229126) (lf 1564849) (lf 1564849)) (lf 3449251) (lf 1144026466477916236)) (node (node (lf 1302559) (lf 8781695092272004923406) (lf 1302559) (lf 1302559)) (lf 61028197556239) (lf 3293509) (lf 9371657643955939688476)) (node (node (lf 15839133869) (lf 8707745990788493377558) (lf 15839133869) (lf 15839133869)) (lf 663585) (lf 756694357259911184) (lf 1071947978161569825))) (node (node (node (lf 2617434119) (lf 8707908112678497615880) (lf 2617434119) (lf 2617434119)) (node (lf 1531963) (lf 11140415526) (lf 1531963) (lf 1531963)) (lf 17047683319) (lf 810743601377476654)) (node (node (lf 114910844559503) (lf 7231790287708884205582) (lf 114910844559503) (lf 114910844559503)) (node (lf 1630279) (lf 8781713156148537688168) (lf 1630279) (lf 1630279)) (lf 3277077) (lf 5829855753602429288464)) (node (node (lf 1319069) (lf 81366679322644) (lf 1319069) (lf 1319069)) (lf 7583965257) (lf 3359055) (lf 927841584568451126)) (node (node (lf 1071961176731410574) (lf 2818867226) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 66528037642281) (lf 756694357796782104) (lf 2105590))) (node (node (node (lf 900812294115631236) (lf 135249996726284) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12685107357) (lf 1062957271447273514) (lf 12685107357) (lf 12685107357)) (lf 2089147) (lf 98966985949236)) (node (node (lf 30238650343447) (lf 82472901722126) (lf 30238650343447) (lf 30238650343447)) (lf 57729259970569) (lf 3195173) (lf 5829873772398985314328)) (node (node (lf 95668787273890) (lf 108861583835156) (lf 95668787273890) (lf 95668787273890)) (lf 1613973) (lf 3244399) (lf 10804822028)) (node (node (lf 11879686313) (lf 1071964470836232218) (lf 11879686313) (lf 11879686313)) (lf 1958123) (lf 810737553593761820) (lf 8781289765007005958152))) (node (node (node (lf 42333143965709) (lf 882796790993436684) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341855) (lf 135255903027242) (lf 8523341855) (lf 8523341855)) (lf 1056889) (lf 1080966176089964602)) (node (node (lf 84628054252200188107210760) (lf 78070291972110) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1486230763086635018) (lf 3309867) (lf 9371657641756916432920)) (node (node (lf 1044936280432255142) (lf 1044917583901655062) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16711885001) (lf 3187075) (lf 10805739540)) (node (node (lf 12349513876) (lf 1044926379994693668) (lf 12349513876) (lf 12349513876)) (lf 1957999) (lf 900809546275553310) (lf 1107967980832210952))))) (node (node (node (node (node (lf 90117) (lf 891787497707962376) (lf 90117) (lf 90117)) (node (lf 4228309015) (lf 108856349114404) (lf 4228309015) (lf 4228309015)) (lf 1648379043718479918) (lf 1116982328389730334)) (node (node (lf 81000834017453136196747268) (lf 107756703268876) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819292319) (lf 13153943620) (lf 12819292319) (lf 12819292319)) (lf 2105585) (lf 927851485340483656)) (node (node (lf 7969822190145161576584) (lf 8781532962685419290638) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 42336231399437) (lf 3506491) (lf 7600878297068635340824)) (node (node (lf 1342097980676988938) (lf 7231871356900223533078) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 8389369885) (lf 3506557) (lf 129753177489434))) (node (node (node (lf 4630814725) (lf 882780298721918984) (lf 4630814725) (lf 4630814725)) (node (lf 8120639513) (lf 1062977062656868388) (lf 8120639513) (lf 8120639513)) (lf 132507192074449) (lf 783720904101576748)) (node (node (lf 783713206245908618) (lf 129749620441100) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515697) (lf 130855172161606) (lf 1515697) (lf 1515697)) (lf 3244301) (lf 1144027565989544014)) (node (node (lf 86441664369572614550765582) (lf 1108015260235563022) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 131405532684431) (lf 3342663) (lf 7600842270470639566876)) (node (node (lf 26941189316623) (lf 8560181045397803286550) (lf 26941189316623) (lf 26941189316623)) (lf 140751985574048) (lf 837759150552727568) (lf 108862456283206))) (node (node (node (lf 40133852274697) (lf 16509894664) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548349) (lf 1107994371124936742) (lf 1548349) (lf 1548349)) (lf 13872528070709319761976) (lf 927837191689322542)) (node (node (lf 1220629) (lf 1107966881723219982) (lf 1220629) (lf 1220629)) (node (lf 1468220762757849094) (lf 1108016366055440492) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 3522841) (lf 7600743184681767469072)) (node (node (lf 24741763391493) (lf 1107976777730670612) (lf 24741763391493) (lf 24741763391493)) (lf 16174948559) (lf 3318163) (lf 88519813136392)) (node (node (lf 7583703087) (lf 11140382746) (lf 7583703087) (lf 7583703087)) (lf 132506789388457) (lf 837759151089598488) (lf 1062924286097981448))) (node (node (node (lf 1812045835) (lf 91262015537164) (lf 1812045835) (lf 1812045835)) (node (lf 16980091053) (lf 1062958370958917674) (lf 16980091053) (lf 16980091053)) (lf 16980484285) (lf 900819991971561526)) (node (node (lf 47830836371463) (lf 747675606019506190) (lf 47830836371463) (lf 47830836371463)) (lf 128107668906183) (lf 3162407) (lf 702645110525100056)) (node (node (lf 31338833174565) (lf 130851816718356) (lf 31338833174565) (lf 31338833174565)) (lf 12617996333166656798742) (lf 3457393) (lf 10805133324)) (node (node (lf 16174686353) (lf 13288128538) (lf 16174686353) (lf 16174686353)) (lf 68726792233005) (lf 927831143905607708) (lf 7305577260705321746440)))) (node (node (node (node (lf 1335429) (lf 9127100424) (lf 1335429) (lf 1335429)) (node (lf 855785096552431766) (lf 16509124644) (lf 855785096552431766) (lf 855785096552431766)) (lf 1144046262788374734) (lf 783718705078321192)) (node (node (lf 43433863553039) (lf 130849266024460) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325151) (lf 1108015263859441732) (lf 17114325151) (lf 17114325151)) (lf 3252619) (lf 1135017068199903304)) (node (node (lf 1270046982769172490) (lf 8781541969884674048014) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 129756332400836) (lf 3473729) (lf 6420178592157042720796)) (node (node (lf 33538124898341) (lf 8781397859094644441110) (lf 33538124898341) (lf 33538124898341)) (lf 8523604047) (lf 3441023) (lf 108856349065249))) (node (node (node (lf 1006706695) (lf 8560181037701221892104) (lf 1006706695) (lf 1006706695)) (node (lf 16711622839) (lf 1071986461069115428) (lf 16711622839) (lf 16711622839)) (lf 132507057660081) (lf 918828892922937388)) (node (node (lf 927837191354310794) (lf 1071986461069115404) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1613893) (lf 15570108490) (lf 1613893) (lf 1613893)) (lf 3375377) (lf 139648916504662)) (node (node (lf 855771900802154638) (lf 6124994653782087483412) (lf 855771900802154638) (lf 855771900802154638)) (lf 130855776862350) (lf 3539273) (lf 7600878300367170224158)) (node (node (lf 61026049810447) (lf 10066935830) (lf 61026049810447) (lf 61026049810447)) (lf 15705342114) (lf 89619862044688) (lf 130852689133642))) (node (node (node (lf 84122371432581) (lf 9529573388) (lf 84122371432581) (lf 84122371432581)) (node (lf 8389107771) (lf 1108013062822887462) (lf 8389107771) (lf 8389107771)) (lf 1153058410315186360) (lf 1135002774548742190)) (node (node (lf 1243022086067363844) (lf 675618012249899022) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 1638599) (lf 3473693) (lf 7600761199080276983824)) (node (node (lf 1368103) (lf 1071938082556952596) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 3473761) (lf 1044909887320236040)) (node (node (lf 3288670225) (lf 127550328487962) (lf 3288670225) (lf 3288670225)) (lf 136904835670185) (lf 1080953530968047640) (lf 5534662808028219293704))) (node (node (node (lf 2885804043) (lf 4966350860) (lf 2885804043) (lf 2885804043)) (node (lf 4228341791) (lf 606250) (lf 4228341791) (lf 4228341791)) (lf 14093889002892771967038) (lf 1080963977066709046)) (node (node (lf 10604445847) (lf 9529753614) (lf 10604445847) (lf 10604445847)) (lf 128106595131529) (lf 3326247) (lf 6641539518842936737816)) (node (node (lf 57727112224777) (lf 10066542614) (lf 57727112224777) (lf 57727112224777)) (lf 5973401625) (lf 3375481) (lf 891801246435426318)) (node (node (lf 483383) (lf 15570108442) (lf 483383) (lf 483383)) (lf 139104396091597) (lf 1144003926019784732) (lf 675614713312362504)))) (node (node (node (node (lf 872488965) (lf 747672309900558344) (lf 872488965) (lf 872488965)) (node (lf 1515577) (lf 13153894436) (lf 1515577) (lf 1515577)) (lf 1974385) (lf 900812295390167080)) (node (node (lf 87420906365067) (lf 107757106135052) (lf 87420906365067) (lf 87420906365067)) (node (lf 96718788214909369626001440) (lf 1044943972181033030) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 3318163) (lf 1080976071694614604)) (node (node (lf 103364831715476) (lf 1062927584633372686) (lf 103364831715476) (lf 103364831715476)) (lf 1695823) (lf 3178821) (lf 711654508803112988)) (node (node (lf 59926403915789) (lf 10066673686) (lf 59926403915789) (lf 59926403915789)) (lf 778273) (lf 734170311808974864) (lf 1318948))) (node (node (node (lf 1543626759) (lf 1107994369111670792) (lf 1543626759) (lf 1543626759)) (node (lf 12416524441) (lf 135255903027236) (lf 12416524441) (lf 12416524441)) (lf 9445818464106941382832) (lf 1116987276527599660)) (node (node (lf 82209907429036952849072136) (lf 2015244) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 13758963909) (lf 15972810826) (lf 13758963909) (lf 13758963909)) (lf 3490065) (lf 1144050655733727352)) (node (node (lf 270361) (lf 1107967981637517332) (lf 270361) (lf 270361)) (lf 7583965263) (lf 3260747) (lf 9298239969427482083368)) (node (node (lf 855780697969049742) (lf 130851950936086) (lf 855780697969049742) (lf 855780697969049742)) (lf 129757943210180) (lf 1144003925214478352) (lf 15839010924))) (node (node (node (lf 110512261243017) (lf 882787994900283404) (lf 110512261243017) (lf 110512261243017)) (node (lf 8389107741) (lf 1108016361357819942) (lf 8389107741) (lf 8389107741)) (lf 2089213) (lf 900818892459933748)) (node (node (lf 810733705035423876) (lf 8559964868217642598414) (lf 810733705035423876) (lf 810733705035423876)) (lf 57729259987013) (lf 3490079) (lf 7600833256674315042832)) (node (node (lf 1324087979945549830) (lf 1107993270405333012) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 8855378520966094717072) (lf 3342697) (lf 88520618311692)) (node (node (lf 11879702697) (lf 891820483057057818) (lf 11879702697) (lf 11879702697)) (lf 1117020815994978472) (lf 756694358065217564) (lf 639585918843469832))) (node (node (node (lf 5033517067) (lf 294924) (lf 5033517067) (lf 5033517067)) (node (lf 8523341879) (lf 15838576682) (lf 8523341879) (lf 8523341879)) (lf 1153061708850118846) (lf 918836589504331834)) (node (node (lf 31337759301641) (lf 8560036925811680657422) (lf 31337759301641) (lf 31337759301641)) (lf 8560226109437932765320) (lf 3195179) (lf 711652309779857432)) (node (node (lf 128104447402121) (lf 882787994900398102) (lf 128104447402121) (lf 128104447402121)) (lf 1777865) (lf 3473785) (lf 10805690382)) (node (node (lf 3557072917) (lf 2015258) (lf 3557072917) (lf 3557072917)) (lf 9298240007368016167084) (lf 810737553727979550) (lf 675614715862499336)))) (node (node (node (node (lf 2483134469) (lf 1107976776925364232) (lf 2483134469) (lf 2483134469)) (node (lf 3825639465) (lf 1062958370958917668) (lf 3825639465) (lf 3825639465)) (lf 111225898279995991730552880) (lf 1080956280485314600)) (node (node (lf 113810124972175) (lf 108856617779212) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564833) (lf 1108013064970371142) (lf 1564833) (lf 1564833)) (lf 3482023) (lf 113260637110350)) (node (node (lf 17044242358287) (lf 127552879132686) (lf 17044242358287) (lf 17044242358287)) (lf 61028197523471) (lf 3342661) (lf 8855193845887406506012)) (node (node (lf 15839232173) (lf 8781532967083465801750) (lf 15839232173) (lf 15839232173)) (lf 106390194915959185433296928) (lf 774708755769425936) (lf 10805133354))) (node (node (node (lf 4764917767) (lf 8781695088973470040072) (lf 4764917767) (lf 4764917767)) (node (lf 4228341803) (lf 8560172046994641551398) (lf 4228341803) (lf 4228341803)) (lf 16645021878) (lf 819750800632234030)) (node (node (lf 114910844559497) (lf 666610815142625294) (lf 114910844559497) (lf 114910844559497)) (node (lf 47834058006599) (lf 129757942218856) (lf 47834058006599) (lf 47834058006599)) (lf 3293461) (lf 6346364587667236257808)) (node (node (lf 1319065) (lf 882786895388770324) (lf 1319065) (lf 1319065)) (lf 5436416017) (lf 3440975) (lf 8855355999663247949896)) (node (node (lf 1071961176664227982) (lf 108856349065242) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 62129453998121) (lf 774708756306296856) (lf 74769206706184))) (node (node (node (lf 900812294652502148) (lf 2416132108) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12685058221) (lf 1071964470836232234) (lf 12685058221) (lf 12685058221)) (lf 139654890078394) (lf 1080962877555081268)) (node (node (lf 47830836387863) (lf 1107967981234864142) (lf 47830836387863) (lf 47830836387863)) (lf 99135754527527676485877768) (lf 3227941) (lf 6346382606463792283672)) (node (node (lf 100066833784994) (lf 9932718100) (lf 100066833784994) (lf 100066833784994)) (lf 14564237461) (lf 3285391) (lf 17247272972)) (node (node (lf 11879686289) (lf 13153894426) (lf 11879686289) (lf 11879686289)) (lf 1941613) (lf 819744752848519196) (lf 78074452492296))) (node (node (node (lf 42334217707533) (lf 91264431472652) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325111) (lf 2015274) (lf 12819325111) (lf 12819325111)) (lf 1056881) (lf 1116994973108994106)) (node (node (lf 84628054252200188107194376) (lf 1062927584633110542) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 181424519471114) (lf 3326251) (lf 8855193843688383250456)) (node (node (lf 1044931881915957384) (lf 1062931982679572502) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14564270233) (lf 3219847) (lf 10805755926)) (node (node (lf 12617949332) (lf 1071947978161569828) (lf 12617949332) (lf 12617949332)) (lf 69826572574799) (lf 918823944785068062) (lf 1044909887320178696))))) (node (node (node (node (node (lf 90119) (lf 74771757039624) (lf 90119) (lf 90119)) (node (lf 3691307031) (lf 4966400036) (lf 3691307031) (lf 3691307031)) (lf 140203907735759) (lf 1134996726899245086)) (node (node (lf 1171471) (lf 108856349114380) (lf 1171471) (lf 1171471)) (node (lf 17114325175) (lf 135253084160068) (lf 17114325175) (lf 17114325175)) (lf 3162371) (lf 109962102227016)) (node (node (lf 7969822190145161560200) (lf 107761669537806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 59928551710733) (lf 3350935) (lf 927825091894034456)) (node (node (lf 1342104577746755594) (lf 7305658333195195957270) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 6376054863) (lf 3359103) (lf 91262015537185))) (node (node (node (lf 10000343173) (lf 8560172030501967134728) (lf 10000343173) (lf 10000343173)) (node (lf 12416639157) (lf 1071984262045827108) (lf 12416639157) (lf 12416639157)) (lf 132507192074417) (lf 819749701120606252)) (node (node (lf 927828394321764490) (lf 606220) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515681) (lf 1108016363505303622) (lf 1515681) (lf 1515681)) (lf 3260685) (lf 131952334995542)) (node (node (lf 87971601760398) (lf 130851414065166) (lf 87971601760398) (lf 87971601760398)) (lf 130855844044998) (lf 3424585) (lf 9297996768450533867548)) (node (node (lf 25841409253391) (lf 108861718052886) (lf 25841409253391) (lf 25841409253391)) (lf 1925349) (lf 900809545336029200) (lf 1044943976006484038))) (node (node (node (lf 40134926016521) (lf 78070291742732) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124085) (lf 11140677670) (lf 4094124085) (lf 4094124085)) (lf 136905775456473) (lf 95668451065902)) (node (node (lf 29139004497941) (lf 675618011176157198) (lf 29139004497941) (lf 29139004497941)) (node (lf 13826064583) (lf 16510730350) (lf 13826064583) (lf 13826064583)) (lf 3277083) (lf 684626313969074192)) (node (node (lf 1315075283132653572) (lf 882786895388819476) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 14027448465) (lf 3375457) (lf 747672307484598280)) (node (node (lf 3288703017) (lf 135251070599194) (lf 3288703017) (lf 3288703017)) (lf 136904835899561) (lf 900809545872900120) (lf 9126903816))) (node (node (node (lf 2885787659) (lf 2818867212) (lf 2885787659) (lf 2885787659)) (node (lf 16980091037) (lf 13288128554) (lf 16980091037) (lf 16980091037)) (lf 140754468831420) (lf 918834390481076278)) (node (node (lf 47832447049751) (lf 78068144439310) (lf 47832447049751) (lf 47832447049751)) (lf 119310502125705) (lf 3211559) (lf 6198817661073102192664)) (node (node (lf 22542605918217) (lf 1108016360149860372) (lf 22542605918217) (lf 22542605918217)) (lf 1777753) (lf 3482023) (lf 1318924)) (node (node (lf 3959873589) (lf 606234) (lf 3959873589) (lf 3959873589)) (lf 1639371844329504812) (lf 89620667351068) (lf 666607516607741960)))) (node (node (node (node (lf 1335435) (lf 135249057316872) (lf 1335435) (lf 1335435)) (node (lf 1107989974287311014) (lf 891820483057057828) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1144046262788374702) (lf 810740302842593320)) (node (node (lf 43433863667727) (lf 344076) (lf 43433863667727) (lf 43433863667727)) (node (lf 516129) (lf 130855037943876) (lf 516129) (lf 516129)) (lf 3260675) (lf 1144024267454660680)) (node (node (lf 15944730714125) (lf 108861181181966) (lf 15944730714125) (lf 15944730714125)) (lf 13960323268) (lf 3506497) (lf 7379409283991684235292)) (node (node (lf 24741897609229) (lf 91269531746326) (lf 24741897609229) (lf 24741897609229)) (lf 8523603999) (lf 3473791) (lf 10805133348))) (node (node (node (lf 1543577607) (lf 8707754990291166740488) (lf 1543577607) (lf 1543577607)) (node (lf 12416622761) (lf 15838576676) (lf 12416622761) (lf 12416622761)) (lf 132506789224625) (lf 927836092177694764)) (node (node (lf 1187857) (lf 15838576652) (lf 1187857) (lf 1187857)) (node (lf 1459208065542299652) (lf 135255500324938) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 3408145) (lf 1117024659922944112)) (node (node (lf 1318945) (lf 675621310784782356) (lf 1318945) (lf 1318945)) (lf 1712209) (lf 3162443) (lf 7600977379558972555294)) (node (node (lf 61026049777679) (lf 1108013061749145622) (lf 61026049777679) (lf 61026049777679)) (lf 15906709733) (lf 1080953530431176720) (lf 1318986))) (node (node (node (lf 110510650499205) (lf 882786895388639244) (lf 110510650499205) (lf 110510650499205)) (node (lf 8389107765) (lf 129753513033766) (lf 8389107765) (lf 8389107765)) (lf 1153058410315055288) (lf 1144009973803499566)) (node (node (lf 1243022086335799300) (lf 7231799294908138962958) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 1687751) (lf 3490077) (lf 6346391609265000529936)) (node (node (lf 30239724216359) (lf 9932455956) (lf 30239724216359) (lf 30239724216359)) (lf 16174948553) (lf 3514795) (lf 10805641224)) (node (node (lf 7583703081) (lf 129749620178970) (lf 7583703081) (lf 7583703081)) (lf 1117024664621449416) (lf 1116982327987077144) (lf 6124958618387998687240))) (node (node (node (lf 5033287691) (lf 127550328438796) (lf 5033287691) (lf 5033287691)) (node (lf 8523341883) (lf 15570108458) (lf 8523341883) (lf 8523341883)) (lf 17114783983) (lf 1116992774085738550)) (node (node (lf 12215058583) (lf 135249459970062) (lf 12215058583) (lf 12215058583)) (lf 128107132035209) (lf 3424553) (lf 6862900447727854010392)) (node (node (lf 89462576903014139050622984) (lf 135249996759062) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8120901705) (lf 3408249) (lf 88520216100878)) (node (node (lf 168229171806260) (lf 1071986461069115418) (lf 168229171806260) (lf 168229171806260)) (lf 139104396091565) (lf 756694358199435294) (lf 6124994647185017716744)))) (node (node (node (node (lf 2483101701) (lf 8560036922513145774088) (lf 2483101701) (lf 2483101701)) (node (lf 3825655849) (lf 135253084110884) (lf 3825655849) (lf 3825655849)) (lf 62129856946281) (lf 918826693899681832)) (node (node (lf 96216999387275) (lf 1071964470836232204) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564861) (lf 1062958370958950470) (lf 1564861) (lf 1564861)) (lf 3326211) (lf 1117004868713644108)) (node (node (lf 10738704532) (lf 9530064910) (lf 10738704532) (lf 10738704532)) (lf 61028197556295) (lf 3195205) (lf 8855148809891132719132)) (node (node (lf 12617908397) (lf 135249996890134) (lf 12617908397) (lf 12617908397)) (lf 761945) (lf 734172510832263184) (lf 91270269976614))) (node (node (node (lf 2617368583) (lf 1044909887320571912) (lf 2617368583) (lf 2617368583)) (node (lf 16711622825) (lf 2015268) (lf 16711622825) (lf 16711622825)) (lf 9445818463007429755056) (lf 1135001675037114412)) (node (node (lf 97316511015049) (lf 5534689832924518449166) (lf 97316511015049) (lf 97316511015049)) (node (lf 13490495621) (lf 135255903027274) (lf 13490495621) (lf 13490495621)) (lf 3522833) (lf 1144052854756982908)) (node (node (lf 270353) (lf 9932324884) (lf 270353) (lf 270353)) (lf 5436465169) (lf 3293515) (lf 7527055302971760164908)) (node (node (lf 1071961176731410598) (lf 1108016360284078102) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1908841) (lf 734172511369134104) (lf 15973228654))) (node (node (node (lf 756688309946753156) (lf 1062931982679457804) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12685107381) (lf 16510140454) (lf 12685107381) (lf 12685107381)) (lf 2072763) (lf 918833290969448500)) (node (node (lf 1237015) (lf 8707538820807587446798) (lf 1237015) (lf 1237015)) (lf 40136939708425) (lf 3522847) (lf 7527055287578597376016)) (node (node (lf 1324087980348203014) (lf 891794095046443028) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1777861) (lf 3244397) (lf 88520752545804)) (node (node (lf 11879702673) (lf 1044942872669356058) (lf 11879702673) (lf 11879702673)) (lf 16040960235) (lf 774708756574732316) (lf 8559928836122088685576))) (node (node (node (lf 1163403) (lf 16509075468) (lf 1163403) (lf 1163403)) (node (lf 4228243487) (lf 135255768793130) (lf 4228243487) (lf 4228243487)) (lf 1056895) (lf 927843788759089210)) (node (node (lf 48929945346057) (lf 8707610878401625505806) (lf 48929945346057) (lf 48929945346057)) (lf 8560262138234951729288) (lf 3244331) (lf 8855148807692109463576)) (node (node (lf 128104984289417) (lf 891795194289356822) (lf 128104984289417) (lf 128104984289417)) (lf 2040025) (lf 3506553) (lf 88520618442772)) (node (node (lf 103366442524820) (lf 91262283989028) (lf 103366442524820) (lf 103366442524820)) (lf 8855504637150434525356) (lf 819744752982736926) (lf 8559964864919107715080)))) (node (node (node (node (lf 4630618117) (lf 891787497708011528) (lf 4630618117) (lf 4630618117)) (node (lf 8120639541) (lf 13288128548) (lf 8120639541) (lf 8120639541)) (lf 111225898279994892218925104) (lf 1116985077504344104)) (node (node (lf 113811198713999) (lf 1062958370958917644) (lf 113811198713999) (lf 113811198713999)) (node (lf 1548473) (lf 8781713137456840015942) (lf 1548473) (lf 1548473)) (lf 3547567) (lf 1080977171206242382)) (node (node (lf 86440483642843358226989070) (lf 1108013061212274702) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 100949364644900102929465358) (lf 3162439) (lf 6862963500321660567580)) (node (node (lf 1433647) (lf 107762206408726) (lf 1433647) (lf 1433647)) (lf 1777873) (lf 783715955024183312) (lf 344097))) (node (node (node (lf 4765048839) (lf 127552476479496) (lf 4765048839) (lf 4765048839)) (node (lf 3959775259) (lf 107763280150566) (lf 3959775259) (lf 3959775259)) (lf 17047675062) (lf 837765199141748782)) (node (node (lf 792721505079378056) (lf 8559955861018387841038) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 43435608825863) (lf 1108015266275360872) (lf 43435608825863) (lf 43435608825863)) (lf 3375385) (lf 6420151563962208682000)) (node (node (lf 1319057) (lf 1044916484390027284) (lf 1319057) (lf 1319057)) (lf 7583965201) (lf 3457359) (lf 9298077857433082495048)) (node (node (lf 1450033) (lf 129749620129818) (lf 1450033) (lf 1450033)) (lf 66527500509225) (lf 783715955561054232) (lf 747672307484426248))) (node (node (node (lf 900812294652559497) (lf 2818785292) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058205) (lf 13153894442) (lf 12685058205) (lf 12685058205)) (lf 1711438235534458940) (lf 1116991674574110772)) (node (node (lf 30238247673863) (lf 78068144357390) (lf 30238247673863) (lf 30238247673863)) (lf 119310502125765) (lf 3260709) (lf 7379400274593406222360)) (node (node (lf 100067236438178) (lf 135249862934548) (lf 100067236438178) (lf 100067236438178)) (lf 14497120404) (lf 3375473) (lf 91270269943820)) (node (node (lf 16174686381) (lf 1044943972181000218) (lf 16174686381) (lf 16174686381)) (lf 68727060930637) (lf 837759151358033948) (lf 1107963582785634312))) (node (node (node (lf 42334217805837) (lf 1044926379994693644) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819325103) (lf 891820483325509700) (lf 12819325103) (lf 12819325103)) (lf 2105599) (lf 1135009371618508858)) (node (node (lf 84122774184073) (lf 1071934784022069262) (lf 84122774184073) (lf 84122774184073)) (lf 181424653688842) (lf 3277107) (lf 7527046284777389129752)) (node (node (lf 1044936279962468488) (lf 1071939182068531222) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 16711884953) (lf 3391869) (lf 2416189466)) (node (node (lf 103366442524820) (lf 11140382756) (lf 103366442524820) (lf 103366442524820)) (lf 69826572574767) (lf 927831144039825438) (lf 747672307484622856))))) (node (node (node (node (node (lf 141837671120900) (lf 1044909887320260616) (lf 141837671120900) (lf 141837671120900)) (node (lf 135802102669463) (lf 127550328487972) (lf 135802102669463) (lf 135802102669463)) (lf 140203907735727) (lf 1144003926154002462)) (node (node (lf 25840603766799) (lf 4966400012) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 127556503011396) (lf 12819226783) (lf 12819226783)) (lf 3195139) (lf 1080973872671359048)) (node (node (lf 32437673631771) (lf 1107993270002679822) (lf 32437673631771) (lf 32437673631771)) (lf 59928551661581) (lf 3375425) (lf 6198817663272125448220)) (node (node (lf 1342104577880973322) (lf 747680006481952790) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 8523604055) (lf 3383707) (lf 91270269943844))) (node (node (node (lf 13221568645) (lf 107761266884616) (lf 13221568645) (lf 13221568645)) (node (lf 12416639145) (lf 15570108452) (lf 12416639145) (lf 12416639145)) (lf 132507191877809) (lf 837764099630121004)) (node (node (lf 927837190414786698) (lf 15570108428) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1450145) (lf 16510402630) (lf 1450145) (lf 1450145)) (lf 3211535) (lf 136350381572182)) (node (node (lf 104464343359638) (lf 1108016359747207182) (lf 104464343359638) (lf 104464343359638)) (lf 114363102445710) (lf 3457353) (lf 7527046288075924013086)) (node (node (lf 61026049810471) (lf 1107994370051194902) (lf 61026049810471) (lf 61026049810471)) (lf 1876131) (lf 918823943845543952) (lf 1062958374515998790))) (node (node (node (lf 40134926082057) (lf 1062927584632881164) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094124077) (lf 8781695105466144456742) (lf 4094124077) (lf 4094124077)) (lf 136905775456441) (lf 1080959579020197934)) (node (node (lf 29138736029701) (lf 675618011847245838) (lf 29138736029701) (lf 29138736029701)) (lf 13826064583) (lf 3375389) (lf 5829873768000938803216)) (node (node (lf 1315079681179164676) (lf 891794094777778196) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 14027432137) (lf 3408225) (lf 88519813185544)) (node (node (lf 3288702993) (lf 107756703268890) (lf 3288702993) (lf 3288702993)) (lf 136905372803273) (lf 927831143637172248) (lf 135249057120264))) (node (node (node (lf 5033271307) (lf 107756703219724) (lf 5033271307) (lf 5033271307)) (node (lf 9298010295745849426076) (lf 129749620441130) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1720445434923434078) (lf 927841589735833654)) (node (node (lf 100615985504407) (lf 1044913185855143950) (lf 100615985504407) (lf 100615985504407)) (lf 128106595147913) (lf 3227943) (lf 6346391613663047041048)) (node (node (lf 57727112241189) (lf 1044917583901573142) (lf 57727112241189) (lf 57727112241189)) (lf 5973401673) (lf 3506545) (lf 88520215707662)) (node (node (lf 450613) (lf 1062977062656868378) (lf 450613) (lf 450613)) (lf 1639378441399271468) (lf 1116982328255512604) (lf 8559955857719852957704)))) (node (node (node (node (lf 10872766596) (lf 7231871349203642138632) (lf 10872766596) (lf 10872766596)) (node (lf 1107986675685179542) (lf 1044942872669356068) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1080995317913600174) (lf 819747502097350696)) (node (node (lf 81605370723237347941498886) (lf 16509124620) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 466977) (lf 1108016363371085892) (lf 466977) (lf 466977)) (lf 3285391) (lf 927853684363739212)) (node (node (lf 85837127663781805736280084) (lf 1107994369514323982) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 15839396045) (lf 3522881) (lf 7526983236581629083676)) (node (node (lf 59926403964965) (lf 1107976777864888342) (lf 59926403964965) (lf 59926403964965)) (lf 778333) (lf 3506559) (lf 127554154201124))) (node (node (node (lf 2617319431) (lf 8781541966586139164680) (lf 2617319431) (lf 2617319431)) (node (lf 12416622745) (lf 135255768793124) (lf 12416622745) (lf 12416622745)) (lf 9445818464107210014928) (lf 94568939438124)) (node (node (lf 9346855575561) (lf 135255768793100) (lf 9346855575561) (lf 9346855575561)) (node (lf 178125716103172) (lf 1071986461069115466) (lf 178125716103172) (lf 178125716103172)) (lf 3440913) (lf 1135039058432458864)) (node (node (lf 270367) (lf 7305586274501646270484) (lf 270367) (lf 270367)) (lf 5436465229) (lf 3195211) (lf 927828390428917790)) (node (node (lf 131403519221903) (lf 8781713111068560949270) (lf 131403519221903) (lf 131403519221903)) (lf 15638241477) (lf 1116982327450206224) (lf 15570575464))) (node (node (node (lf 92919001391241) (lf 9932275724) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009373) (lf 1108015261846175782) (lf 4094009373) (lf 4094009373)) (lf 9445854497302006923448) (lf 819754099167117364)) (node (node (lf 10537345173) (lf 7305586271203111387150) (lf 10537345173) (lf 10537345173)) (lf 1646665) (lf 3359007) (lf 7526983229984559317008)) (node (node (lf 30239724199943) (lf 135249862672404) (lf 30239724199943) (lf 30239724199943)) (lf 14027399313) (lf 3178857) (lf 78067540279308)) (node (node (lf 7583703057) (lf 130849266024474) (lf 7583703057) (lf 7583703057)) (lf 1117024664621449384) (lf 1144003925751349272) (lf 7231763262812585050120))) (node (node (node (lf 2885902347) (lf 129749620129804) (lf 2885902347) (lf 2885902347)) (node (lf 4228309039) (lf 135255500324906) (lf 4228309039) (lf 4228309039)) (lf 17114783935) (lf 1144014371850010678)) (node (node (lf 12215107735) (lf 7305658328797149446158) (lf 12215107735) (lf 12215107735)) (lf 8560262142083443769540) (lf 3522857) (lf 7526983234382605828120)) (node (node (lf 89464347826477860678582280) (lf 747680004066017302) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5973286937) (lf 3424633) (lf 1062938032275816462)) (node (node (lf 3825639461) (lf 15838576666) (lf 3825639461) (lf 3825639461)) (lf 139104127393965) (lf 774708756708950046) (lf 7231799291609604079624)))) (node (node (node (node (lf 4630585349) (lf 8781397851398063046664) (lf 4630585349) (lf 4630585349)) (node (lf 3825655833) (lf 108856617779236) (lf 3825655833) (lf 3825655833)) (lf 111225898279995991999184944) (lf 927833893154439208)) (node (node (lf 113809185431691) (lf 13153894412) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564857) (lf 13288161350) (lf 1564857) (lf 1564857)) (lf 3350935) (lf 1135019267223158860)) (node (node (lf 12617777309) (lf 8707908115977032499214) (lf 12617777309) (lf 12617777309)) (lf 43435743043599) (lf 3227973) (lf 9150296715071022415900)) (node (node (lf 129754989985965) (lf 7305793441184017317910) (lf 129754989985965) (lf 129754989985965)) (lf 729121) (lf 734173610343907344) (lf 1044926379994693665))) (node (node (node (lf 4764852231) (lf 9127411720) (lf 4764852231) (lf 4764852231)) (node (lf 16711622809) (lf 91264431505446) (lf 16711622809) (lf 16711622809)) (lf 140204444672183) (lf 1144008874291871788)) (node (node (lf 114908697059465) (lf 666610812995141646) (lf 114908697059465) (lf 114908697059465)) (node (lf 1026932878649892996) (lf 2015306) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 3227925) (lf 5756068777307456864272)) (node (node (lf 1319071) (lf 747678904554389524) (lf 1319071) (lf 1319071)) (lf 5436448785) (lf 3342667) (lf 7527172396562072010796)) (node (node (lf 1071953480082833550) (lf 16510009366) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 66528037642313) (lf 734173610880778264) (lf 2015393))) (node (node (node (lf 900803498022609028) (lf 10066509836) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12685107373) (lf 107757106135082) (lf 12685107373) (lf 12685107373)) (lf 2089195) (lf 927840490224205876)) (node (node (lf 17044108140551) (lf 8781325797102559870990) (lf 17044108140551) (lf 17044108140551)) (lf 57729259986953) (lf 3178789) (lf 7600977371862391160848)) (node (node (lf 100617059377319) (lf 8560181044298291658772) (lf 100617059377319) (lf 100617059377319)) (lf 1777813) (lf 3211631) (lf 10804740108)) (node (node (lf 16174686383) (lf 1062957271447273498) (lf 16174686383) (lf 16174686383)) (lf 1941739) (lf 783715955829489692) (lf 8707502788712033533960))) (node (node (node (lf 24740957921293) (lf 91262283989004) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341871) (lf 15972810794) (lf 8523341871) (lf 8523341871)) (lf 1056893) (lf 102265520832570)) (node (node (lf 84628054252200188107210772) (lf 8781397854696597929998) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8560262142083443753096) (lf 3260715) (lf 9297870665461944008728)) (node (node (lf 828759099802173576) (lf 82468338434070) (lf 828759099802173576) (lf 828759099802173576)) (lf 1777817) (lf 3539321) (lf 891794094777704468)) (node (node (lf 12617973941) (lf 882796790993436708) (lf 12617973941) (lf 12617973941)) (lf 9298226494919463764140) (lf 837759151492251678) (lf 8781325793804024987656)))) (node (node (node (node (lf 2483200005) (lf 1044909887320309768) (lf 2483200005) (lf 2483200005)) (node (lf 3825541145) (lf 135253218344996) (lf 3825541145) (lf 3825541145)) (lf 132507192107241) (lf 1134999476013858856)) (node (node (lf 96217938911371) (lf 1071965570347876364) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548465) (lf 129755660517446) (lf 1548465) (lf 1548465)) (lf 3178761) (lf 1117005968225271886)) (node (node (lf 86441664369572614550798358) (lf 8781713106670514438158) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 100949364644900102929432590) (lf 3211591) (lf 9297933718055750565916)) (node (node (lf 26941189349415) (lf 1107993270539550742) (lf 26941189349415) (lf 26941189349415)) (lf 1777825) (lf 810737552788455440) (lf 1318954))) (node (node (node (lf 1122313) (lf 1108013060809621512) (lf 1122313) (lf 1122313)) (node (lf 11584834534455803985946) (lf 1107993271613292582) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1693423836756377656) (lf 900815593925050414)) (node (node (lf 936845490254913678) (lf 8707529813608332689422) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1468216364308684806) (lf 1108016365787005032) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 3424537) (lf 6862873421732043227152)) (node (node (lf 1368227) (lf 9932406804) (lf 1368227) (lf 1368227)) (lf 14027448525) (lf 3359063) (lf 88519812939784)) (node (node (lf 3288719401) (lf 130849265975322) (lf 3288719401) (lf 3288719401)) (lf 1621357445551554600) (lf 810737553325326360) (lf 882780298318807048))) (node (node (node (lf 1138699) (lf 4966268940) (lf 1138699) (lf 1138699)) (node (lf 16980091061) (lf 135253084110890) (lf 16980091061) (lf 16980091061)) (lf 1711438235534327868) (lf 1144013272338382900)) (node (node (lf 47832447000599) (lf 1062927584632979470) (lf 47832447000599) (lf 47832447000599)) (lf 128106595147973) (lf 3309861) (lf 7526974227183351070744)) (node (node (lf 1384489) (lf 127553281785876) (lf 1384489) (lf 1384489)) (lf 1540282755513507862) (lf 3408241) (lf 10804871180)) (node (node (lf 11879653521) (lf 1062958370958917658) (lf 11879653521) (lf 11879653521)) (lf 68727060930605) (lf 900809546141335580) (lf 666607514057605128))) (node (node (node (lf 80999653353768227677749252) (lf 1062940778772611084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819325087) (lf 108864805060676) (lf 12819325087) (lf 12819325087)) (lf 2105597) (lf 1144016570873266234)) (node (node (lf 119309428007063) (lf 9529802766) (lf 119309428007063) (lf 119309428007063)) (lf 1679437) (lf 3309875) (lf 7600842268271616311320)) (node (node (lf 1044936280432255112) (lf 10066624534) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 8389369933) (lf 3416479) (lf 10804871194)) (node (node (lf 1499191) (lf 135251070599204) (lf 1499191) (lf 1499191)) (lf 62129856700463) (lf 89620801568798) (lf 74769609555976))))))
set_option maxRecDepth 524288 in
private def p17310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54a5bfc5630b192c8609f8b2096fb01940c14b7b80622daa5bcc2d3055a147628e82be96ef10242394b758456113a5b9c1d5017d2dc612c811696df0a1c0944b6d80a608cc08242c586e60b125b5c51f057d2da616783d096cf0a045b2c22904192d8e18a82f896c32b9c0c24b5f84fe09025aec31f161a106a43cc305060221e25adc03902a502060c8808096632cc429b4b59859a0b2c1a082cb05c60e8a5aacae30289084612f8464841f084414b820e8dff1bfc1584551859e15425a7c3d1079a08d42264b4d8dfe0ab2218c34908612cf620a83be967707540da4b31892e060a0aac1a5006a0552585c2df05952b1e1d783aa8e3f03f4012805a8dff144c003457f845203aa0a4c18f029115ee0d28182805700ac2494579868615e22a8c551059115e60f084348ae314c417e4569836205622b2c15d02b606740af84f50305156e0c1855582be06740ac455186260be22a7c30505f1153623b857e8a972cc437f444388f2110a2a1c133169d14a623b8b54888311e4220411182620442087c131021d11a623a846888cf11d4233443f88f210fa22ec47708b902c609a80b0882f11ec20b441d88f6107207dc13301f503de09980f681f304cc07c445f88ee117a230c47708c1106623d84188a0b153429444d38a9a134a24ac505092912ee2a184ba8a7b159429e45418ae21502292c5710a4913162ad84c48973156c25c45498ad21552251c5690945151e2bd8550894315ec25045458af2153a1cdc54b073514462a4839a8a1b151c1cd450b8a8a0e6a149c50d052512162858292800f12140034495892a001a243c487000d047e097811e824304bc090411d825e0472059c1350165048e097812289ab04e45ac4483826a1352240c47b16750ace1b982b288ff04dc38f40c1827a030205ec13d017902fe09e80be822b04e408a41138272044a095c1370255049e09b81268867120c2194431890610c2217c483085d11f623d8ac6820b04ec0824101827604020acc13f02b1119623f846488a31204228415b827e056a239c47d08e5113e240844e889b1204226444b8902112a224c4810891049609b8124825304dc094450f84c2045a276c57109d9141e283829286470a4c288850e83770c8c16641b7836e0a640dd44a980d212a2160c03d05811236246800695ef2cf415f4aed80460aba2acc5690ab11246003849109d10b0e01e82c283fb00940fe451f800e147c2bd84868aaf15ec2ab42c38586055239ec07315d91cee18281910dad1cde16982ac8daf2c2c0c246d58daa1b5c04686ce89871cf439b83df0e7512a608d80330122001c57b84a885eb2d3426142f385e60e7417a4b59804a04525abc3470745106e23d841a96ab094c2304b43804e0ebc5a14b5387620ada5a8c3c7079201625a7c36b01b603da160c2c102a512d625a8b4d8a2214aa2c1c5670967153425944d5839e0cf405844438266088c1b880f70982110a266c5830a9a133224ec49d09a92d2e170805696930094007457f84a60e0c22f857f087d12fe2b884be8a1314241494587897e15c425744c989920442260c57509631534260449b893612c2267c587099d2d1e07e80ec968b0f340bc4b4385d60ada5a0c201161d2c161568b050289158e24d85628a4f15cc2b28526967f14942b8856089df12742774b3d855e1476289851c9677073c19e841c8aff15b42bec57f0af92c1626f85198a861462275c06d05f1127e2bc849e858313ac58282c08e4b11f41d1471f84fe04a238ec71d0496091c38f471d8e3a09443924b398526110424c850885670d1c1594b37873611a42c28544966b0a040e9815703651d6e240875a966704e412c827b05512b26151829715912cc604580890dd10ace15982f0886b120c21a46ff8de2021c37f4b2f827e05da4a1c13f001d15be1028942893312642b744c9873613242bf8546822f04e408b4b2d85262c4c28385858b0e1612595c17702bb04fc0ae475b879611423acc75b0eb20aa2594c3d716392c9e1eb8b25875a0eaa591c25b03ed2c861eb83aa963f09ec120448f8216131424784f7030d2bb617c8aed03092c761d883aa820704ec0814b1981222c642904b1b89ce2c662b484a8962f11b421e45018b0e140258ac3d90755122e254848b09ce0542235c475071611aa589c47508d52c462bf84c8961f11ec20d82930ac61594285453f8b0e14fa586c55d0a73161c29c4b0b95da2bca57ccaf905f912262448006961301cc17e8b0795da061a27dc06b034a061a24bc49709f52b9e27c8493800e124624984908f732b9c3dc42c389d60b0c582c4970a45129e2bd84a68a6315a42984b0380460522580c02309eb13d40a2848b09b5138624b84e095ff052426b84f095c3001c57081488213018c086810895fb00f40a94afb806a06b40aa40cd821a006406644d78af2135a27ec55b09f92be6003853115ef15a42444af589ca0542579c07305f52bc60118144959701cc5654aef8a6a0bf2576c4f90a6b150c29a4aeb85f60ac4574c52d0a2715e42894ae7890211f421c4ae5828e2b8e0038ae189ae15e42424adf803e01c40c9830515bb04340414adb86020ac256cc155159e061a56bc57b0a3d2b562b484f495a7069c5668ad182aa2b3e27984e58af61392566c06f034e061a565c31505f92b2609f81b2958f0ce40e683bb0835) (q (ReplayFast.packedGroup 6 0x320e18a855885f7019c18182fa99030a0c1064c7f827e28e263ec6530cae0aec32c4b4f874e2d3a63dc6470c460f7c3254b3788ea2cda46ec06d11b92f7e1998bde9697009c5a54b6984ae090256bc00505f1100e201803d15ae139415f8b6917e131e60c78c18819304c409980c898ef0ffc1df4c2b803a30aa63ac01d10d12e262748b8898e700bc0b28af595ea121a5b4c15f16d131c6113820c98df0a2c239441380b6015c0ef81788807104c2014afb89222bea0aac49102a9042e08d810a98db14fc1b1414f829e061a635c06918a90f961f28144979f2f3c0a3457b80d615ea626c0690066046c626848c98d32c4c091849d893a1642566c06f047a124c27c8acc98cf0f645344c6592da08144e24ad3807208f41028ad298ab059c01a8c548af700d42bd4c6380de08f401a8ae709f5318601a8bd88a4f110429382da98bf063c0c14c5d94e60eb45364c5b80e231660378a6a98af01c40378a6698ab12445c44c5389be154628c85350aa22e6a628c07100e62732422c0631089313e039818f0ab5217e032885e8af7124c2bd4b9997320ac255dc03915753136262810a85cb0b941654c4b850206ca624c20515f5311e0c78c16988b276c1d889ee96ab10f438284389577059c5aa4a87950e0ebc1d88aba95570e742284a2d95560ebc5414a27945a0eb45134c43870a144260bc06f182d310652683ad149130660378c18987f2aac1d68ab0987b11b422d4c3b807625fa61cc01b00ca063457048a7875a229a61bc18d18122b8427c8c3583d20612619cb5b02ce30c627184d7183d30be45383af112d30b60b387968acb08242b24c2b80c6125260ccc09047a3062432c865003a2802614c1b10af1309e45683b1112d30960f9884e984707cc4a64b19806e2c6415f44a9863606b42544c21807625ba60fc01f03e6051a60ec1f31837063c037823d15fd2d360188b4c95e3063c26f84f90ab7156c5784c1989f206122bdc4f90af52e1e01b8b86950f2a241d68a868293007c0f9814896b708145ad4c17847a0612065c0f1019530560b38afc98270f045d84c0f85a6201a602c031181d0f9660283e4979f2f3c0654c1195320eb454f4c0f85aa0afa5cccb990a2d1476169851d17d9139e20184e717252eee1d2846d17762f325f1cbe30821151616984d70a2615145788bed07c20efa46ec07300e22372606c16702ca1f52605c18f00de2b82604c03b0925301e12a81f6980b152426d4c0384f607ea600c17302b52ffe14b812a97fb0e741ae4bfb827604e40694bf983e623025fbc51b05612fd62328b1f08b50b9e17382ca97c706745c94b3982662ce207dc13501f52e0601c8b80974f0ddc5d34b37825e2cda127c381049d020603280808ab3073c2ac4bdf83862f8a3cbc01b0f2d0446128811084470dc4111419b867a2f7a0bec383033505ee0be82a302f52f361ec8bcc97870dc45e14bf383222df25f8c03d02a114a61c1852896db0a2c095475b86f21d6a5acc23716b10dee1bd8b6c97df0d1405f4bed85a62e6a5f5c2990546082a2acc33d0162160c5ef44e78ab2139a5f4c36d076e11025f3c1d103652f960e1841a97c70ffc20d41f585460a7c0fa4223844611025f0c3d707d20eaa592c15703690f561ea8b2497bf073c20c40fb843e03ea59cc22306e22ce207dc0410396142407d45118a222f762a0835e97b7126c2424797831a05122bdc06b0af51c360988135025e1b1c028870c80ff04c409a806500fd1d2e11780d106ee04123a2c7970e96059c3a2479782ca05ac3cb4bd980d212525ebc06f09292ede1048bb697ab0b2c1a082cc95ff2bfc0c2425b84b607d25e9c26303a2065239dc0650e750b8617082ca97a306643154bcf897213725e6c46d08151bc609b813b0de2037c3974bcb979601cc032876297971d7c033879a898f043c08f84cf098d142625f8508893f0e3413c81208337094c22f4007893e001a04ec345013906660cc829f03352f260e7833d08352f1e143840708e5161e111837101f2161c0594bc5810e09d40914bc3844610fa5e0c37305952efe5dc843306a201625dec28b025102760ea809d017d2dde1448b76977710440eb843497730d342194bb7836205725dac17302b12ece18c82fc8e0b08ac22846f380d61252362c13d026e04ec38286c501121bca217c34d085d2ec623684388af31034208857902b12ebe13f8126970308145c04bab87be2eaa3adc2350eb513362be846082230e0c03e83e3022213342304bad843a10fa5d5c1c908312ea61be823702092e9e0828b4306b92d661be845096af0e9c1e747b98f722d62599c7b916ad0e8e3dc8b3285531ee41d141fb8f720aa20fcc1fb053a07e25d2c037057d2e8e5bf841a966f0e3413c8b36974316145894b9f83221cf2265c1110906126c265457384460dc4220841b0ac615ca5cec41b0b0602ca25ac4b505b52e6e01182ac8daf01cc36b4b998a920f925cbc3a7001d025e04b800e899315ac2c28468849f04c4127807d09912c761ea8b1c972b01cc583cb0717052e4e0b38150972305e402c4b8f827e0eaa582c02316092cc60398b30971b0f541d54b3196620be25c5c11b01212d6e0b38b5a971306b401a8150970f01a42494b858c9a0fec3234b0196020612286c57d0a191206240858309052bbe57784f8970701cc17c4b818922) (ReplayFast.packedGroup 6 0x2c541d0813b027a2d2c192802700ae015409b894300ea02a43ad81570875037614683a10652124409d828f05b6039406d870281af00e406b801b003e0d643a940d780720a9415082a705361d6400c83590ee901760d384ec807300e41d0830c80731e8401c801d0ec900e63b28039179612440b780dd00ba06ec06b84950a6e1dfc579878081bb037428241bb827204ec36f813d02761bf403b86c081bb04f409b813901ba1c3c03b86ce81bb04f409b813900fa01ec36340398eca00e43d6879f185614dc070405d86061eb201cc05d007208f43cf405d827a05bc248813b0f361d8c3c6818d0a0a035c27d403982de124401c800500ba1d743ca830309aa06343c3405d827a143c09b81bb014602940ce831300ba0c0c584875e80bb0674248802d000a04f409b813b01ba2c1c3a3878905f214b42898b9b059e01740ab872901ae1c020ddc16f092200b400281bb0e7e1d1c3a18303031a13520ddc0090a1e001409e813b00aa015c0af8173059e076c0dd876506060ab428a85170a36151c56a853109c2147c3c487910f1e2e0c63b81868a3f1e5c3cf450f892200cc3b944fb89f61aea282c13d026e04e4393870900f21b3226ac491026e04ec0c286fd0e4e135427c44fb827204ec36d80790df913be0d584ed95ce061a070c30315e5037624881370276037407086ee89ab035c2494171872605c43a844b5804a250a0c1c18d0305129601b849285ef14dc5c142b5873e0e8415a82f716920d72248c3930ef5122e033854e800f001c024441d807a12445f8441b834a2b4427d42f1831a1cf2163c13d026e04e416386d505e21cd403b872085e3021c045872c828f008c0a341db873e04f41d0813b03b60bc2047c48b011d0e6600a816515c90e5e1dc8442872704dc09d80ea86b71db43b4873b0edd0b1e09e8137058e0d6c1c9807d0d9a02343684393827a04dc09c86c9011a1b1a1adc137027201ec04480790e110b1e1ad8079058d0d6e09e81390da601f436542db87420c9c09b828d0d8a1ce406c872e851b0b6c3d1828d0f510b6e18b831b0f550b1e09b81390e46021c38842918a3e2e92147c1370de21caa146c31506321daa0fecaef0305076e02a817305dd05c63af87550eae08f4626416f854e0a840ca416d834a2fc2096c13d026e0e8405180a503620c92080c1a7062a2cc2064c35b055102fe1818aea816b0ddc080409f91e223dc18a88ee81370a0c076812480ff03b4093404d86da01141de84b50165012e02686ed0136027c0988135025e1b1c02585d100fe0254007409785760b6a03fc131013e04bc02681350d8e013c383870d00fe025a04ec2bb063d025e0978131013e026c02581350d8e174404e80970a76027c098812f0e16013409a86c7009e1c1c04d870d010a1e741cc839705220a3c1c9803f025a14ac277816f034e02fa04bc12f0262027c01f804d0136012c38681350d8e013c3838399072e0a3c24c8525012e1c4406480b50e3210dc38b83bd0881025e098812f0ba204d404b86c68193027c098812f0e16013404d870d010a0e64146839308022c4c2c6853d017f032418f40b581920b6c1da83bd0e2e0df45ba409d812e1c4204dc04d013e1e741cc8291026204d4097803f01361b1c386804f017e1c1c38a83bb016a1c445f7809d03b61c2c384816d09da158423e841d035606443a7416d85220a3c0b78171034a06343a740b5877604d409781310d8e0e641cb80b50e320a140b68bdf08fa1c2c1fc81d5037105b62b38505025b0b6c064c2bb0e2502d61dd80928137013414180e70255024e1cc8291051a0e4c1fd841b16fe2c4a03fc3b5077a1c5c1be8704809b027c0268131026604bc37c86d8809b04c4099809f0b6a04d435b812f0db21e7404d80930dc22d2400786e30022013436e82c705761d843bb878b031a01fc25284b90191027e0b68283013e0974096822503f607f405a812883fb1e740b68c9705060974096822503f61bd4099813503fa325402a81d30d7d07f612e822503f9027e37a86e70efa143c37a816d0f3a04cc09a825909aa164c35f809f1931135628786f502da1e740998099012613542e1477d82da1be614181288dcf044c0128c8e8b87170c373800e8d7f1af435d81810d7d1bde0b784ef0aed1bd60b686ed85061bae07381268dd304fc10546e78b7606042de45c38b86003a0b6c11502da04bc09985b7193105b60b6879d026604d409786e7022a1ae404a86e903022dc437646e7826a04bc373850f0d991b9e0b680b50dce098613081948dcf04cc09786e7022b033c08a46e58bee003a0b6c115019e143c09a812f02661ae43ce839905220a3c1468393025a00fc3738c970dda06043748b35050207540dc81b30dca0fe40a5877d03f6099412e86f70dd605040b684ed0b1615845898bab0df2101c37a477d825e04cc373879d044a1bac0a0823d0ef9326e12c82409933135400740bf86a202fa25bc4a3096d325613081fb03b2325264bc259163d32560ed8054809704cc0988135025e1b6402586c6992700f401182d315ed300e1128c0282ab00d40aa4c91834e0542647c11701a505d605d817505da0172080c0d10201042e034810a991709146454c8d86a210ca645c21b0a0d322604d8124817f078c05f4c878502075c0fd4c8597622c5458b822b075e11425bdc2d716f5))) (q (q (ReplayFast.packedGroup 6 0x27214dc33d0535167e2cf846b14c6064c442459f943621a40c88a0288d7063c0c6889c86f3036c07c4235862a069c584422b802e00743dd40df81be08ac118c3790682055a115c231045611ac32782370b82037c36d800b074e08d414e82a300b60dd40ab834506860f44366446b81be1b6c1d38235045608dc1ba8157068a0d041a186df07a2141409f8819040a11aa282c5610d82164a235c0ed0d910dbe0e681c50c610cde321869d07fa1a8a164c13f0d9509ce333814d0c85093628285c081bf037c36c4203848a093433e40fb880e06d206fc6db046208dc06f82730b7e0cdc023859f069e194a06fc237046a1b7c36d83a7046203ec06f82c90ca6080c1a8865b07a20eec63e882a840708dc11882350dbe03ec2df80df0ca60dbc32b822b0c9e0cb436d813f04260a8c14b859f0dc6072c56481b5010a0fe405984ab095e12cc2c284bf0ace03e423e82030cb611ac203865e81bf08dc11882350dbe03ec2df822b0c9e0cb436d834f069a167c32d81cb0dc61b841da80ed0cb2037c36446e38b3e195c09f800d0c72029c0a6808b0f991b8609f82a3052e2b240da808507f22e7236fc00b00aa0d3c02d42738db608d4115823703ce09ca36ec0470ac218fc1a883ff0d0d14ee2de80410b391126523816b13f5111e045809e84e7170429d8041069e168207dc6db027e08ac11b82a3052e03b413981b510821124223847301f5112609f8819107a1b240b382050ffe069c31d427384560e741398b17089109ce1ce800d045608dc14b844708461b745a78ac9069e01fc05240fb845603ec13946dd8752108c20742738cde0a7414b81e5048219fa07dc6db027e03ec41e881902ce202a07dc1fb01861b6c09f822b05460a5c36e81b5108203ec3218667029a206207dc4750db608ac11b829d08020fec2de863b0c8e09cc1a883c70852167431f846506de192c12680fa8dbb0ea4211840a81d3166400580550c2e16e4307800d01d217b405280d901121f2a36dc23504621834115829d052e183c0f282410c211b661ba81568dab0d141a086d38b321b4602186128d9f185430d8599074e0ea430483f500f60f843e146cd8ac2198c33583bb100e05040ca86248d97081440d46c9827e1fd43f581670fd91b1e0b589888d8b1a0c1a785a88d8301142e246bf926e05a449e46bb85fe0e9c1d48189028201ec1f183f710dd1ade0b388048b87059c40782d3102116d60b387e08ae3200c60788008ac3010402385a48a9f182c0a086228a8f0814499453b8c1e011c331452b8c5a0aec31745218a4219a406c85fe8a43036c06f85f48a3f265c4d182d90fe114562ef85e50576178a282c5b9029a16f211dc23b071a1412287c13f18e1141611e849d823e127423444fb88f6073428344f587120e3435544eb9862054a26cc45307e113561d383a902ae05bc21083f108a6102a266c13f01d62d9c077449183f207cc306441d82ca005420e4337827e00fc02180410ca618341e5817a85b70cdc1bf82db01610fb61d3834706920f321e2c13f126e24ec3ef893d05b205a430943a185e60e7c1e2880110060b4c1d043c5827e0e7c0b489f705b20e8634483b90d0d0e7e30d861d076e184a1c9c00b00ae17342e285b9077a201c022859286b70764597430f8d3e0aec344409b813604a2186c3db03260c145e842f980462b6a16fc07d11110b6e26684ac854f07cc4af426384c60fb40ee819683a304fc0e881b484af095c15342c7858e063c4418301110d0b1e433830110d50afe11e8888856b0ad40c9818d13990ad6430818f10b90aa603b80790c550a9e1d383a903320fc40ee8194854b08c40fb404b876a04fc02587450f0a05a43a042a184420ee4220429b839e02ca06bc0eb01de0ddc06b429180e6019443d428f81fa03aa146c265022507ee40581f30fd1076e27a818481931a041d5402d805a03220dcc02d190d05fe0168c0282e300b43dc416f805a2cca0adc02d0e49055e01682a8827b00b40fd413b85a604ec0008005055e2ba417e413b85a60afc57b8521000615c209cc02d17aa2f04154413786ea2d64228820701d904b6104815b08760f1411a80f586ea1142079c037052103760168bd50551035e114810481530c5c17e4039862e13aa016c7b7007200b41d280a907620a84232829b048230f2054c0a9005a00e40798027027600e409e8b4b054a0a840fb80dd00ae250c02a82cf00be057c01c83af0762035c2488793025a137c07a8c090f4904b660f877881eb035c24884d909be151c60487a9167a1e9a079c2a700720ebc152817f054e0e8401c83b1075e10d41508465073e0a942288491027204ec3c987b30f6a1ebc3a6841502d61bec38d87330e6203cc07a854c81bb00e40148bfa815300b401c83af073e0a9422883930536082c21d402d85360e4c152802d041604f409b83a1054e2c5c0da812d064a02a406e412d80720e7c152843b1616114206ec393054a0a6c10580dd0ee500b601c813f162a0eac1eb802d001204b458582b5059504b61d0829b061e05bc06b82a7064a04b40dc8171058e0d6c3b3823d0ed100b601c813f07560f5c1d0830f02ae115c5e580d7073e0a9415b843908a21d6c16f8159033a00b42448ad503b61d5c3c18bf30efd076e0ed879e805b124401d802d0e91076e06b81bb847a13b20abc039027e) (ReplayFast.packedGroup 6 0x16242c68b1109360144061828f021e0e0415985fa80a317f409f800d17520dec01f80510bda165c05283350396000c0db80b3011617c213dc0bd08aa10f421c80df0dd2035412c80eb06fa1aac303867f071209ac124810704f60e5426380c308a22ea4175835c84f7115433f810704d610f421c80df0dd203543558389023e2f74268425984b21aac303867f0d461a341c4826b020e0aec1b3811f06c61504268425987220fdc12c867104f617e21fbc5ff0cee09ee08383a284b3002c006836704b21b942fe826d05761cd4234425986ce0e8c38b81070b1619d42a082bb06c502f621c80df087a0ea422d827b0dd20354075837d017a1c0c12c8c9b02de0e4421883f70d161aa430286a106ce0aec39a8716886317442f283910a2a177c38b83670e690e461c7839087ef09641d48439087a037c22d827b0dd203ac1be80bd0e060e0c0b7843107230e441c3838b07ee1a12218c4390752116c21e827b01be1ba4075837d017a1c0c0b7838304a604c412c847501aa04fc23b82790e2e16242c7857d09a61184091808508a2000c1208b69053e02141ed83a7027e312c2188c7b07a20f040438177009e16a223bc5ff0bfa10942fc4259875210e421e80df08b609ec37480eb06fa02f438180d50d56181c35a86a3071204bc23b824104b217ac1c1842502de1a32212c36705760cc4636850a817b10f41d4845b04f602f414f8240874713d413c849c84ab0f841f186ae82ff04fc30d86870c621b4c32d40bd887a0ea422d827b04aa0fe409f81b502fe10e406f83a304ae1ba4075837d0472055c05e8450866f0cdc5c2840107fe1ac21fbc69b0bfa1aec35140bd801a03ac06a80df174e0d641478b2f07ee0d1405580bc87ef2f54196800d07f20e9c1d483f701460cac2b786550e82192c212869908021a6c2fe86bb86ce2cda34cc6210c6e1ad435d85b28cab17ec34c864107821a3a212c3f9001a028c195813f0c961d342128655034e23fa32ac87911e1109609f8909122623d411a88fa84ab0e9c1d4843901be116c21e827b04ae0fdc37480eb06fa035409f84250caa055c1208bd5053e09542288ba706b20a3c5978747036a1d2400680a30c960cac3a6874e8e8f108c3a3464b8c1618e4311859d0d76192a3a6c74d010e022c2fe474f923e212418389028e9b165c2d983c10d891d260568345069e1b142fc868d078218fa32ac0df074e0ea4064862b0d2e09443ad8c070ca9109621282cf0596002c1d382b7075210e406f845b087a09ec12b83f70dd203ac1be835d051e0344120829f04862cbc32a8841151a0b5454e830711411096167843901be0ea422d843d04f61ba4075837d08a210943a3842302ad1d1e09f86e1179a06cc3a1c32102ad10961d3842507a2074c37042d1859e0b2c16883670b3e18ba3a0c37f070217a232ac5fb0d32185432a862b025e13d413c821b038a1cba39dc5ad076e16ba361c47b08f21ab235fc13f05b21afc0b5816514751afe09f88250ae3170c2b8431f85760c7a35ec27b04191ae628286c88b6b16d439d86be8baf046429080e50b81152e2f585d70782178a1c6c38d18d113062a586c30d72023435e422384460dc426080f6816b08bc05a473f80620b5418a8b6a80ab00f402a415183a60a04592405599222b3c0a8402980522e5c02a400981fa0022015c01500551cf628982b08e7705940b589408e7305ac15347358b1615041b1451f8576022448742a58576147a0aec15d02f10026004805684bf097c152456f8cbe195c2f983c10c71153e2a781410bde18dc31683c184ea15ba07ac3c101be03d2369c14105b103a607886d301d11cce0f081788897037c22542d98e6615c416c82d514311cce4008a0f02d227da2dac7e70b6a1f7a398c7bb0f82059c5c787bc8e5f11d4596472d85a61fba395c16502ce207a394c9fd103205ac5244727834e06b446547258e46112440b472382ca059c41d43c187820a7c5f084648def1bdc1af4721984a21ca0c2c06503091c6e44388a3031e21aa38cc47504da2e84645471784f211a238ac81d05561ffc63f813f103e05ec179816705a6184a382cbb1171a1c1458b4713876a04fc63f87ff02f6059c3094705875a0dd4382471183ea05fa387c341069e0292001c3d9179a10440eb8c4a8003000c0008205047a2b62115c02304550c9e039806f10bd05ce1ce8326812b05cc04a470d80da2eca385c11901dd1c2616a8b4c82ff09540bf470788a610e2381c33f02ad1c061ba843a8dfb0dd45d8409582b20bac0138b4300b20d2c4a1809516e51bee14a829f03650f9e183819107cd05460d38b7c809301240a846f78a82162a177c0df040e10ea02ac029056e0cfc0164025804a03f402d8055069e0bba37ac25d03ed1bc628c8ada8ddf0a7c15181f6828f059c0a34049811601220adcbd502b51bb614581268dcf0e1c23445438a8609ac1c480db097a133c08f46e383c2089c09e46e188da0f64206433b8676070204ec33101391b6e1dc86f7054115be1c6808d080231a2199c33316b90c7e19983ff17be2c3418f45478a8e15bc49546cd83e627022c1c3f117a60fd221acbc90b060a6a1f4c44502ad0f061e08433171a10d21e0c3c107d210d2090c26b02411b2e15a885b137206444de41c1810e070405946c181b2085c07c4237846e0df4081409d870a)) (q (ReplayFast.packedGroup 6 0x1140e041a3874e0f4c1a68b568243191409081610c32068c0cf842d16ad067e09f819f034a06ac224419f827e067c0b4816b11c5068e00680b9014506860d281ab148d067e09f88e702ca23ca0b0c29f0c8a17fc1d3813f001a0ea437181df03b205ec35285ab014618bc1f680870d220fd41f0807b108d048614f864517aa07fc2ff83a7027e0034090815f0dc6077c0bd85ab01460f3404382cf0f9a0b043e841218c8a2f542ff800b074e04fc0068619023a10b4215842f06860d24342869b01560adc2b8808d0fa9047630c86a7074e04fc35283cf077220ec0d3881482370cb40ff813f001a06740db8151036a07540eb80850e1e029430c81bd0b561a943428313044201341b6804505861b6a06cc00d01b1043e00180b501de0a1409f80eb0452083423680bd0c8a0a3c21b86a701aa17fc08781210cee047408385e50dea046a08ecc7f023a07e432c411d84ea11e4097821d048a08fc281850109a6141c0d1811c82431c4408dc65918462822087c003016a03bc142813f01d608a4106846d017a1914147810f08b219da087c23d030218bc12d86590d9a24d205ec13f017a06d206cc0b7014502f605d800b027e00340db81d30e1e016205ac0930cee036405a800308de1ba405e40d9812619dc09f820f017b07ac33440b58bfe024c33b826b025e000c14b82a3053a084c06f86a7016a172405e8659044a08b4290861901c6036412380fb832a18ba071c13f037e073432280fb0d4903661b88479052612c407b80c303f102f605a85c901be1a9c23c82a3052e17fc049867704d6000c09f8245017a083c113846d0c3206d432281bf16720ed41dc83bd0d4a2ee434240bd812619dc0f28668816b024c33b8229045e19a40f28658812711640014051943a07cc4ac400380a213d400183a901b202f422d80e301de19bc33487170b16163c2c885850932134c53d8661021e175c05a864f048a09e423a812f047a127c042811b042608cc56483230342024a08dc0b50c9e0ddc226866d06d22eb2087c23b1329038e05e8051000604fc10780d5099a03ac1148377041a113413480e301ea29ec11e867f0c7a069c0d2838c81eb04fc52a40e389ea0e8c08f86ab0d6613441b48bdc817b000c07180bd01dd038e11c80d900a213d4001813f041e19bc33487170b1e134c07a80e3021e127c08d841b14f5046e09f89c4821f0364001813f041e014433485d7016a193c1bb8a7b14aa014408d8003027e083c33480e30cde09e427a812f001a01bc5698ad9033a067c08788ed14661d0c055410f83de07c439740f589ea04fc107866f0e2e163c2698279131e26540918085034a03d431d40d980a2000c0ff80ef136e036407285c9016a079c32c40f5827e09f437d824080a3000c02886070bfe0e1c00180d5099a03bc07585f104520ddc13b844d0c060da437b86e6817b15fc09f86bc80a304fc52a820f136e08142fa4003800610e406f843d00a20a0437480eb06fa1c0c1188157068603ac1be80df074e11445d383d1051e074c5974051800610e406f843d001a014414a829f0dd203ac1be8b590462055c16583450e8e028c1954051800600340878439017a03d402880a3068a0c9207ac6e1068603d420f8464821f000c21c823105950146195800280970f442284003887202f412f843d001604fc00683a908aa000c134829905021044055804b0dca17fc30385fd0be617c41c38469080216342b180510bda06fc38c879d0ee206943cc405181be04fc0bc83b507922f7c300404b8752104406f813f09ea012c5978179007e0ed41e583c9066e043c38b858b0b1a163c292856309a6014432186830d3a0ce45f2405180a2191431f83670662025a028c05117be19e2087c4f50d561a8c326868d0d62023418f404b89ea0ea4208825f009619fc0f4865e809704bc09f84750e2e163c2c284d30096024c046840100a223a447b86510c2207c40b081ef0a0d024e31c860b037207340e2864704c6188a028c08d0802048411e88fc809719d432b86170c8606fc6454003817a115421c825f01be10f409f86e901aa0144025812f09ea024c087847504f21c5c2c7858509a6048c0428003036e152c2b78265027a06f40dc83c10cea322c30b41b98c7a322c305410f801a19fc351865f0bd61884135824504ca086c0878263037218dc32680ab0a9e02340c088e4821f1a8c097813f179a1ac427d84cf0246021404681b70c99024e02580bd0872037c21e800d021e19fc35185eb04ca04f437181d903a62f3419b86370c9a02ac0468092821f13d421e80df0dd2035409f82790e2e16342c7856309a6048c0428b350a960994146813d0dc60a3c0de81df066e05ec1da846507b6105c2d680890d39012e21c80bd04be037c21e800b001a1b942ff86070ba217f42f9826d070e0994234813d0b0a012c2f686e303b2074c0ef8bcd0bde02ac19b85f10b2e022c049c18111f9012e0de847504da322c09a804b0126165c0f1860080a310f421c80df0dd203ac06a80bd08aa002c006813104b209ec23a83f7070e043c16686e504da11a42c6858509360acc02842cd827e09e438b81070b1e19d426983c1024618f40428003036d0ace1be80df08a203443ad83c70be617b430081cd1915043e06a83f7070e096407582cd087210f4005800d07461b94124826d08d2) (ReplayFast.packedGroup 6 0x27e09f834f06821684333808707fe10d404f816711d102ae09f85f50be20534055834f0682165c22385fc8157180463f83a7027e17e41e883bb034223ca052c00b06a20d3402c409380f200a45ea80b5000604fc04980a5015611bc236843b036e1ba41138213044a08a40d181610dbe02ec06d836b0bda04841a18351069a17f428285970bf20aec04587d081771b7c0d1800b074e04fc2dc85cd06d204841a1834906a20d342e382b70a0a0e4c2e282bb0b8620aa055c0a5012601e40148bd5073a02d4001813f041e046c0558233020600fc029804f0176039433185a1020e0d0c28f8666820f198c33683a7027e0f343358179076e074c525891d14de069431d40bb81a20e9c09f85f50c0617e410c80bb079a18041db8205149502ee196813f06861ccc2fe83b50576149a055c13f041e068c06380ab007e02ec2fa860304320da408385f1029a06fc36d8a4b0c020ef41a685f8820f086409f8289036e06cc20381bd0c02081436d40bb807e068c09f80e50cda0da408380bb0c760a240db81b316ee0fe420381d50cce19ac2d083b9011210d205dc221007e002c0ce81bf021e090c05d847305322efc33583b90db624740d28a6e8177002c1d48471027a109c05d840f06820162087c1bf04ea088423c812f065a1214191849b0aee070415085a106a219aa083c13f05460a741178ac9020d02ae09f820f018e068c1ce810305460a741178ac901560394083c63b0c9e0654312814113fe23b40d28a0a815704fc2fa85f1059205344ff816b14950296049807900522f541ce80b50006002c1d3813f001a0ea438780a3051202ac5d88321035e101c1078a7b014a0f3408d80b70696040c0bd82b70b060a740cb80c7021e03942fc85fd020e17ba087c13f0cce198c3128107857611ac16c40c78c1e03942f6409380f200a400183a7027e0034049870f01460a240558bb10642101c05283cd016e26b408e817b073d024e03c8029000604fc0498289036e06cc5d8840903a607544c0898f11b6068c4d681670bda185c04485988127024c03c80c7132a041c31e823d12d9031e0498079005202d4001846f08da10ec37482270426089411481a30dbe04742f685b90c22183430580c718fe1c9c4c840c7827e060411e854303e6031c4b7857b118d041e09f8995131e069446d40ab827e11cc0da8beb0875028e00680a3068a02aa077c07b01af011439840d186d20d9c34440798006116422980ef027e0a140758229041a10dc23680d5005202d403c80d7020e17442f4812f0712179c23c839d065a002c09f835f0a7e15ac5d6850b0bb20dfc3a580d103ea17840b7834b07da2e42083c11501d5035e1b481150bcd01e606a8bd5065a043c12480790712041c135811f09a215041af839506d20d9c26386890186035c1748bfc80f304c419686030c0a11e41b483830a220e142fe833f06860d041a2832b0bf618042fc8597010a0f741db80790901043e09885f70cf619f41c4847906d20e0c28840e3874e0ea419f834307e1023e0ea81b28053043c0018029011e0b2c171815a811f1b6400180e3005206e41da80b5023603bc1d381a907a60f340f081eb02460da404741238db20e9c01481a9079a000c07181b9016a046c077813f0246261418784050649048e4ca89a7061e2ddc2028649034e26d2047c15f027e08644ca898f1302269c2208201007a15ac26781c50b6e17141c482bb0246078c03581a5011d07162208575096215ac09f822301f207cc01f81c502ee08b42f941eb8db200a41da80b501c6046c07785c10cda055c1ab81f90c9e25fc0f9844283d304fc00681b5036e075405241b987d210ea014c0e30052112c380815681ef002c09f8412805302d4071811b01de04fc21d81b9005205ec30785ed0c3a16e4138836904321fe44ca898f1302071425e80f7018612420e2c389099e14fc091836300d6069420e4029807e038c21d80b5023603bc005813f038a26b40d482cb00b6015c4d381df02f2084c116802906d603e4258857503d210fc3014029801a17142df82bb05a607cc2e3899f005224ca0f4c38906d60de425e853f06bd078e0918bc5011216f45bb85c6838b10ec05a811b01de26020dcc0e3016a046c077800b02be047402d81a986e6055a08ec13f0d9206e408e411b8bae14842db40e3816a000c00583a7027e0a1407182a30426037c1138225045203ac107846d02ae06d41b2837300b60f4c219811b024304fc090872503521b240dcc1650d8d06a609f87450d8605840df819f18fe06a40dc80db0c0617cc30083b903e22ce20dcc6c30b7e17342e582a10aee07c4191419f834e1caa0b0c5f101b616f2090c13f023a058406d86030be204843004161827e17342e585bd02430ee45038a25034e27e208ec13f0d9225bc0b48978823704fc2f685b90c16036c08d897112fa069c4b7411b8b72183430e811b06e60e7a08dc1f30445038e0018285027e082c08780ea816b02d407580e3021f0ddc0ab40e3800602d4077813f050a03ac114820d086e1a9c236810f0236038c08e81a302c22cba08ecc7f027e05ec30c872b0ffe05a450340e38bfe0a1409f820d086e1a9c08d864504ea0cb423c812f001a048409e81770486186411080e3090a0c8c24d8577034606e4352811d17d2067c3878684837332345dc85ab0d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f540ee842b03c210b404380a5013e011431480c90d06022431f4045874e04fc1d480450d7e0b642e187310e2a1c944158839102a20d40c98307020102c609f83bd05b220e40c7881e813f1864304861700a6184a04bc13f03ae06d203cc28b027e00341518207036a029c5b6403f80060a2c0068c6f00f200fc1a18bc7011f029c5de403f800600fc026c085177900fe01f80df009a0a74151808f032a18ca047c03f01be0134356808f00060a2c637807907f2027434a8097068e0fb45e48689016a11f41cf409d80f60f842ac404d811e04d401f80df0d86000c1458c6f00f20a74151839d065a01342b385630966027417f809f010a0c841a980b106d213542298197022e1d041cd83850c5a1a7403d848281630a7415186a5090601ec07d409f977a000a04ec04d011e00fc001828b18de01e414e82a3074e0ea404b809d013e18aa04ec5670966157429c80df07f20cb41d4833f068e0fb42078ac9010a02c405a809d0c3102d6005813f016902c614e82a3039602cc02281950c51025e2af857d0ace12cc047800318de00fc14e8bd5065a0e9c1d48189038e025c19f8347081e2b2404280b100ee02ec22983f2813b185c04e86128177167c08b8514812f06241d383a90d260fd4232869707be14a408b85e0809b023c0018c6f007e0a7415183f9009a1a945e4819b076e0f6c342819708ca0d1c31782550d2101360478003051631bc03c803f053a0a8c1fc8097009a0654318862b17920d1c1db8628809b0a741fc832d038e01345e4819b17560edc1ed84650d2e0d1c345404d81be0cb4005813f07521a4c19f834707da103c34e868715920aec042804d0c3602d611980ab80ae05ea04bc08f007e000c1458c6f053a0a8c1fc832d074e04fc1d482ff015606240e3807b012e0fd42c0846509360954058819b111221fc04281a50366191a055c2ff053a0a8c055819b07ba0f6c0cb84650c6902ae14e82a3074e0ea4318809f89b2065a04bc2ff074e0ea40c4807b07ea119412a819b111221bc357818b06fe1182049c63107ba18d2047c03f00060a2c6378079053a0a8c2d5808f032a166a047c5ad053a0fe419683a7075206240e4808f0b6211941ed83f508320cfc1a3855d081e16a42d285391592021404e408f87be09445d5855f0afa117203cc35100f1022603d808b058e211a043c5ab0b3616a42d280538576167a01fc00318de014c211839d074e0ea42268b4f079e00fc1a081d3081d01e61d4834500f2026420740538006014c5de4079827e0ea41a2808f081d014e1ce844f00f204fc001828b041a31bc1fc8bd502320214190805302f204f41218089033a2f1c04c80870d4e186435280970b55021e3618087013e19b435680930b5d028e24d853d0ac602c418e83050335024e09f8093014631fc4e2806f047a123a051c135039a08540b4829b04022f6a049c13f0125027e19680a3013e025c34e40a3844204fc2d085ad077207343d88b411495027e196809f068e028c04b86868147072c15d804c812f04fc04b409f827e027c04b8692813f04d41c2832d08a60da4288835f06fe14fc357856b0541025e1dc8093949628a40b28434810f0cb430e86170c3616641b48385026a024c1a38615010e114c30f40938c260e7c15d8a9a81130c8400683a9014e0d44207405386420034029407980060a2c06a812680a706bc05c80a6807f108c1d3813f079e0f341768176805317742ec81e50bb5000e014839d0126037c226809301be01e40148bd5016a000c09f846f08da10dc029809f015600fc044808d83a606d2044c0a30655021e1bf847b07ba1434230403f827e07a405180890bfa190c34e847b038600fc2d48087119623240d388d6807f199c321826f025e02b40ef86c5165604f41b3803f009e090c2e386c1042e1422044c1e901460cb405d8089069e077c595815d027a00fc02783b5048602f4046863b0c7e16f41b3809705ea1b0205ec5f50be218042db826f03860ffc0998217161d022604485f10116165a05dc8cf11ae0c5446840ab80522f5403c8093000611bc236843700a6027c05a800b027e02ec05e80d901ca01641a082ed018e02ac06d80e902060224463816711a5022604680890b39040e4c38317119103a609f85a90c8609cc04388c881cb01e4049802917aa000c236843700a611bc04f80df073a0e9c1a7804a81b704fc4c2897502ce268a05dc00b074e08dc05d834f06960d141e882b7023a184c1528616817704fc00680bb0e1e0d040db80c701ca03a406d80410a7616a41ff85ac81b704fc3f687f101b61fca074c13f049a130446440e5827e262c4be81650fed031e09f81b70bda166430d86170c160ffc04488d68177002c1d383d10d7216e42cc8613018e010c19f87f50fe20adc396409f827e0d0c1a8834d03d2027c11b80bb018e14143f687f10fe61fdc06dc31504e5031e07485b88177037c09f80c6813f0d4406f800b027e02945a8873280a7000c049843708da11bc06f807900522f5405a813f023608dc01f80bd01b2027c029804f0176031e1e48732817702ec2f885f90b2e180419585fd07fe0aec045890a8177039431d866b0cc61684043833b095614e405d832b0ccd02ee1ff809c813f036401f832d0016031c05280ab01ca18ec335809f00b2198c1a283670776199c04b8b3f17bd) (ReplayFast.packedGroup 6 0x2cea046c13f0e4a0e845124079827e01e40ef817b008a03b40ae80b717fd010601f84390006002c1d4804100f203b4046805705da0d042058045011e04ac14b829902b902361d3813f075205ec1e6834108160114047812b052e0a640bb40798506143a022c13f050e0232021cba308cd010601f843917aa0cb41d4804306820d1c20580410c42166430d86190c2e18541c381cf07f6119c5528ab50b1a0c5c0514041807e1b7c5ab8439027e01142d685cb008202ac40681671035011601f86df00860d0402283a908160b3c5ab84390772025c05585cf00f2171a055c041107d025e2d986c500f30fec55f40458752102c5ab86b30d5a16bc2e6861d0d3e01041fd807880871b7c01f8043008a014e02686ad07761a22026c3b9077a1a1a022c03f0dbe010c2828b57087220fa021cb57087216642dc839f0c26010c41f403f800604fc006828b007e11b404b80b5086e01143768bbd0dd6035417780ab009a0c4c02980a7036a0a7c08b4099827e20d435b881280f304fc4048723102d014e18986df16ae2f54196800b074e0ea41a7834b0172026415b811704c209741fa817f01b2014c0e68079019e20dc18a884081570e9c09f8151011e0d3c0ef8b44811f002c1d3813f001a029c1a083cd01550136058808517aa0cb40068b570dbe023c02680a7017618742cc861b0daa073c2c3404d827e06d4050829f009a030c08940bb810a2f54196800b074e04fc00680a7067e0d0415b8561017616bc2d685a50e76073416c80d10ae5023e05c8261011d0346042832d027e003405383410ac202ec2d2859d0e76067c40a40bb843e072c0598587095e1a9c25f80d101f102c600583a7027e17242e685cb0b8e0da41a0834501420f3402b85930b7a05ec0e785b9072614141108725033e1b6a056c33f0daa1b3a047cb5700160e9c1d480ad069e0d2c1a286c5056e0fd434f86170c5a011c0584079808e1b7434483b90ae5014e2e485c500a616ea026c69f0b8e1a741cb8616808b00fc05a8437012e11b400183a7001a038c02281a3079a05441a0808e808b025c1d383a9008a01340cc830909b1013602280e3016a025c01f846d00060a2c5ea832d001604fc006804d067e0d1c1848079018e021c37480e700ae05ec04f836f0a0a2ef404280a7016606d4256829f0afa11940be80ba812714ac314404d88da0a2c00583a7027e003415b834105d201340da808e809b04fc0bd83a707520fd414f8b1f08ca0ea41d383f50206024c03e804d01d21662022c0e3007e02d4236800305162f54006804506820bcc03c86e901ce1b7c0a8808e80fb036c03e85d4808b038c01f80b5012e11b4001828b0dda2ef4375845308b20bbc042813f0016015c0bd8bd5073a0e9c1d4835d01a62c8c37783f3036a0c4407d85a70c2a011434040e3874e00fc05a843708a6000c236809701c60d2c1d483f108b20d3c00582b705160e740cc826706ba1bac64740e387520d2c1a283a707e22f54005834f056e0f34361828b065a04fc11286e90176066406a80e7018e03dc098838302f6027c5de809901ca038c35f40e58d0a1a2434183691885038e0cc813f05b20b44392872902c6067c2a68648816b114c05a40db81b601dc07740db8b2a01ec2f040d7876a1142067c82f105a105441540b580060a2c05a811500fd02f609f800d067e029c0da829f019e044a05ac03f0876025c05e80e5033200fc04b843b017a038c072815f074e02d41a0834507a2036c06b82a901df01f42d340d782be002c02c83a707a20ea407480930986035c2d3409384aa024a074c13f10fe21bc0b287c281b7057c0058059074e0ea42ca85d50bc203bc2ef40b5800600fc2368097087602f407180e517aa02d4167834f0206036c2ca85d50bc617a42cf807b04a21c6c18b80e881b7040c03e80db020601f409f81070b3e1c6c08883e318ae22ac43f886f062a00f40a18b6a820f040c2cd8459009901f6154807d0b3502d601f8097087602f40af80df073a02d2071c15f01be0e741d380e281cb057c06f839d074e0ea41f880e3868e012a05ec459017902ee0cc80bb0d4102f601f809708da000c1458bd5074e04fc1d480bd069e0d041a383f1020601342cc808d01c901361d483a707e2066402685d50bc6167c12a807b01c501361d483a707e20664154804d01b718d4350859f04aa038a026c3a9074e0fc402680da82070ea41d383f10332169c349868f0d2e17845e883df0552167c071c71b062a22aa05ec097000602f419f834501c606645de8085014203ec2d386930d2e19cc2f0864117a20f7c1548181111103ee0cc80e501f6175438e85e900f603a207dc1990552036c31a867d04aa0afc36540db83320aa43a0825301d218c431380db07ba0afa074c1c704aa0b6a072c1990b5a16742d885a30b2a166c0c083dd05bd036e31885d50552132a05ec03f0876037c04b8003074e0ea405e834b07e203645b680ed01aa013c30d86190c2a185c30985d308f60e143a081310849013e09f81df009e05da06ccbd5017202dc5978199013d02f6001800d17aa0a2c01f846d012e02f404740c78baa14542cf40bd874e04fc1d481b503a2074c1f9809e81771aa431a80530d1502d61d3804a812f00fc2368003051600341a18351012e023a044c00d06a20d0c053800b06920e9c1a682b70752)) (q (ReplayFast.packedGroup 6 0x2eb4125856d0afa117422f83db06fe0c2c348404383f22f0c2b5856d0a7e15f41b0835f18fa0e3c1c2820308be1a82020c1f90b9216fc2e285c70576014201fc02d06ee03b2014c04500061bb40938283087a0ea45d78287052a116c006815706ca002c192837306ae0dd40fb8465022600fc03c802904c60fac0218047008203d2023c6670c7610043374041827e151c0868040808704fc6328042808b00345e08156808719b4333866f0bb61894332847907160cbc1274041840a2162016c13f1901002e0058297001a000c0ab80ff024d002e06f829d05460a5c006800300162d7c03f8225044e010402d8045005a030402185050b321b442dc404581be0e9c0018297053a2d7c03f822700820f4c005805b05960894006815706ae044c02180450b72183430985d300a2031416b82a70789011609f85b5008a171432980c50bbd011609f804705b21ce42df4043874e0f4c0fd865d0c1a194c32883bd103e08f43fd4041801a06a201fc3a9081e0b2c21d833700f1003601f8043009a0104005834d001a010c1a483a7056e0ea401f839d0006011422d827f180e326c069835c808b002c1a68349074e0adc232821104ca034c5fe400d8082014c021834906a20d0c01f8003027e0034027805904c6119414a826500fa01dc211804480ef0d341a18bd5027e1ccc5ac80a5013e10e445487c702d621d202cc04106a20d2401f80030752116c13f8c9b04ae2ebc03e80e7087a22ca029c42703ae0222027c043007e013614e8465053a0a5c1d4824108b501160da807a808700fc020842900060d0c1a88421008a010c5ac84390692098c2318117009701f44594043800600fc020834306a2108402180458752116c13f8044808704fc0208351084210ac1a18003001a010c14b81b5014e026a021c041001a0d44231842b0686000c09e8283050e03b405381248083000c1d3813f0082037c021834f00960f4402781df02ee02dc04d404b8082037c55540438082037c1ce80d70085011609f800d0752116c23f8b5f014e0a7c0da4043800600fc020804d01be2f541ce832d00160e9c00683a900a60cfc1a380590096021c1f9825f08c61134228843d07a20a0c37480e7008a04f40ba80d3066e029c0de808500ee16cc2d680430b5101de03b882f113e02bc485407798fa145403b8720810b02142cd408787520fbc22d827f16d1012e1a3833f0006003402580a70115012e001803f0082013406f839d074e012a02cc053068e000c01f8041009a037c1ce83a700b2012e022804a80b3000c5ea803f00820134029833f068e01640cc8087001a029c0428077018e022e08b82950251021619b86370c5e18c431686290c460e1c0e7852b01160cca02cc19900b2011419b889f010a024a02cc19900160e9c09f83d100b2027c43687c102ca21f2029c03f0082037c1ce8053087a1132042c8711116063c455407d81b601f431540538082037c1ce800300160e9c14186e901ce014c042834100ae0d6c0254085800600fc020804d0506014c0e8800d00f7029c09440438716010a02ac31716d5014e0208003050600fc02683a7027e00341d483f500a601ec0538055036901ee37c800280a7002c001804101be0a0c37480e70682015c1d383a907ea04fc01f805307a205dc02ac29f17e9014e005834100ae0e9c1d483f5027e05ec029850500aa0262026c0df17aa0e7408c800b074e04fc1d483f9081a102c190819d050e0c4c19f8341068a06cc5f3812b07ea074c1e88059089e10f407380530a0a02640268055900e1f041868838809b14141d383a907ea002c15b813f009a15c434340538682002c1a28059015a16e2026c3a7075214141dd80990e261694064862900e6167c58c809c808300fc00183a900821034205832116dd010601f8003087201045ea83a7027e0ea40298085011a0cdc14381b503a201141518b57009a0d1c1fa808f05d2015451488a9155a0c3455e4055874e0ea41fa8055082a16b4349863100f60b1a02ac13f145e293c4578a751542059c02a408f97aa0e74082835905e50136001803f087201040298085011a0cdc0228b57050e04fc0e881b717aa002c1a98059017a023c04b839f009a1acc1fd86ac812f04fc54d8a4b14de28a441f88a902ca01560c68054811f178c2d486830d3e1a743168077076e22a2046c439011e014c0428bd5027e0c4c19f8341011a02840db408d874e0f3400582b7087204fc0468a4b147e290c169868d0d0e0ff431f408d80160e9c15b8439012e023450a8a1f14160b4c0d3863e812f0e9c1e6843914de069c32686450c92191c31d863f070e086410084c917d102361d383cd00160adc1d48167073e08cc0ae81d907ea02342cf8c931516297c0c88898811b18dc31883fd0c4502165ea800b074e04fc5198aa514a602140468313067e0d0415b83cd151e324c55f4085827e294c5198287036e0744022808516ae2afc0b385990c360e7c3048347013a1852046c00d014e0232047c13f05062d92046cbd5027e249c53c8aa514a606943218317156901e65198aa512ca07cc63e4053868a023c19b80530466013a029c34f074e0f3421c807900a62afa03cc3a7079a10e404b4041807e10e45ea800300160e9c1d48041069e0d2c1a283cd056e102c03c86df011e0cdc0468097873e2afa047c13f050e) (ReplayFast.packedGroup 6 0x69400089308067251449683af0066023c4a54033863200ca057c04500d200d4074810100d200d424384e5015e037454c8b5b00a624ba065cc610a6e1c32057cc63006a01a424684b90216041407781f3019602ba085ca6f00a6253a074c03500d2040405180dd01d1041e556805312b9011606d8045003e256a082c137176101160818a6b008a26aa081c00f06ba0ddc057400f80ea003a080c31715f103fe1818bf681bb0b9406e409b81fa026c14740db80ea0352005c317034a002a03cc08f01b605cc03c400b801600fc0a1852f09ca05b207dc01500361f12062c0c501a902f61ec80d0812300f40348487094e0c6c0d684a918aa02f404880fb1351039653480e5155103ee0ff870a81f301c4034884481ef01ac27740f5942a007443a40f1803e2512077c8b7129231ac4a54049804600f40b28c0505aa0122074ca9f14ca063c532857b121903960b3807c817b01a405e40b582ca00ac5c440878046006c441405981e202d2013c31515f1003e013800e80ab01544e0808713a2279402c80e481cf01d44a140e581ce01cc1ac893501ca137c0a440e7819e27ba043c9f30186021a072c9e312d6039449a40c797da145c298831516c6001428e4077862a00b202ac9f313b6021c4e080ef13ca030c07380e90272008c063807707b211b461488dd01ea021402a40778046279403b830117da145c28d8ad50a62138407b8ad716f103de4f28315189e273a03bcc5113da25a418a807681cf03a409c80e681d304e44f180e9007625aa074c9d100e6008c24a8537000603a2063c9e712ce272c01d80c681cf008c4e489df00e6039a077c0ef138103d601d8037118903be4f280a3004627bc4e8807301bf037c03f40eb87861b82074c9e313a22b2c4f8405593ce277c02a88de81cf1bc457840e5803e3022043c0871385026627280d915f9021e4f980e50132021c4e089eb13c6039c1ac8935186625aa073c03d02ce0d6409b843b03fe13ac49a40e5810e016602c80dc81c700bc1cc4099810e279404c8b0b019e0d644e8893500e6007c0f989e3056a00f45704099819e0ebc04789b9137e26f458589bb01320c54297848b10b5037e0c784e1092e30d4581400380061c1206dc0031909035e00183d481ab000c5a440d180062b1a007c003001d032600183aa8133069c18a80d4810f021c4f289c10272034404c80c90765024e2498ae509d2024a064c3db188902664f289f3010e270409c80d101ae03242368023074a036c0b380990602037c01e854516f2138c1898be281bf27240398aea8133059c4ef803d05a6026426f84e90126051a06dc9cb13ce277403980da81af000c38289e513d627c406b89e281a3000c58a83ab07ae03244eb89d313aa276406889c68193008c06f83010192059c071818f160a0f94169841513c1038e4e489cf007a0c545bc40c9939627a406489dc81bf279c4f689df01af0c546494087876a27944e0813901ae01044f289db13c600f44e88073010d036e01e808681b307fc58b40d780062c5406b80d9060227440c789f10202278a06bc003164e2c544eb89df13da31444e6802301ad03664e389d913a6069c18a804301aa13ca06bc03d062a069c24380d58aae100a062c0c5168d034e0018b1c81a300f420a8315034e139a067c003165100e618080388193063c08040c780e60212062c0090e3e077c11381788187000c104812d087a115c1d540c185aa2bb205ec03515f501e61d88078817711b45d8837516a902e6032818d00362bfa05ac1f3179d01561698054816301940c6801b16c102be04d80ea815b0c9c27640ab80e6061a053c0271285015e01382e9016e015a052c18f03b5028e0018b2681430c24174802716a5004e050801b00262002050c867002a1efa04fc18d00ca138424b855a813b063c58040998a322bb204bc097184e008c4394097984e22b41d6809d012e0264440409783fe0814459809710ad027643980410132220409c88a1007a30542748493114a01cc4464099813204e44504099915a010445283a705a62234039809916d622cc18a87051161026601d8857025a22ca02ac03700da015204bc0ed16b210ea049c1e702a500ce0d68c49163600ca047c0031629022e29b82fc8083025c6208c5d187e289c543802301160c0c0478c110082146429a8093055a0af45c1404189be13e43cb85550081023e1818073011e15440af84f902b206740204097812e00f409c8c10812f30fc5138a870046022c18180670dfd024e61f808b00ce289c54380230925023e039830318a61e5a046c1f31871022e45388ac811306340c240878046021624a807f8a362b6a022c205008901f603581a515e901ee18c81ab161101e61d783a717760e74642407780760b4c5b5405b806200f43fe405985ba0b2a019c06900662e2a029c167003e013e5718c1e809b08f4085404b831a2aea023c0170e1101160358154808701cc62f404180ce060a01fc07305f900b60398af8805308f40f6400d86360c5c557400b80e607f2001c029001a055c005800307520ddc1ab8375176200b4076807f0dda2ebc14a8287081a116c08984650822098c1f58c89009500a6006815706ca002c001802901aa00fc1bb837306ae0d541ba8bc103f210e4383832508b2010402186a70cba0c3c028404383f2010c35486590cee))) (q (q (ReplayFast.packedGroup 6 0xbe0ed818f031a025a005cbf312f50016002801f0036008c4278359112d00160058005006629b2005c00b005e00cc0028139152500be01a803d00aa01cc017849309f2305c0a08092806b00140198139153100be039849309fe06ec014814d0125001601a8a6b000a002e0248054800b001401a8a6a800b00d400280450066002c02980af06ae055c02c802f0272052c44d8829185a03f406284df00ae0b3c28c82af14f901660b383270125014e09c89a0806b00d401e8052806b04e401a405382ce01540388092806b29940b38073006a00f409c8055047a076c0c688a0809708f402a403582ce00d2002c04502ce07cc60f84df0976023400289ab009600f404d80548097059c27581ff00b203b2002c167183e137427e84db15aa07cc029800500960152029c32700a502360b3808d012200f402a8c1f09be12ec0f9809b82720334442409180a601c402a408d82ce307c26e84fd09b62b540f9807300a60154038804b847a053c0144045809629ac0258167008a2e02025c1671702012c03988a4804b00941b9871e80970194025405f811a2292022c067111900d60398092806700cc00f801b006a0d644274035806600540118827001600cc011801b003e01541da8087109a00244298ad3185e023c44a4033806a0154019805f012201c4022409180be01c401e83af011e009c53b405f94d601260378044806700d41d7808f161601540198a6500922a8c03881a718e620c2024c05500e200d41ac8b0b16860bfc02880491142063406684b715b900ce530805f183a00ca01ac09b006a015401e809100e2124c27c80a3013a311c52e409d80e2011452c409194ae00f4037849309f2024204dc03500aa027404d400986ae00240ab409d807a01c402280a30139028604c888a813700d404d80548013035405b82ed0011026e62c803d092613e404d80918122229204dc8870146299c18386fe808b00f424984ff09f206ec0498c17029a050401440358272026c02a803500e20114418409b85ce29fc01a82e70135027604c80851111026e02a80710136028c2cf8c17092e01fc54f409b817e221204cc4950a6e0bea01ac099006a04e453e403580aa04e44148a6102ca01bc11e809d006902661738a9680670ebc0194091831a305a03ec06d00c2224a03cc023112d017e1ac895480930d644ac403380662a5201ac0a31529002e005805480670f5c064400f802a125428d80c0801702d4038800b002a059401a803d0125002e00780230092002c1ac8904801f01240078035007a002c02f891500e2124c274803306b2026a019c03d00e2009c03c80330006249203cc071010a0aac24984e901962d6c48b405f86b224540388905007a021402f404980160124005800f006a00f403c807d00e2009c249848709d2024401980a10132059c48d40a191ae30cc48c409b81ba233203cc00b006a00f405a8071004e017c0428bf9181624141d7808f11f9017e0518920801f002c007805f00460d64068405f801e00d4005807900be01c401e8487004e026c60687dd01321f6202fc00b006a003c03c803d0fa6244406a816700be024a03cc0a100e20d6403c80d181b61f3a03cc03d01b601e2050c09b0fa501e601380850fb2035c3eb400f8016003c024c01f1181003e0058035007a003c06880710572009c02480a101b201e449240d9820a240a050c03d1186014c48e404f81420d540ab404980e200d401e800b092a146c0138049009e000c15782d31231013e0058035007a01c424984df17f2051c48e4049810a0aac48b804902ce013a068c8bb122203e4029400f806a002c05a807101a2008c00f87c9001e22e2068c03d004e0364072892507b2034407140e5924a0f64068890681b30aac01e8027010a0364051891f01c72ec4222835c81b3249406b8922806b002c01a80d9122903765ad890081b301c400a8044819701c4466808511a902d60058914812322d45ad88bc80fb22ec4688c331221012645c8085117d01160b2802f012500d6005803502721f4201ac00b01ba2432019c91d02ce2e0446c400b8066002c07d40338066002c03e8069006a121c27284a1092a148c1ac809102ca012457e81ff0202011458b8a84812300d40348101106d01f6005807d012200d403480b4812304e40348035090e1394415816718d6054c41780d9106501f6034803500660d640748c63014629cc0428a5c806701f4019800b00d200d40808069006a024405ac1650125024603480350122014c09c87e2812320fc06580bb107501f6019800b00d200d405a84870122041c03e8165013200d407240b580d200d424984df00fa059460f80af8272255203ec83500a61f92019c00b00d200d4019810100d200d424384e50942318429183b500fa023c5168049106d01f60348035090e13942508c610a4620dc0b280b5009201f463380d11501011641180b5150100ce1da800b00d200d407480331616011404780af00820214548403380d200d401983d901ae034402880e310420214416403398c214dc01940e982e22a5a022cb0b008902be37e835c808b0d741ce8329058900ce3868aa28017036c02280af006603a400580af01df007c4a640e9803e008c01a80e9034a08f405584f309ca2e4c4a882e112ad03a64a282e1128d00ce057801f004601140818033003e) (ReplayFast.packedGroup 6 0x284a00ac015000a25fa00ac0150049003609c800d14690056008800993fa002452880150006295200aca550272290452689c3002a263451c806f0136220200aca39031e00245288c17020a13e4522851905f202f451e40099472270c4fe81391482002400a80311102063400c4009910220640048a3d003728e44e189fd031a305c27c80291489002609c8a411386291418a8a391102013c526823d0035001e0038bb7001100b60118c74805700dc379400f806a0222006c005001a003a014c53501c10086033808c803f024c04840118042001a004c009000d003e0008a1c800f003c00388ea801f007c0078029000e00ac00880e68057015400080a3011e00dc0348bd9091a14dc262802b025a02a44bb804d140900ae01b806914420214517401f8052001c00080bb1469003e00780071425006e1828b9e801f00a40038001146a003605e80ba800f0034003801f0036213c03a84b4801b00340078029120a015449480c300560f6c5908c5b11b200ec01f402b805a23fc0158920805b23e44898c7911a1002e24a851b001500360068029006e003c016806d020100b61ed8029006e00b4541803f164100360038029005e00e40168037007e023c006403f892a146c0058040801b00dc00680f305a60154539803300b206745da8ab8807300bc014802d006e125429b8039094a2bc4535402f801e2a24014800f00fa00dc24a8537150600bc44b402d80d601b4016402f862e122a007c00f005200bc46e884b11fe24a404d88d9031a1592017c915001f00a4007803f000e0254014802f156e22945358105013626aa01fc029006e01545358059156500be035802d80c2221a007c31700da00dc57c400781f6003c470800f005223fc193802d047a2f5c24489150fb6154c56a8c470162248400380a31235001e16b816b16f6001c64183be805b00c43ed400f80520154034802d006e04040078836805b00bc01b8059170e13e4623803f062e00b201fcab31506034c558402f806e2f640348a6b062e022a014c139143a04e4014890c8057016c03f40298272009c015802f113600fc448802900d6037c44e402f804e04e4015802f152d010e11e80b8805f01cc53f402b8272009c02a806b047a01d40538831005613e404488a08053008c00d8890804f04e4532402582722692010c009004a000402a8029005e00ec021807100420d640248026804301c4017803b004a014c0108027804e028452d405380e2009406780ef0912128c013894b14e22b7c4454043805229aa017c0c3132500a60048055004a0004193823d005e00a401d805301620d6401f823d007602c403c804280a700a401d823d01622292014c23d018600944d5805300520f6c59080970112267401ac4f1060600d2014c05f0052017402b8c1680bf008c00d885280bb26bc4cc8855062a027202bc4f90a6a125c03f899b00f6214a029c23d019e00a436b89b1060a215a017c00900aa08f41938025000200bc029803b0162015c02e8c090066137c0ce8159004e057c60f896280bb008c00f884c80af08f401d80b1019e010c00f884e808708f401d80b10086009c4554053805e030c012805700a60f6c590899d008226cc063830310ad014e061805280af030c06780538052305c27884d713620524498402f818626ac01d805f12b500a60c6818f10a900960d8856907b211b403b80030af1002609c8aa7156e00242b4808f02be026402a8a35015e29ec11e802e80132adc000805d013229ec55b8055016a00240118056801300240518ac1158a22cc04f8a90801308f4052815f0012009456188af157a027c54540258272063c6238c1b1832125c0f9807f00a600944cf4009847a2ed4600819d03fe02b4055803b09ee125c27e802903e6014c00489b680a7014c4b040b5956e015411e8ac511660c5405c82f103e60c141ac804f12c10176000805500e22b1402e8842815f006c45940a583b602940c688ae80bb0c5400a805c813f0c0c063409d813e0c0c17b409b8076006c61b40738046027c07f404380e63024021407b862a122a03bc3d901d62e3a02dc497188d00660378ae7182d005e000801382722872005c2d3055d00065188a0914420004475804b00f500065108019002e002c057807300b6009c04d801d034e214400080548017004c509800b003a21ca005c073004e00ec428830316c614b429b8513092e1cdc4bc8bb501460674005405b813a27dc5698054802702d40398012807f0114590401780ee288400c801700b6015418a823d027600fc11a89f90a66218c00484c5016d016e061805500e60c5411e80f510ea0c0c5b18b950a5a06742898bb50e6e28a200bc077144201cc00c801700b6004e0098026802f01cc0618017101901de00c8a1280bb00c457c40199462282400c8a21187601da00cca21018201541ac893f047a01cc00c89fd007a017203bc359127e01dc00cc01910e503060618a34816f042449b40b5806200ec3f540af807a308204ec983000a25ca04dc023003a218a04cc07300ce223a049c07300ce21da048c291146d023600e8098810f007405f4059847a03da010c02101e22802010c023004224e202bc01b1131014e03f89528087063c26f84f9028a15540214049810e2192022c3db012d004e1158012806b007439e403380de06ea00bc0170e7d)) (q (ReplayFast.packedGroup 3 0x1524040808307ce073c19e817d0b02126c015804701650006008800100c600740018007007a2b3400c803303220634005819d145e28ac51186e11826023a003ca4500c6021a000c013000e000400380110029001e535803d00c60232000c001000e27d2001c3d700060ec40644003803628d400180168013003c004401b8042001400f800f0035008600780051479007e1eb804501910056522802310ee007c05f4013802a003e0088013004e012c01080270272228409c8a7f0272003c54b4021827200841ac80508043009c09c80550086228200ac009002a04e40028a1c802b002400a803b000a28844398021001a) (ReplayFast.packedGroup 2 0x40028a08800300140018001027221cc0328007141a00b41838aeb142d001e43980030002001c5094003801a0022000c009000a003400180050272286c4378a11000226f2002c0050011001e00089d103220194183801d05622e6428b851b0946)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17310 : (runProg 6 (evenMask 217) (s17310,get4 s17310 0) p17310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h57 h67 h70 h73 h82 h85 h89 h105 h107 h115 h122 h125
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u106 := (R (R (R u105 (R (R Z2133 u73 73) u97 97) 105) u107 107) u121 121)
  have u109 := (R (R (R u105 (R (R Z2135 u73 73) u97 97) 105) u107 107) u121 121)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u125 (R u109 (R u105 Z2327 105) 109) 125)
  have u111 := (R u125 (R u109 (R u105 Z2333 105) 109) 125)
  have u101 := (R u125 (R u109 (R u105 Z2338 105) 109) 125)
  have u77 := (R u125 (R u109 (R u105 Z2340 105) 109) 125)
  have good : Claims4 f s17310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6796 u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u25 Z1371 25),(R (R Z7502 u82 82) u85 85),(R u25 Z1371 25),(R u25 Z1371 25)⟩,Z2807,Z4238⟩,⟨⟨Z270,(R (R (R Z6968 u58 58) u70 70) u122 122),Z270,Z270⟩,⟨(R u96 Z1603 96),(R Z7744 u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 (R u96 Z3309 96) 112),Z4554⟩,⟨⟨Z614,Z7131,Z614,Z614⟩,Z1930,Z3589,Z4993⟩,⟨⟨Z1044,(R (R Z7318 u59 59) u82 82),Z1044,Z1044⟩,(R u48 Z2363 48),Z3877,(R (R Z6318 u77 77) u101 101)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1431 32),(R (R (R (R Z7543 u58 58) u82 82) u101 101) u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2869,Z4310⟩,⟨⟨Z346,(R (R (R Z7006 u58 58) u70 70) u122 122),Z346,Z346⟩,⟨(R u96 Z1650 96),(R Z7789 u59 59),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3352,Z4642⟩,⟨⟨Z748,(R (R Z7164 u58 58) u122 122),Z748,Z748⟩,Z2013,Z3645,Z5106⟩,⟨⟨Z1151,(R Z7362 u101 101),Z1151,Z1151⟩,(R u112 Z2485 112),Z4002,(R (R Z6558 u58 58) u122 122)⟩⟩,⟨⟨⟨Z158,(R (R Z6878 u58 58) u122 122),Z158,Z158⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7602 u58 58) u122 122),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R Z3077 u59 59),Z4386⟩,⟨⟨(R Z405 u70 70),(R (R Z7050 u58 58) u122 122),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z7840 u58 58) u59 59) u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3437,Z4742⟩,⟨⟨Z894,Z7221,Z894,Z894⟩,(R u112 Z2061 112),Z3719,(R Z5973 u82 82)⟩,⟨⟨(R u32 Z1209 32),(R (R (R (R Z7408 u58 58) u77 77) u82 82) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2665,Z4074,(R Z6725 u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6941 u70 70) u77 77),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1559 96),(R (R Z7652 u85 85) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z3182 u61 61),Z4470⟩,⟨⟨Z529,(R (R (R Z7079 u58 58) u77 77) u122 122),Z529,Z529⟩,Z1848,Z3496,Z4913⟩,⟨⟨Z990,(R Z7285 u59 59),Z990,Z990⟩,(R (R Z2213 u41 41) u59 59),Z3828,(R Z6065 u70 70)⟩,⟨⟨(R u96 Z1245 96),(R Z7457 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2750,Z4154,Z6751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6802 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1406,(R (R (R (R Z7509 u58 58) u82 82) u85 85) u122 122),Z1406,Z1406⟩,Z2833,Z4254⟩,⟨⟨Z309,(R (R Z6977 u70 70) u85 85),Z309,Z309⟩,⟨(R u96 Z1607 96),(R (R Z7760 u58 58) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3321,Z4578⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z7140,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,Z1962,Z3616,Z5058⟩,⟨⟨Z1095,Z7326,Z1095,Z1095⟩,(R u48 Z2408 48),Z3882,(R (R Z6354 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6848 u101 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1445 96),(R (R Z7555 u59 59) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2878,Z4330⟩,⟨⟨(R Z351 u67 67),(R (R Z7025 u59 59) u70 70),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1658 96),(R Z7804 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3385,(R Z4686 u107 107)⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R (R Z7170 u58 58) u59 59) u122 122),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,(R (R Z2027 u101 101) u111 111),Z3658,Z5249⟩,⟨⟨Z1163,(R Z7371 u101 101),Z1163,Z1163⟩,(R u113 Z2517 113),Z4018,Z6586⟩⟩,⟨⟨⟨Z164,(R Z6897 u70 70),Z164,Z164⟩,⟨(R u32 Z1522 32),(R (R Z7620 u58 58) u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z3099 u122 122),Z4410⟩,⟨⟨(R (R Z481 u9 9) u42 42),Z7055,(R (R Z481 u9 9) u42 42),(R (R Z481 u9 9) u42 42)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3452,Z4754⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z7232 u85 85),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u112 Z2070 112),Z3760,Z5994⟩,⟨⟨(R u32 Z1216 32),(R (R Z7425 u77 77) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2672,(R Z4098 u107 107),Z6731⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6950 u70 70) u82 82),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1572,(R (R Z7663 u85 85) u101 101),Z1572,Z1572⟩,(R (R Z3234 u59 59) u61 61),(R Z4490 u107 107)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7091 u82 82),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1857,Z3505,Z4923⟩,⟨⟨Z999,(R Z7302 u77 77),Z999,Z999⟩,(R u48 Z2248 48),Z3854,(R Z6122 u85 85)⟩,⟨⟨(R u57 (R u25 Z1261 25) 57),(R Z7475 u77 77),(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,Z2771,Z4182,(R (R Z6761 u58 58) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6809,Z35,Z35⟩,⟨(R Z1412 u89 89),(R Z7526 u82 82),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R Z2839 u115 115),Z4270⟩,⟨⟨Z326,(R Z6992 u70 70),Z326,Z326⟩,⟨(R u32 Z1639 32),(R (R (R Z7766 u58 58) u59 59) u122 122),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3325,(R Z4598 u107 107)⟩,⟨⟨Z695,(R Z7146 u101 101),Z695,Z695⟩,(R (R (R Z1975 u70 70) u101 101) u110 110),Z3620,Z5065⟩,⟨⟨Z1105,(R Z7339 u85 85),Z1105,Z1105⟩,(R u48 Z2458 48),Z3886,(R Z6386 u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6853 u58 58) u122 122),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1452 96),(R (R (R Z7561 u58 58) u82 82) u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2890,Z4354⟩,⟨⟨Z377,(R (R (R Z7031 u58 58) u70 70) u122 122),Z377,Z377⟩,⟨(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z7809 u58 58) u101 101) u122 122),(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z1737 u33 33) u42 42) u50 50)⟩,Z3395,Z4718⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7185 u58 58) u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2035 48),Z3665,Z5412⟩,⟨⟨Z1193,(R (R Z7389 u58 58) u122 122),Z1193,Z1193⟩,(R u113 Z2554 113),Z4042,(R Z6665 u59 59)⟩⟩,⟨⟨⟨Z185,(R (R Z6918 u70 70) u82 82),Z185,Z185⟩,⟨(R u32 Z1534 32),(R (R Z7627 u58 58) u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z3104 u122 122),Z4426⟩,⟨⟨(R u106 Z501 106),(R Z7060 u101 101),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1820,Z3463,Z4799⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7251,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u112 Z2076 112),Z3794,(R Z6030 u70 70)⟩,⟨⟨(R u96 Z1229 96),(R (R (R (R Z7431 u58 58) u77 77) u85 85) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2677 u115 115),Z4122,Z6739⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6955 u70 70) u82 82),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1578 32),(R Z7678 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u125 Z3252 125),Z4514⟩,⟨⟨Z565,(R Z7099 u101 101),Z565,Z565⟩,Z1866,Z3517,Z4929⟩,⟨⟨Z1015,(R (R Z7308 u82 82) u85 85),Z1015,Z1015⟩,(R u48 Z2261 48),Z3861,Z6153⟩,⟨⟨(R u25 Z1312 25),(R (R (R Z7483 u58 58) u77 77) u122 122),(R u25 Z1312 25),(R u25 Z1312 25)⟩,Z2781,Z4198,Z6770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6815 u58 58) u122 122),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1420 32),(R Z7533 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2864,(R Z4290 u107 107)⟩,⟨⟨Z334,(R (R Z6999 u59 59) u70 70),Z334,Z334⟩,⟨(R u96 Z1645 96),(R (R Z7784 u58 58) u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3333,Z4618⟩,⟨⟨Z724,Z7159,Z724,Z724⟩,Z1993,Z3639,Z5072⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z7357,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,(R u48 Z2469 48),Z3986,Z6433⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6869,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1466,(R (R (R Z7575 u58 58) u85 85) u122 122),Z1466,Z1466⟩,(R (R (R Z3046 u107 107) u115 115) u121 121),Z4370⟩,⟨⟨Z389,Z7043,Z389,Z389⟩,⟨Z1765,Z7833,Z1765,Z1765⟩,Z3417,Z4734⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7203 u82 82) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2047 48),Z3680,(R Z5681 u107 107)⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7399 u77 77) u82 82) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2646,Z4058,(R (R (R Z6704 u58 58) u59 59) u122 122)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6930 u59 59) u70 70),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1548 96),(R Z7647 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u125 (R u109 Z3147 109) 125),(R Z4446 u107 107)⟩,⟨⟨Z518,(R (R Z7065 u58 58) u122 122),Z518,Z518⟩,Z1834,Z3489,Z4904⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z7262 u58 58) u122 122),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u106 (R u105 Z2171 105) 106),Z3821,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R u96 Z1238 96),(R Z7449 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u125 (R u113 Z2718 113) 125),Z4138,Z6744⟩⟩,⟨⟨⟨Z262,(R Z6961 u70 70),Z262,Z262⟩,⟨(R u32 Z1582 32),(R (R Z7683 u59 59) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 (R u32 Z3283 32) 48),Z4538⟩,⟨⟨Z590,(R (R Z7110 u85 85) u101 101),Z590,Z590⟩,(R (R Z1894 u33 33) u53 53),Z3524,Z4936⟩,⟨⟨(R Z1037 u82 82),(R Z7314 u82 82),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u112 Z2285 112),Z3866,(R (R Z6222 u58 58) u122 122)⟩,⟨⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z7495 u82 82),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,Z2787,Z4214,(R Z6777 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6797 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u25 Z1372 25),(R (R Z7503 u82 82) u85 85),(R u25 Z1372 25),(R u25 Z1372 25)⟩,(R (R Z2810 u51 51) u53 53),Z4242⟩,⟨⟨Z272,(R (R Z6972 u70 70) u85 85),Z272,Z272⟩,⟨(R u96 Z1604 96),(R (R (R Z7745 u58 58) u101 101) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 (R u96 Z3310 96) 112),Z4558⟩,⟨⟨Z616,Z7133,Z616,Z616⟩,Z1931,Z3595,Z4994⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z7322,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u48 Z2364 48),Z3878,(R Z6330 u77 77)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6840 u101 101),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1432 32),(R Z7552 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2872,Z4314⟩,⟨⟨(R Z347 u67 67),(R (R Z7011 u70 70) u101 101),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1652 96),(R (R Z7791 u58 58) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3375,Z4646⟩,⟨⟨Z749,(R Z7165 u59 59),Z749,Z749⟩,Z2022,Z3651,Z5107⟩,⟨⟨Z1154,Z7364,Z1154,Z1154⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z4006,(R Z6570 u101 101)⟩⟩,⟨⟨⟨Z159,(R (R (R Z6881 u58 58) u59 59) u122 122),Z159,Z159⟩,⟨Z1519,(R Z7603 u59 59),Z1519,Z1519⟩,(R Z3078 u58 58),Z4390⟩,⟨⟨Z459,(R Z7051 u59 59),Z459,Z459⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z7844 u59 59),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3439,Z4743⟩,⟨⟨Z895,(R Z7225 u59 59),Z895,Z895⟩,(R u112 Z2064 112),Z3756,(R Z5974 u82 82)⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7420 u58 58) u77 77) u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2667,Z4078,(R Z6726 u70 70)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6946 u70 70) u82 82),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1560 96),(R Z7655 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u125 Z3193 125),Z4474⟩,⟨⟨Z530,(R Z7082 u82 82),Z530,Z530⟩,Z1852,Z3498,(R Z4915 u107 107)⟩,⟨⟨Z991,(R (R Z7287 u58 58) u122 122),Z991,Z991⟩,(R Z2214 u59 59),Z3829,(R (R Z6070 u70 70) u101 101)⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7458 u58 58) u77 77) u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2754,Z4158,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6803 u58 58) u82 82) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1407 u89 89),(R (R (R Z7510 u59 59) u82 82) u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R Z2834 u115 115),Z4258⟩,⟨⟨Z310,(R (R Z6978 u70 70) u85 85),Z310,Z310⟩,⟨(R u96 Z1608 96),(R Z7761 u59 59),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3322,Z4582⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z7141,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R (R Z1971 u101 101) u110 110),Z3617,Z5059⟩,⟨⟨Z1100,Z7328,Z1100,Z1100⟩,(R u48 Z2409 48),Z3883,(R Z6365 u82 82)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6850,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1446 96),(R Z7557 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2882,Z4334⟩,⟨⟨(R Z352 u67 67),(R Z7027 u70 70),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1712,(R (R (R Z7805 u58 58) u101 101) u122 122),Z1712,Z1712⟩,Z3392,(R Z4690 u107 107)⟩,⟨⟨(R Z775 u111 111),Z7175,(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z2029 u101 101) u111 111),Z3660,Z5250⟩,⟨⟨Z1164,(R (R (R Z7374 u58 58) u101 101) u122 122),Z1164,Z1164⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u121 121),(R Z4026 u107 107),(R Z6614 u101 101)⟩⟩,⟨⟨⟨Z178,(R (R (R Z6898 u58 58) u70 70) u122 122),Z178,Z178⟩,⟨(R u32 Z1523 32),(R Z7621 u59 59),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z3100 u122 122),Z4414⟩,⟨⟨(R (R Z483 u9 9) u42 42),(R Z7056 u85 85),(R (R Z483 u9 9) u42 42),(R (R Z483 u9 9) u42 42)⟩,(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),Z3455,Z4760⟩,⟨⟨Z936,(R Z7234 u85 85),Z936,Z936⟩,(R u112 Z2071 112),Z3761,Z6005⟩,⟨⟨(R u32 Z1218 32),(R (R Z7428 u77 77) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2674,Z4106,Z6732⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z6951 u70 70) u82 82) u101 101),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1575 32),(R (R (R (R Z7664 u58 58) u85 85) u101 101) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z3236 u59 59),Z4498⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R Z7092 u58 58) u82 82) u122 122),(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R Z560 u67 67) u73 73) u107 107)⟩,Z1860,Z3506,Z4924⟩,⟨⟨Z1005,(R (R (R Z7304 u58 58) u77 77) u122 122),Z1005,Z1005⟩,(R u48 Z2249 48),Z3858,Z6134⟩,⟨⟨(R u57 (R u25 Z1267 25) 57),(R (R (R Z7476 u58 58) u77 77) u122 122),(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,Z2774,Z4186,(R Z6765 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6810 u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1413,(R (R (R Z7528 u58 58) u82 82) u122 122),Z1413,Z1413⟩,Z2840,Z4274⟩,⟨⟨Z328,(R (R Z6993 u70 70) u101 101),Z328,Z328⟩,⟨(R u32 Z1642 32),(R Z7770 u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3326,Z4606⟩,⟨⟨(R (R Z718 u70 70) u77 77),(R Z7147 u101 101),(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,Z1977,Z3632,(R Z5067 u107 107)⟩,⟨⟨Z1114,(R (R (R Z7340 u58 58) u85 85) u122 122),Z1114,Z1114⟩,(R u48 Z2460 48),Z3974,(R (R (R Z6390 u58 58) u82 82) u122 122)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6854 u59 59),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1456 96),(R (R Z7562 u59 59) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2891,Z4358⟩,⟨⟨Z378,(R (R (R (R Z7034 u58 58) u59 59) u70 70) u122 122),Z378,Z378⟩,⟨(R u106 Z1749 106),(R (R (R Z7812 u58 58) u101 101) u122 122),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z3397,Z4726⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7186 u59 59),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2038 48),Z3666,Z5413⟩,⟨⟨(R Z1195 u85 85),(R (R Z7392 u58 58) u122 122),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R (R Z2574 u82 82) u122 122),Z4046,(R (R Z6678 u58 58) u122 122)⟩⟩,⟨⟨⟨Z187,(R Z6922 u70 70),Z187,Z187⟩,⟨(R u32 Z1535 32),(R Z7628 u59 59),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u125 (R u109 Z3134 109) 125),Z4430⟩,⟨⟨(R Z506 u73 73),Z7062,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1821,Z3465,Z4805⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7255 u59 59),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2079,Z3800,(R Z6034 u70 70)⟩,⟨⟨(R u96 Z1232 96),(R Z7444 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2678 u115 115),Z4126,(R Z6740 u101 101)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z6956 u58 58) u70 70) u82 82) u122 122),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1579 32),(R (R (R Z7679 u58 58) u85 85) u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z3262 u111 111),Z4518⟩,⟨⟨Z573,Z7101,Z573,Z573⟩,Z1867,Z3519,(R Z4931 u107 107)⟩,⟨⟨Z1025,(R Z7310 u82 82),Z1025,Z1025⟩,(R u112 (R u106 Z2279 106) 112),Z3862,(R (R Z6158 u58 58) u122 122)⟩,⟨⟨(R u25 Z1315 25),(R (R (R (R Z7486 u58 58) u59 59) u77 77) u122 122),(R u25 Z1315 25),(R u25 Z1315 25)⟩,Z2782,Z4202,(R Z6771 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6816 u59 59),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1424 32),(R Z7534 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2865,Z4298⟩,⟨⟨Z335,(R (R Z7001 u70 70) u101 101),Z335,Z335⟩,⟨(R u96 Z1646 96),(R Z7785 u59 59),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3335,(R Z4626 u107 107)⟩,⟨⟨Z735,(R (R Z7160 u58 58) u122 122),Z735,Z735⟩,Z1996,Z3641,Z5084⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z7358,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,(R u48 Z2471 48),Z3990,(R (R Z6462 u85 85) u101 101)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6870,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u25 Z1477 25),Z7591,(R u25 Z1477 25),(R u25 Z1477 25)⟩,(R (R (R Z3049 u107 107) u115 115) u121 121),Z4374⟩,⟨⟨Z398,(R Z7045 u101 101),Z398,Z398⟩,⟨Z1770,(R (R Z7834 u58 58) u122 122),Z1770,Z1770⟩,Z3418,Z4736⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7205 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2048 48),Z3683,Z5757⟩,⟨⟨(R Z1200 u85 85),(R (R Z7402 u77 77) u82 82),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2647,Z4062,(R (R Z6717 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z6932 u70 70) u77 77) u82 82),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1556 96),(R Z7648 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u125 (R Z3153 u121 121) 125),Z4454⟩,⟨⟨Z519,(R Z7066 u59 59),Z519,Z519⟩,Z1843,Z3491,Z4906⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R (R Z7269 u58 58) u101 101) u122 122),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u106 Z2177 106),Z3823,(R (R Z6048 u70 70) u82 82)⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7450 u58 58) u77 77) u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2734,Z4142,(R (R Z6745 u58 58) u122 122)⟩⟩,⟨⟨⟨Z263,(R (R Z6963 u70 70) u101 101),Z263,Z263⟩,⟨(R u96 Z1599 96),(R (R (R (R Z7685 u58 58) u59 59) u85 85) u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 (R u32 Z3284 32) 48),Z4542⟩,⟨⟨Z591,(R Z7113 u85 85),Z591,Z591⟩,(R (R (R Z1896 u33 33) u45 45) u53 53),Z3525,Z4948⟩,⟨⟨(R Z1038 u82 82),(R Z7315 u82 82),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u112 Z2286 112),Z3868,(R (R Z6282 u58 58) u122 122)⟩,⟨⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R Z7497 u82 82),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,Z2795,Z4218,(R Z6787 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6798 u82 82) u101 101),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u25 Z1374 25),(R (R (R Z7504 u82 82) u85 85) u101 101),(R u25 Z1374 25),(R u25 Z1374 25)⟩,Z2821,Z4246⟩,⟨⟨Z300,(R (R Z6973 u70 70) u85 85),Z300,Z300⟩,⟨(R u96 Z1605 96),(R (R Z7746 u59 59) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3317,(R Z4566 u107 107)⟩,⟨⟨Z617,(R (R Z7134 u58 58) u122 122),Z617,Z617⟩,Z1934,Z3613,(R Z5030 u107 107)⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z7323,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u48 Z2406 48),Z3880,(R Z6349 u82 82)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1440 96),(R Z7553 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2873,Z4322⟩,⟨⟨(R Z348 u67 67),(R (R (R (R Z7013 u58 58) u70 70) u101 101) u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1653 96),(R Z7792 u59 59),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3376,(R Z4678 u107 107)⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R Z7167 u58 58) u122 122),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,(R (R Z2024 u101 101) u111 111),Z3654,Z5146⟩,⟨⟨Z1160,(R (R Z7367 u58 58) u122 122),Z1160,Z1160⟩,(R u113 Z2507 113),Z4010,Z6578⟩⟩,⟨⟨⟨Z160,(R (R Z6893 u70 70) u101 101),Z160,Z160⟩,⟨(R u32 Z1520 32),(R (R (R Z7609 u58 58) u101 101) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3086,(R Z4398 u107 107)⟩,⟨⟨Z471,(R Z7053 u77 77),Z471,Z471⟩,⟨(R (R (R Z1812 u97 97) u107 107) u115 115),(R (R (R Z7849 u58 58) u59 59) u122 122),(R (R (R Z1812 u97 97) u107 107) u115 115),(R (R (R Z1812 u97 97) u107 107) u115 115)⟩,Z3446,(R Z4745 u107 107)⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z7228 u85 85),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u112 Z2065 112),Z3758,Z5977⟩,⟨⟨(R u32 Z1212 32),(R (R Z7421 u59 59) u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2669,Z4082,(R (R (R Z6728 u58 58) u70 70) u122 122)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6947 u70 70) u82 82) u85 85),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1561 96),(R (R (R Z7657 u58 58) u85 85) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z3210 u110 110) u122 122),Z4478⟩,⟨⟨Z531,(R (R Z7083 u82 82) u85 85),Z531,Z531⟩,Z1853,Z3500,Z4921⟩,⟨⟨Z992,(R Z7288 u59 59),Z992,Z992⟩,Z2242,Z3830,(R (R (R Z6090 u58 58) u70 70) u122 122)⟩,⟨⟨(R u25 Z1255 25),(R (R (R (R Z7465 u58 58) u77 77) u101 101) u122 122),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R (R Z2757 u50 50) u53 53),(R Z4166 u107 107),(R Z6756 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6804 u59 59) u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1408 u89 89),(R Z7522 u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R Z2835 u115 115),Z4262⟩,⟨⟨Z320,(R (R (R (R Z6979 u58 58) u70 70) u85 85) u122 122),Z320,Z320⟩,⟨(R u32 Z1630 32),(R (R Z7763 u58 58) u122 122),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3323,Z4586⟩,⟨⟨Z676,(R (R Z7142 u58 58) u122 122),Z676,Z676⟩,(R (R (R Z1972 u70 70) u101 101) u110 110),Z3618,Z5063⟩,⟨⟨Z1101,(R (R Z7329 u58 58) u122 122),Z1101,Z1101⟩,(R u48 Z2411 48),Z3884,(R (R Z6370 u82 82) u101 101)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6851,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1450 96),(R (R (R Z7558 u58 58) u82 82) u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2885,Z4338⟩,⟨⟨Z353,(R (R (R Z7028 u58 58) u70 70) u122 122),Z353,Z353⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z7806 u59 59) u101 101),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3393,Z4710⟩,⟨⟨Z777,(R Z7176 u85 85),Z777,Z777⟩,Z2030,Z3661,Z5277⟩,⟨⟨Z1167,(R Z7386 u59 59),Z1167,Z1167⟩,(R u113 Z2549 113),Z4034,(R (R (R Z6618 u58 58) u101 101) u122 122)⟩⟩,⟨⟨⟨Z180,(R Z6907 u70 70),Z180,Z180⟩,⟨(R u32 Z1532 32),(R (R Z7624 u58 58) u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z3101 u122 122),Z4418⟩,⟨⟨(R (R Z484 u9 9) u42 42),Z7058,(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),Z3456,Z4769⟩,⟨⟨Z941,(R (R (R Z7235 u58 58) u85 85) u122 122),Z941,Z941⟩,(R u112 Z2073 112),Z3763,(R (R Z6018 u58 58) u122 122)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7429 u77 77) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2675 u115 115),Z4110,Z6735⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6953 u70 70) u82 82),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1576 32),(R (R (R Z7675 u58 58) u85 85) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u125 Z3248 125),Z4502⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),(R (R Z7093 u59 59) u82 82),(R (R (R Z562 u67 67) u73 73) u107 107),(R (R (R Z562 u67 67) u73 73) u107 107)⟩,Z1863,Z3510,Z4926⟩,⟨⟨Z1010,(R (R Z7305 u59 59) u77 77),Z1010,Z1010⟩,(R u48 Z2259 48),Z3859,(R Z6138 u101 101)⟩,⟨⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R Z7479 u77 77),(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,Z2775,Z4190,Z6766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6812,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1418 32),(R (R Z7529 u59 59) u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2841,Z4278⟩,⟨⟨Z329,(R Z6997 u70 70),Z329,Z329⟩,⟨(R u96 Z1643 96),(R Z7771 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3327,Z4610⟩,⟨⟨(R (R (R Z719 u70 70) u77 77) u110 110),(R (R (R Z7149 u58 58) u101 101) u122 122),(R (R (R Z719 u70 70) u77 77) u110 110),(R (R (R Z719 u70 70) u77 77) u110 110)⟩,Z1989,Z3633,Z5069⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z7341 u59 59) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u48 Z2461 48),Z3978,(R Z6402 u85 85)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6857 u101 101),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7564 u58 58) u59 59) u82 82) u122 122),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2892,Z4362⟩,⟨⟨Z385,Z7037,Z385,Z385⟩,⟨(R u106 Z1753 106),(R (R Z7813 u59 59) u101 101),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z3399,Z4730⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7199 u58 58) u77 77) u122 122),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2039 48),Z3668,Z5422⟩,⟨⟨(R Z1196 u85 85),(R Z7393 u59 59),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2628,Z4050,(R (R Z6690 u58 58) u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6927 u70 70),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1546 96),(R (R (R Z7630 u58 58) u59 59) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u125 (R u109 Z3141 109) 125),Z4434⟩,⟨⟨Z512,Z7063,Z512,Z512⟩,Z1822,Z3467,Z4817⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7257 u101 101),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u106 (R u105 Z2164 105) 106),Z3813,(R Z6038 u70 70)⟩,⟨⟨(R u96 Z1235 96),(R Z7447 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2708 113),Z4130,Z6742⟩⟩,⟨⟨⟨(R (R (R (R Z244 u70 70) u77 77) u85 85) u101 101),(R (R (R Z6957 u59 59) u70 70) u82 82),(R (R (R (R Z244 u70 70) u77 77) u85 85) u101 101),(R (R (R (R Z244 u70 70) u77 77) u85 85) u101 101)⟩,⟨(R u32 Z1580 32),(R (R Z7680 u59 59) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 (R u32 Z3274 32) 48),Z4522⟩,⟨⟨Z574,Z7102,Z574,Z574⟩,Z1868,Z3521,Z4933⟩,⟨⟨Z1034,(R Z7311 u82 82),Z1034,Z1034⟩,(R u112 (R u106 Z2280 106) 112),Z3863,(R Z6178 u82 82)⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7489 u82 82) u85 85),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2783,Z4206,Z6773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6820 u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1426 32),(R (R (R Z7536 u58 58) u82 82) u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2866,Z4302⟩,⟨⟨Z336,(R Z7004 u70 70),Z336,Z336⟩,⟨(R u96 Z1648 96),Z7787,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3339,Z4634⟩,⟨⟨Z745,(R Z7161 u59 59),Z745,Z745⟩,Z2001,Z3642,Z5091⟩,⟨⟨Z1148,(R (R Z7359 u58 58) u122 122),Z1148,Z1148⟩,(R u112 Z2481 112),Z3994,(R (R (R Z6481 u58 58) u85 85) u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6871 u58 58) u122 122),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u25 Z1483 25),(R (R Z7594 u58 58) u122 122),(R u25 Z1483 25),(R u25 Z1483 25)⟩,(R (R (R Z3051 u107 107) u115 115) u121 121),Z4378⟩,⟨⟨(R Z400 u70 70),Z7047,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1772,(R Z7835 u59 59),Z1772,Z1772⟩,Z3432,Z4737⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7209 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2050 48),Z3684,Z5759⟩,⟨⟨Z1201,(R (R Z7406 u77 77) u82 82),Z1201,Z1201⟩,Z2648,Z4066,(R Z6718 u70 70)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6934 u70 70) u77 77) u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1557 96),(R (R (R Z7649 u58 58) u85 85) u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z3180 u58 58) u61 61),Z4458⟩,⟨⟨Z520,(R (R Z7070 u77 77) u85 85),Z520,Z520⟩,Z1846,Z3493,Z4911⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7270 u59 59) u101 101),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3826,(R Z6050 u70 70)⟩,⟨⟨(R u96 Z1242 96),(R Z7455 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2748,Z4146,(R Z6746 u59 59)⟩⟩,⟨⟨⟨Z267,(R Z6965 u70 70),Z267,Z267⟩,⟨(R u96 Z1600 96),(R Z7733 u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 (R u96 Z3300 96) 112),Z4546⟩,⟨⟨Z593,(R Z7114 u85 85),Z593,Z593⟩,(R (R (R Z1897 u33 33) u45 45) u53 53),Z3559,Z4957⟩,⟨⟨(R Z1039 u82 82),(R Z7316 u82 82),(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u112 Z2287 112),Z3874,(R (R Z6293 u77 77) u82 82)⟩,⟨⟨(R (R Z1359 u82 82) u122 122),(R (R (R Z7498 u58 58) u82 82) u122 122),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,Z2796,Z4222,(R Z6793 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z6800 u82 82),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1396,(R (R Z7506 u82 82) u85 85),Z1396,Z1396⟩,Z2822,Z4250⟩,⟨⟨Z308,(R (R (R Z6974 u70 70) u85 85) u101 101),Z308,Z308⟩,⟨(R u96 Z1606 96),(R (R Z7756 u58 58) u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3319,Z4574⟩,⟨⟨Z621,(R Z7135 u59 59),Z621,Z621⟩,Z1943,Z3614,Z5057⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7324 u101 101),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u48 Z2407 48),Z3881,(R Z6350 u82 82)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6845 u58 58) u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1444 96),(R (R (R Z7554 u58 58) u82 82) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2876,Z4326⟩,⟨⟨(R Z349 u67 67),(R (R (R Z7024 u58 58) u70 70) u122 122),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1655 96),(R (R (R Z7794 u58 58) u59 59) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3384,(R Z4682 u107 107)⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z7168 u59 59),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,(R (R Z2025 u101 101) u111 111),Z3656,Z5213⟩,⟨⟨Z1161,(R Z7368 u59 59),Z1161,Z1161⟩,(R u113 Z2510 113),Z4014,Z6582⟩⟩,⟨⟨⟨Z161,(R Z6896 u70 70),Z161,Z161⟩,⟨(R u32 Z1521 32),Z7619,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z3087,Z4406⟩,⟨⟨Z473,(R Z7054 u82 82),Z473,Z473⟩,(R (R (R Z1813 u67 67) u97 97) u107 107),Z3451,Z4751⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z7229 u85 85),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u112 Z2067 112),Z3759,(R Z5982 u85 85)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7424 u77 77) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2671,Z4090,(R (R Z6729 u59 59) u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6949 u70 70) u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1570,(R (R Z7662 u85 85) u101 101),Z1570,Z1570⟩,(R (R Z3232 u59 59) u61 61),Z4482⟩,⟨⟨Z544,(R Z7089 u82 82),Z544,Z544⟩,Z1854,Z3501,Z4922⟩,⟨⟨Z993,(R Z7301 u77 77),Z993,Z993⟩,(R u48 Z2247 48),Z3831,(R Z6110 u77 77)⟩,⟨⟨(R u57 (R u25 Z1258 25) 57),(R Z7474 u77 77),(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,(R (R Z2759 u50 50) u53 53),Z4178,Z6758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z6808,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R Z1410 u89 89),(R Z7525 u82 82),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R Z2836 u115 115),Z4266⟩,⟨⟨Z323,(R (R (R Z6980 u59 59) u70 70) u85 85),Z323,Z323⟩,⟨(R u32 Z1637 32),(R Z7764 u59 59),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z3324,Z4590⟩,⟨⟨Z694,(R Z7143 u59 59),Z694,Z694⟩,(R (R (R Z1974 u70 70) u101 101) u110 110),Z3619,Z5064⟩,⟨⟨Z1102,(R Z7330 u59 59),Z1102,Z1102⟩,(R u48 Z2456 48),Z3885,(R Z6378 u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1451 96),(R (R Z7559 u59 59) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2887,(R Z4346 u107 107)⟩,⟨⟨Z354,(R (R Z7029 u59 59) u70 70),Z354,Z354⟩,⟨(R (R (R Z1736 u33 33) u42 42) u50 50),(R Z7808 u101 101),(R (R (R Z1736 u33 33) u42 42) u50 50),(R (R (R Z1736 u33 33) u42 42) u50 50)⟩,Z3394,Z4714⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7179,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2032 48),Z3663,(R Z5286 u107 107)⟩,⟨⟨Z1184,Z7388,Z1184,Z1184⟩,(R u113 Z2551 113),Z4038,(R (R Z6662 u58 58) u122 122)⟩⟩,⟨⟨⟨Z184,(R (R (R Z6914 u58 58) u70 70) u122 122),Z184,Z184⟩,⟨(R u32 Z1533 32),(R Z7625 u59 59),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z3103,Z4422⟩,⟨⟨(R u106 Z498 106),Z7059,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1818,Z3460,Z4775⟩,⟨⟨Z953,(R (R Z7236 u59 59) u85 85),Z953,Z953⟩,(R u112 Z2074 112),Z3793,(R Z6029 u70 70)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7430 u77 77) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2676 u115 115),Z4118,Z6738⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6954 u70 70) u82 82),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1577 32),(R (R Z7676 u59 59) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u125 Z3250 125),Z4510⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u107 107),Z7098,(R (R (R Z564 u67 67) u73 73) u107 107),(R (R (R Z564 u67 67) u73 73) u107 107)⟩,Z1865,Z3515,Z4928⟩,⟨⟨Z1014,(R Z7307 u82 82),Z1014,Z1014⟩,(R u48 Z2260 48),Z3860,Z6150⟩,⟨⟨(R u25 Z1309 25),(R (R (R Z7480 u58 58) u77 77) u122 122),(R u25 Z1309 25),(R u25 Z1309 25)⟩,Z2780,Z4194,Z6769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1419 32),(R (R Z7531 u82 82) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2862,Z4282⟩,⟨⟨Z330,(R (R (R Z6998 u58 58) u70 70) u122 122),Z330,Z330⟩,⟨(R u96 Z1644 96),(R (R (R Z7773 u58 58) u101 101) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3328,Z4614⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u110 110),Z7158,(R (R (R Z721 u70 70) u77 77) u110 110),(R (R (R Z721 u70 70) u77 77) u110 110)⟩,Z1990,Z3635,Z5070⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7353,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u48 Z2467 48),Z3982,Z6425⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6860 u58 58) u101 101) u122 122),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1458 96),(R (R Z7570 u85 85) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z3032,Z4366⟩,⟨⟨Z386,(R Z7041 u85 85),Z386,Z386⟩,⟨(R Z1761 u97 97),(R (R (R (R Z7815 u58 58) u59 59) u101 101) u122 122),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z3415,Z4733⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7202 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2045 48),Z3670,Z5464⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7395 u58 58) u59 59) u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2645,Z4054,(R (R (R Z6702 u58 58) u59 59) u122 122)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R Z6929 u58 58) u70 70) u122 122),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1547 96),(R (R Z7644 u85 85) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u125 (R u109 Z3145 109) 125),Z4438⟩,⟨⟨Z517,Z7064,Z517,Z517⟩,Z1828,Z3488,Z4868⟩,⟨⟨Z967,Z7259,Z967,Z967⟩,(R u106 (R u105 Z2166 105) 106),Z3820,(R (R Z6042 u70 70) u77 77)⟩,⟨⟨(R u96 Z1236 96),(R Z7448 u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u125 (R u113 Z2712 113) 125),Z4134,Z6743⟩⟩,⟨⟨⟨Z261,(R (R Z6959 u70 70) u85 85),Z261,Z261⟩,⟨(R u32 Z1581 32),(R (R (R Z7682 u58 58) u85 85) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 (R u32 Z3280 32) 48),(R Z4530 u107 107)⟩,⟨⟨Z588,Z7103,Z588,Z588⟩,Z1870,Z3522,Z4935⟩,⟨⟨(R Z1036 u82 82),(R (R Z7312 u82 82) u101 101),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u112 (R u106 Z2281 106) 112),Z3864,Z6197⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z7491 u82 82),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,Z2785,Z4210,Z6775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6823 u85 85),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1430 32),(R (R Z7537 u59 59) u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2867,Z4306⟩,⟨⟨Z340,(R Z7005 u70 70),Z340,Z340⟩,⟨(R u96 Z1649 96),(R (R Z7788 u58 58) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3351,Z4638⟩,⟨⟨Z747,Z7163,Z747,Z747⟩,Z2002,Z3644,Z5100⟩,⟨⟨Z1149,(R Z7360 u59 59),Z1149,Z1149⟩,(R u112 Z2483 112),Z3998,(R (R (R Z6482 u58 58) u85 85) u122 122)⟩⟩,⟨⟨⟨Z141,(R Z6872 u59 59),Z141,Z141⟩,⟨(R Z1490 u61 61),(R Z7595 u59 59),(R Z1490 u61 61),(R Z1490 u61 61)⟩,(R (R Z3075 u58 58) u59 59),Z4382⟩,⟨⟨(R Z403 u70 70),Z7048,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7838 u59 59),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3434,Z4740⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7212 u58 58) u82 82) u122 122),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u112 Z2058 112),Z3716,(R Z5954 u70 70)⟩,⟨⟨(R u32 Z1206 32),(R (R Z7407 u77 77) u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2651 u50 50) u51 51),Z4070,(R Z6721 u70 70)⟩⟩,⟨⟨⟨Z194,(R (R (R Z6938 u70 70) u77 77) u101 101),Z194,Z194⟩,⟨(R u96 Z1558 96),(R (R Z7650 u59 59) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z3181 u58 58) u61 61),Z4466⟩,⟨⟨Z522,(R Z7077 u77 77),Z522,Z522⟩,Z1847,Z3495,Z4912⟩,⟨⟨Z989,(R (R Z7280 u58 58) u122 122),Z989,Z989⟩,(R (R Z2212 u41 41) u59 59),Z3827,(R (R Z6054 u70 70) u85 85)⟩,⟨⟨(R u96 Z1244 96),(R Z7456 u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2749,Z4150,(R Z6750 u82 82)⟩⟩,⟨⟨⟨Z268,(R Z6966 u70 70),Z268,Z268⟩,⟨(R u96 Z1601 96),(R (R Z7738 u58 58) u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 (R u96 Z3306 96) 112),Z4550⟩,⟨⟨Z601,(R (R (R Z7115 u58 58) u85 85) u122 122),Z601,Z601⟩,Z1924,Z3560,Z4971⟩,⟨⟨(R Z1041 u82 82),(R (R (R Z7317 u58 58) u82 82) u122 122),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u48 Z2362 48),Z3875,(R (R Z6302 u77 77) u85 85)⟩,⟨⟨Z1360,(R (R Z7499 u59 59) u82 82),Z1360,Z1360⟩,Z2797,(R Z4230 u107 107),(R (R Z6794 u82 82) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17310 ok17310)
