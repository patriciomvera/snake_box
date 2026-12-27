import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24017 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 9150422815860589019164) (lf 1597573) (lf 1597573)) (node (lf 4094124061) (lf 1157552660871446598) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 7748542319452104507412) (lf 121510733439131) (lf 121510733439131)) (lf 3187075)) (node (node (lf 46732801187861) (lf 7822230229749414133804) (lf 46732801187861) (lf 46732801187861)) (node (lf 112713432342661) (lf 3355787272) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 9002956948562189631514) (lf 2105567) (lf 2105567)) (lf 3440961)) (node (node (lf 10551960982613844549646) (lf 9372062984415078187066) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 61028197556295) (lf 76969169731596) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773255855) (lf 909834881834975274) (lf 140203773255855) (lf 140203773255855)) (lf 3449251)) (node (node (lf 16174686381) (lf 9396297740) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319253) (lf 1098956382188945422) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445145505848) (lf 16375513138) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043483061248158040088))) (node (node (node (lf 40134926016521) (lf 6862963501421172195358) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228341807) (lf 17248993398) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 9224470996535902896148) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461)) (node (node (lf 14429905049) (lf 9298140892434703007788) (lf 14429905049) (lf 14429905049)) (node (lf 963883583378350274) (lf 137447141163016) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990891) (lf 115454224187428) (lf 1990891) (lf 1990891)) (lf 3293515)) (node (node (lf 160531650773029) (lf 9372062995410194464846) (lf 160531650773029) (lf 160531650773029)) (node (lf 8781650092566125297862) (lf 108861046964236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846348531) (lf 1107996566926999594) (lf 16846348531) (lf 16846348531)) (lf 3359103)) (node (node (lf 103366442524820) (lf 891794098737430548) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311441748167) (lf 130851414065166) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 9224317900536851087428) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 8855274908481676066840))) (node (node (node (lf 918828892453707908) (lf 8855274911780210950174) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516157) (lf 1125976880843948040) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 891797393312661530) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 50031738724379) (lf 9298113875234985246772) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035269) (lf 14093533192) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 1126007667169984548) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)) (node (node (lf 1342130966965354539) (lf 9372081032898448162936) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027432081) (lf 9003056020057410568204) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 1126030756914511914) (lf 136905641074869) (lf 136905641074869)) (lf 7379382255796850196496)) (node (node (lf 8120639541) (lf 141297579343898) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9224065672569438814228) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084797) (lf 130855172161606) (lf 68727732084797) (lf 68727732084797)) (lf 7600770212876601507868))) (node (node (node (lf 26939175854089) (lf 9371765736944066543656) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515681) (lf 84665750994952) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1125984577425653786) (lf 14967038159) (lf 14967038159)) (lf 3326251)) (node (node (lf 103914386186389) (lf 9371846811632964010042) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053955576194228418) (lf 8781289767206029213708) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16846282987) (lf 15972810788) (lf 16846282987) (lf 16846282987)) (lf 3260783)) (node (node (lf 11879702671) (lf 141300398063624) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 693632410356760590) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 1126008766681628722) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 9371765723749927010320)) (node (node (lf 34638576115755) (lf 108862456250410) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 1125981278890704916) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 127557442535506) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9371720694350722990108)))) (node (node (node (node (lf 13221666949) (lf 8043681221830785957916) (lf 13221666949) (lf 13221666949)) (node (lf 4094009373) (lf 1157555959406379078) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 9224281845351552991252) (lf 138003676356819) (lf 138003676356819)) (lf 3449251)) (node (node (lf 117108257235077) (lf 7600896322462261133356) (lf 117108257235077) (lf 117108257235077)) (node (lf 125907840311429) (lf 344072) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105565) (lf 9076843004048964386842) (lf 2105565) (lf 2105565)) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 9150666034429723279432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912858300615) (lf 882782497342373900) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788145326) (lf 1126007667169984554) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3187075)) (node (node (lf 1378133375436881971) (lf 725164211931660302) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134705007206597) (lf 107761669537806) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238745) (lf 1126030756914511922) (lf 136905641238745) (lf 136905641238745)) (lf 8043492068447412797464))) (node (node (node (lf 24740957921293) (lf 6862999530218191224862) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341879) (lf 1126035157578367094) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 882790193923653658) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 14362787992) (lf 7600896323561772761134) (lf 14362787992) (lf 14362787992)) (node (lf 1646665) (lf 1098986069003108360) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 135247849406500) (lf 16443580645) (lf 16443580645)) (lf 3195219)) (node (node (lf 12215238824) (lf 9372026969911710318676) (lf 12215238824) (lf 12215238824)) (node (lf 5436465229) (lf 9224263826554996965388) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 1098993765584617514) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 134153036538004) (lf 1157552657516003348) (lf 134153036538004) (lf 134153036538004)) (node (lf 16577667287) (lf 9003083042754686468110) (lf 16577667287) (lf 16577667287)) (node (lf 139105067163867) (lf 137452107808836) (lf 139105067163867) (lf 139105067163867)) (lf 9298059816646293913624))) (node (node (node (lf 43432789811215) (lf 8043681222930297585694) (lf 43432789811215) (lf 43432789811215)) (node (lf 499769) (lf 81366276538376) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 1071941381091835930) (lf 6376087639) (lf 6376087639)) (lf 3178789)) (node (node (lf 102265185861787) (lf 8043618185729653817398) (lf 102265185861787) (lf 102265185861787)) (node (lf 1044953874766045382) (lf 15972810760) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1117024664621449416) (lf 1071965570347876388) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539297)) (node (node (lf 33538124898341) (lf 137449759055994) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 137448349712396) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 909834881834975282) (lf 134705544077493) (lf 134705544077493)) (lf 7379400270195359711248)) (node (node (lf 12416639145) (lf 10805788698) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 909808493555646484) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025498824769596) (lf 9076870049835984470086) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 8855148809891132719132))) (node (node (node (lf 82209907429036952849072140) (lf 9298059825442386935848) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105505) (lf 1071941381091704840) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 107762474844186) (lf 14966972575) (lf 14966972575)) (lf 3162419)) (node (node (lf 121508719730843) (lf 9371873833230728282170) (lf 121508719730843) (lf 121508719730843)) (node (lf 44535388921925) (lf 81373255860236) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1126030756914511908) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 16040583343) (lf 141302814277640) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 78068144439310) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 1071967769371164722) (lf 140204444672183) (lf 140204444672183)) (lf 7822320286348798918672)) (node (node (lf 67623924949019) (lf 1318962) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 9932521492) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099733975230) (lf 137453047332946) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6862999529118679597084)))) (node (node (node (node (lf 581647) (lf 8855419025868775440412) (lf 581647) (lf 581647)) (node (lf 12685107373) (lf 17248632906) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 127553281785876) (lf 138003407855819) (lf 138003407855819)) (lf 3358983)) (node (node (lf 117110136283269) (lf 8855274919476792344620) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412634141899923931268) (lf 137447141097480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1777825) (lf 135250265948186) (lf 1777825) (lf 1777825)) (lf 3342661)) (node (node (lf 270361) (lf 9372062992111659581512) (lf 270361) (lf 270361)) (node (lf 122609439695047) (lf 9395650572) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161131920359472) (lf 1071965570347876394) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309947)) (node (node (lf 1482805) (lf 1157555955648282638) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 108861181181966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445854497302006923448) (lf 9002902928456405270596) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7822194189957278826520))) (node (node (node (lf 1207006484530069517) (lf 6863008537417445982238) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12819325111) (lf 76969169485832) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 1044919782924910618) (lf 8389369933) (lf 8389369933)) (lf 3277083)) (node (node (lf 10330573028833030774792) (lf 9371783754641110941742) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57730333745221) (lf 1071965570347876360) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 111055640870948) (lf 1908841) (lf 1908841)) (lf 3342675)) (node (node (lf 1384489) (lf 9372081014206750490710) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 9076707888363561631756) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1099005860212703274) (lf 68727329169461) (lf 68727329169461)) (lf 981891931620196380)) (node (node (lf 1515703) (lf 1098966829697499156) (lf 1515703) (lf 1515703)) (node (lf 14430134471) (lf 693635708891643924) (lf 14430134471) (lf 14430134471)) (node (lf 140204578660539) (lf 9224281872839343685702) (lf 140204578660539) (lf 140204578660539)) (lf 6198817663272125448220))) (node (node (node (lf 113811198828687) (lf 8043744273325080887326) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564857) (lf 945837291111350280) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 882790193923768346) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 119859250970779) (lf 9371909859828724056118) (lf 119859250970779) (lf 119859250970779)) (node (lf 1486246156383649867) (lf 1099009158747635720) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1117024664621220008) (lf 945866977925742628) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260771)) (node (node (lf 11812577420) (lf 141296773742600) (lf 11812577420) (lf 11812577420)) (node (lf 185823505580115) (lf 666610812592488462) (lf 185823505580115) (lf 185823505580115)) (node (lf 9150688575524852891828) (lf 1107993268392067122) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7379409277394614468624)) (node (node (lf 16711622837) (lf 141302814277668) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 882786895388819476) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 127556905664586) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7379454319987958022172))) (node (node (node (lf 114908697059469) (lf 9371927866530652176424) (lf 114908697059469) (lf 114908697059469)) (node (lf 1663171) (lf 2818867208) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 7748524308352129875994) (lf 761945) (lf 761945)) (lf 3309875)) (node (node (lf 8117414157133615890572) (lf 8043744288718243676218) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 121509793849541) (lf 7231817308207136849932) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 111055640870954) (lf 69826438094895) (lf 69826438094895)) (lf 3178869)) (node (node (lf 7583703087) (lf 725157614727577612) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 909805195020763150) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371822294) (lf 14093533234) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9371846788543219826704)) (node (node (lf 104466222637210) (lf 891820489163980868) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909840411) (lf 107762072190996) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056895) (lf 137454523727976) (lf 1056895) (lf 1056895)) (lf 6863008536317934354460)))) (node (node (node (node (lf 2751668233) (lf 9372026939125384740892) (lf 2751668233) (lf 2751668233)) (node (lf 12685058205) (lf 17248878696) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 134150351650836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440913)) (node (node (lf 954862087250813060) (lf 7527172396562072010796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5839069255) (lf 409608) (lf 5839069255) (lf 5839069255)) (node (lf 2900074) (lf 3355787300) (lf 2900074) (lf 2900074)) (lf 3162443)) (node (node (lf 1319065) (lf 9298239989218691383372) (lf 1319065) (lf 1319065)) (node (lf 131405532717199) (lf 7453367388276404027404) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011328954544) (lf 945866977925742634) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3416479)) (node (node (lf 64324987412501) (lf 88520618557460) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254355) (lf 9224281842053018107918) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827377979483) (lf 8781560013969997512772) (lf 69827377979483) (lf 69827377979483)) (lf 7379517368183718068248))) (node (node (node (lf 112711552835717) (lf 7600896314765679738910) (lf 112711552835717) (lf 112711552835717)) (node (lf 17114325175) (lf 9395339272) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1107970178647621658) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 972878685320454292) (lf 8855274923874838855732) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 119310502125765) (lf 1071967769371164680) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 135247849472036) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 15637881001) (lf 9372063002007264231514) (lf 15637881001) (lf 15637881001)) (node (lf 16174948559) (lf 9002956940865608237068) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 16509747242) (lf 139104664576181) (lf 139104664576181)) (lf 981891933633462330)) (node (node (lf 2023607) (lf 1125988427461771284) (lf 2023607) (lf 2023607)) (node (lf 16577716439) (lf 7748326146669990330388) (lf 16577716439) (lf 16577716439)) (node (lf 9372081034554964132026) (lf 9224317901636362715206) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6715326497336932417564))) (node (node (node (lf 927837191354318991) (lf 9371927861033094037534) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 1107966880112607240) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 10335174682) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 85837127537679366701088780) (lf 7600959380553625829434) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509478091) (lf 639588115719241740) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 1126010965704917028) (lf 7449960491) (lf 7449960491)) (lf 3211625)) (node (node (lf 1433647) (lf 10804822024) (lf 1433647) (lf 1433647)) (node (lf 981902380739748034) (lf 7453151216593801478158) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511255) (lf 13288128562) (lf 69827109511255) (lf 69827109511255)) (lf 7379472327789397770256)) (node (node (lf 1531963) (lf 141303619682340) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 9932455956) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 137452510462026) (lf 69827243728959) (lf 69827243728959)) (lf 7379472334386467536924))) (node (node (node (lf 1220629) (lf 9372062974519473537064) (lf 1220629) (lf 1220629)) (node (lf 178125984563269) (lf 294920) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 9076689881661633511450) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506487)) (node (node (lf 52231030431771) (lf 9371927876426256826426) (lf 52231030431771) (lf 52231030431771)) (node (lf 990906280989769924) (lf 9002704739286475030540) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735727) (lf 134148203626538) (lf 140203907735727) (lf 140203907735727)) (lf 3277175)) (node (node (lf 7583703057) (lf 88520081686540) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206611) (lf 1125977980355772430) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050111280234678) (lf 15570108466) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 6346382606463792283672)) (node (node (lf 137451571470490) (lf 13154656324) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694811) (lf 8781541973183208931348) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 137454926381166) (lf 2105599) (lf 2105599)) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 1589380) (lf 9297996768450533867548) (lf 1589380) (lf 1589380)) (node (lf 8389107771) (lf 13288874054) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 111060607123476) (lf 121510733373595) (lf 121510733373595)) (lf 3252619)) (node (node (lf 1243039680132481045) (lf 9371765739143089799212) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 117111478853765) (lf 107756703268872) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 9076743924857162055706) (lf 1826977) (lf 1826977)) (lf 3473729)) (node (node (lf 10671579279) (lf 9298086864632337252424) (lf 10671579279) (lf 10671579279)) (node (lf 43435743043599) (lf 891789696731267084) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374734) (lf 13153894442) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473785)) (node (node (lf 11879653521) (lf 17248124940) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771141) (lf 1107963581577904142) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 16509747250) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6641539518842936737816))) (node (node (node (lf 40134926082057) (lf 8043555122140730982430) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341791) (lf 16778535034) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 9224480003735157653524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326229)) (node (node (lf 14429905055) (lf 9372026947921477763116) (lf 14429905055) (lf 14429905055)) (node (lf 113263121064130) (lf 909834881834975240) (lf 113263121064130) (lf 113263121064130)) (node (lf 1925315) (lf 127550328487972) (lf 1925315) (lf 1925315)) (lf 3342667)) (node (node (lf 160532187643941) (lf 9150566961834990714964) (lf 160532187643941) (lf 160532187643941)) (node (lf 8191291231262545068174) (lf 8781541968785162420236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 1126010965704917034) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 134153036562613) (lf 909815645347594260) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384979) (lf 134149948997646) (lf 14564384979) (lf 14564384979)) (node (lf 13946306040904549089338) (lf 127556503011396) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7822320290746845429784))) (node (node (node (lf 1171471) (lf 9150422816960100646942) (lf 1171471) (lf 1171471)) (node (lf 516153) (lf 78067741605896) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 945840589646413850) (lf 16980353229) (lf 16980353229)) (lf 3440927)) (node (node (lf 50031738740763) (lf 9371900851529957670964) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107668906181) (lf 1108000964973576200) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 909835981346619428) (lf 136905372803241) (lf 136905372803241)) (lf 3473761)) (node (node (lf 1342130966965370923) (lf 88520216551438) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16174948553) (lf 130851279847436) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461525) (lf 1126034055449444394) (lf 139104664461525) (lf 139104664461525)) (lf 5829873768000938803216)) (node (node (lf 3825541145) (lf 882794047985975322) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 81366679322644) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227619388) (lf 134153707094086) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 7822131141761518780444))) (node (node (node (lf 44531361898505) (lf 8043618178033072422952) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105529) (lf 882790193923571720) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 7305793443383040573466) (lf 17114587351) (lf 17114587351)) (lf 3359023)) (node (node (lf 121506572230805) (lf 8043699252721969889338) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173263995074) (lf 9002650696090946486284) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943819) (lf 16375513124) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 16040468655) (lf 108862456250376) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 693632410759413774) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684412239320891446) (lf 945866977925742642) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7379535378184181071888)) (node (node (lf 67624193450011) (lf 1318954) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711884953) (lf 891794094777843732) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889967) (lf 130855977467986) (lf 140204578889967) (lf 140204578889967)) (lf 6862972507520915324956)))) (node (node (node (node (lf 107762072780933) (lf 8043699236229295472668) (lf 107762072780933) (lf 107762072780933)) (node (lf 8389107757) (lf 945866983227408458) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 115458653700116) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 117110136316053) (lf 7822257251347178405932) (lf 117110136316053) (lf 117110136316053)) (node (lf 125908377182341) (lf 130849266024456) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810593) (lf 9224416956638909235226) (lf 1810593) (lf 1810593)) (lf 3178821)) (node (node (lf 1318945) (lf 9298239987019668127816) (lf 1318945) (lf 1318945)) (node (lf 114912858300559) (lf 891789696731332620) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696787118) (lf 909835981346619434) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3219847)) (node (node (lf 168228903354419) (lf 88520215789582) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330671253) (lf 8781532962685419290638) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641238713) (lf 1126035154961088562) (lf 136905641238713) (lf 136905641238713)) (lf 7379454317788934766616))) (node (node (node (lf 42333143965709) (lf 7379508364282998194206) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243487) (lf 666609712007053320) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 891797393312612378) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 117659959279768) (lf 8043618181331607306286) (lf 117659959279768) (lf 117659959279768)) (node (lf 57729259987013) (lf 1107993268392067080) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 137447141097508) (lf 15638241477) (lf 15638241477)) (lf 3227987)) (node (node (lf 1425576) (lf 9372062998708729348180) (lf 1425576) (lf 1425576)) (node (lf 5436465169) (lf 7748542315054057996300) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 1126015363751493674) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 1098981675520925844) (lf 9932382228) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631495) (lf 9224443971639603740686) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067163835) (lf 9224444001326417690692) (lf 139105067163835) (lf 139105067163835)) (lf 9371846792941266337816))) (node (node (node (lf 43433863553039) (lf 8043699237328807100446) (lf 43433863553039) (lf 43433863553039)) (node (lf 466993) (lf 81366679191560) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 1098962979258712090) (lf 6376087631) (lf 6376087631)) (lf 3195173)) (node (node (lf 119857371906203) (lf 9371846809433940754486) (lf 119857371906203) (lf 119857371906203)) (node (lf 1044953874766045380) (lf 16375513096) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621449384) (lf 1098987168514752548) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162467)) (node (node (lf 24741897609229) (lf 88520081375240) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 9003083041655174840332) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 945863679390810162) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 8043483056850111528976)) (node (node (lf 12416639129) (lf 17248239642) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9932406804) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245789) (lf 9224444002425929318470) (lf 139105067245789) (lf 139105067245789)) (lf 9150296715071022415900))) (node (node (node (lf 82209907429036952849072136) (lf 9371846801737359360040) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9445588753034933305504) (lf 1098962979258581000) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 8781532969282489057306) (lf 17114587295) (lf 17114587295)) (lf 3195187)) (node (node (lf 121508719730837) (lf 8043735281518988918842) (lf 121508719730837) (lf 121508719730837)) (node (lf 42336231399437) (lf 9224038646573628030988) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1126035154961088548) (lf 69826572574799) (lf 69826572574799)) (lf 3482023)) (node (node (lf 16040452239) (lf 2105352) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 78068681310222) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 1098989367538040882) (lf 136905775308983) (lf 136905775308983)) (lf 8043681215233716191248)) (node (node (lf 67623924883483) (lf 2105394) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905995) (lf 1071938082557018132) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445881521099197104318) (lf 9224444009022999085138) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 7379508363183486566428)))) (node (node (node (node (lf 144040720973832) (lf 9150566931048665137180) (lf 144040720973832) (lf 144040720973832)) (node (lf 12685107357) (lf 1157552661676752978) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 9003056024455457079316) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 810733705035423876) (lf 9150422824656682041388) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8412670170696942895236) (lf 107756703334408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105553) (lf 137449289236506) (lf 2105553) (lf 2105553)) (lf 3211591)) (node (node (lf 270353) (lf 9372081006510169096264) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 1071933684510507020) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789224625) (lf 1098987168514752554) (lf 132506789224625) (lf 132506789224625)) (lf 3342715)) (node (node (lf 31339638579237) (lf 725164212334313492) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 7748542316153569624078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445854496202495295672) (lf 9224263857341322543172) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7379481339386699038744))) (node (node (node (lf 86321394720901) (lf 8043600158137004769310) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819325103) (lf 882782497342062600) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 10335059994) (lf 6241755165) (lf 6241755165)) (lf 3293467)) (node (node (lf 84628054252200188107194376) (lf 9371765743541136310324) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259970569) (lf 1098987168514752520) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 115454224252964) (lf 66528037642313) (lf 66528037642313)) (lf 3375445)) (node (node (lf 57727112224777) (lf 9298239996915272777818) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 9224281840953506480140) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 1126027458379579434) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 878304192522305566)) (node (node (lf 16577405111) (lf 1157559254585868308) (lf 16577405111) (lf 16577405111)) (node (lf 16577650899) (lf 693635709294297108) (lf 16577650899) (lf 16577650899)) (node (lf 9372081034555501134042) (lf 115462009143366) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6346391615862070296604))) (node (node (node (lf 95668115996815) (lf 8855419026968287068190) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564833) (lf 9932275720) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 891797393312727066) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 1286173) (lf 9372026953419035902006) (lf 1286173) (lf 1286173)) (node (lf 1486246157188956235) (lf 1108016358136594440) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925227) (lf 13556596772) (lf 1925227) (lf 1925227)) (lf 3309923)) (node (node (lf 103365905588364) (lf 88520618311688) (lf 103365905588364) (lf 103365905588364)) (node (lf 185823505596499) (lf 666610812995141646) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298262528114529304756) (lf 1126007667169984562) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8043492064049366286352)) (node (node (lf 12416524441) (lf 1318948) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 891794094777778196) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 130855440597066) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 8043537106642709839900))) (node (node (node (lf 7674638256168252850316) (lf 9298239969427482083368) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1728707) (lf 3355738120) (lf 1728707) (lf 1728707)) (node (lf 729169) (lf 108861986488346) (lf 729169) (lf 729169)) (lf 3326259)) (node (node (lf 1302559) (lf 8855419042361449857082) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 7305604284502109274124) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538449985582) (lf 115454224252970) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342709)) (node (node (lf 3288702993) (lf 725160913262510092) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 945833992576598030) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822262) (lf 1071972167417741362) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9372026932528314974224)) (node (node (lf 137451705696443) (lf 1157533969039278148) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626341195803) (lf 7453376399873705295892) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056893) (lf 9224444021117626990696) (lf 1056893) (lf 1056893)) (lf 7379535384781250838556)))) (node (node (node (node (lf 4899151881) (lf 9372080982320913285148) (lf 4899151881) (lf 4899151881)) (node (lf 16980091061) (lf 17248927854) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 135249863294996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457297)) (node (node (lf 954862087519248516) (lf 9150503889449974857772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5839118407) (lf 130849266089992) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 107756703268900) (lf 1925349) (lf 1925349)) (lf 3195211)) (node (node (lf 1319057) (lf 9372026965513663807564) (lf 1319057) (lf 1319057)) (node (lf 131406606491847) (lf 107761535320076) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577896691) (lf 13556596778) (lf 16577896691) (lf 16577896691)) (lf 3473789)) (node (node (lf 64325255864357) (lf 882794047583322132) (lf 64325255864357) (lf 64325255864357)) (node (lf 65427317907539) (lf 115458251046926) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827377979451) (lf 9002920942854914785348) (lf 69827377979451) (lf 69827377979451)) (lf 9371765728147973521432))) (node (node (node (lf 918820095555379332) (lf 7822257243650597011486) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226783) (lf 1071933684510195720) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 1125984577425539098) (lf 16980353243) (lf 16980353243)) (lf 3473693)) (node (node (lf 1269787) (lf 9150422829054728552500) (lf 1269787) (lf 1269787)) (node (lf 128106595147973) (lf 1098989367538040840) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 137447141163044) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3318163)) (node (node (lf 127555698294953) (lf 9298276037806919712880) (lf 127555698294953) (lf 127555698294953)) (node (lf 14027448465) (lf 9224317869750525509644) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 16778215466) (lf 139104933028053) (lf 139104933028053)) (lf 1144026468625399884)) (node (node (lf 3825655833) (lf 1157562553120800788) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 84672327663636) (lf 16577650887) (lf 16577650887)) (node (lf 9298289549712696230074) (lf 127556637229126) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6862900449926877265948))) (node (node (node (lf 113261375897743) (lf 9372026940224896368670) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548449) (lf 1125981278890524680) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 1071941381091901466) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 85837127663781805736280076) (lf 8043681238323460374586) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 7231763265011608305676) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 14093533220) (lf 8255266891) (lf 8255266891)) (lf 3342697)) (node (node (lf 61026049810447) (lf 10804871176) (lf 61026049810447) (lf 61026049810447)) (node (lf 1089988771796639938) (lf 81373390077966) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69827109511223) (lf 1071965570347876402) (lf 69827109511223) (lf 69827109511223)) (lf 9371720687753653223440)) (node (node (lf 33539064487979) (lf 137449758998564) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 1071938082556952596) (lf 16711885013) (lf 16711885013)) (node (lf 69826975227999) (lf 9076870052035007725642) (lf 69826975227999) (lf 69826975227999)) (lf 7822194192156302082076))) (node (node (node (lf 29139004497941) (lf 9372080988917983051816) (lf 29139004497941) (lf 29139004497941)) (node (lf 178126521434181) (lf 130849265975304) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 9224263834251578359834) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 10551960966121102983182) (lf 9298239979323086733370) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 990906280989769868) (lf 9076491715581447454732) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507191861423) (lf 135247849472042) (lf 132507191861423) (lf 132507191861423)) (lf 3309943)) (node (node (lf 11879702697) (lf 891789700690919436) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 882783596853936142) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 1071984262045827122) (lf 2039929) (lf 2039929)) (lf 6641530511643681980440)) (node (node (lf 137451705688218) (lf 17248583748) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626072629275) (lf 9002902902068126203924) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 137455463252086) (lf 2105597) (lf 2105597)) (lf 7896044218846057807900))))) (node (node (node (node (node (lf 10000375941) (lf 9371783744745506291740) (lf 10000375941) (lf 10000375941)) (node (lf 4094074909) (lf 13288611910) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139035) (lf 8781559987581718446100) (lf 138003542139035) (lf 138003542139035)) (lf 3350935)) (node (node (lf 1243039680132513813) (lf 7379535393577343860780) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 125907571875973) (lf 111055640805384) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810649) (lf 9224317877447106904090) (lf 1810649) (lf 1810649)) (lf 3506497)) (node (node (lf 122606218076303) (lf 9371873840927309676616) (lf 122606218076303) (lf 122606218076303)) (node (lf 61028197556239) (lf 9395585036) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788374702) (lf 1071964470836232234) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3506553)) (node (node (lf 16174686377) (lf 1098966829160628236) (lf 16174686377) (lf 16174686377)) (node (lf 119311307415701) (lf 9529868302) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775554793) (lf 16778215474) (lf 136905775554793) (lf 136905775554793)) (lf 6862900447727854010392))) (node (node (node (lf 9740205152083657228297) (lf 6862972508620426952734) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 8523341883) (lf 17249026170) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 84665214205978) (lf 6241869909) (lf 6241869909)) (lf 3408153)) (node (node (lf 12215107736) (lf 9372080991117006307372) (lf 12215107736) (lf 12215107736)) (node (lf 117661167575234) (lf 13153894408) (lf 117661167575234) (lf 117661167575234)) (node (lf 1990851) (lf 344100) (lf 1990851) (lf 1990851)) (lf 3359055)) (node (node (lf 160532187676709) (lf 9298140914424935563348) (lf 160532187676709) (lf 160532187676709)) (node (lf 8781650092566125297806) (lf 9002902897670079692812) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315731) (lf 14093533226) (lf 16846315731) (lf 16846315731)) (lf 3408255)) (node (node (lf 1098981675520925844) (lf 945844442366623764) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804250415303) (lf 135249460641806) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 130855037943876) (lf 140204713140459) (lf 140204713140459)) (lf 8043681219631762702360))) (node (node (node (lf 2080514063) (lf 9297996769550045495326) (lf 2080514063) (lf 2080514063)) (node (lf 516145) (lf 9529573384) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1044919782924959770) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 1270064576834273307) (lf 9372026952319524274228) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8560262142083443769540) (lf 1126015363751493640) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 945864778902454308) (lf 132506789159081) (lf 132506789159081)) (lf 3490145)) (node (node (lf 1417261) (lf 88520619204628) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 134149814779916) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 1126035154961088554) (lf 139104664461493) (lf 139104664461493)) (lf 6641530507245635469328)) (node (node (lf 8120639513) (lf 891801247240732698) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 81367216193556) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 135253218738246) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7895918118056491204636))) (node (node (node (lf 82208726765350394861289480) (lf 9297996775047603634216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1450145) (lf 945840589646282760) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 7453367395972985421850) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 103914386186381) (lf 8043708259921224646714) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173398212802) (lf 9076437672385918910476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 16509747236) (lf 16846250187) (lf 16846250187)) (lf 3408241)) (node (node (lf 131403519221903) (lf 141300532297736) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995625029) (lf 84671925010446) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537855774774) (lf 1044946171204288562) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043618164838932889616)) (node (node (lf 32439015923739) (lf 2105386) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 909808493555761172) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 134154512400466) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 7379481341585722294300)))) (node (node (node (node (lf 122889) (lf 8043708243428550230044) (lf 122889) (lf 122889)) (node (lf 8389107741) (lf 1044946175029739594) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 8781596016378737475604) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 117108525670533) (lf 7896044227642150830124) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172896167502018) (lf 134148203560968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777873) (lf 130852219371546) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 270367) (lf 9372026963314640552008) (lf 270367) (lf 270367)) (node (lf 131405666967751) (lf 909804095509250060) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323012656) (lf 945864778902454314) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3244411)) (node (node (lf 168229171789875) (lf 88520215904270) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704470204565) (lf 9002893891570336563214) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812360920) (lf 7453376426261984362564) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 6641602569237720039448))) (node (node (node (lf 42334217707533) (lf 7822230222052832739358) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341871) (lf 693631310173929480) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 909811792090529818) (lf 8389369941) (lf 8389369941)) (lf 3522841)) (node (node (lf 14362787998) (lf 8855274920576303972398) (lf 14362787998) (lf 14362787998)) (node (lf 40136939708425) (lf 1126007667169984520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 107756703334436) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 1491112) (lf 9372081013107238862932) (lf 1491112) (lf 1491112)) (node (lf 7583965261) (lf 111060070252556) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 15570108458) (lf 68727597867061) (lf 68727597867061)) (lf 878288799225069596)) (node (node (lf 1499191) (lf 10805739540) (lf 1499191) (lf 1499191)) (node (lf 14967038163) (lf 9076897040647423164430) (lf 14967038163) (lf 14967038163)) (node (lf 139105067032763) (lf 7748542346939895201862) (lf 139105067032763) (lf 139105067032763)) (lf 9372026936926361485336))) (node (node (node (lf 43433863667727) (lf 8043708244528061857822) (lf 43433863667727) (lf 43433863667727)) (node (lf 96718788214909369626001440) (lf 81367216062472) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 1107970178647670810) (lf 8523604059) (lf 8523604059)) (lf 3227941)) (node (node (lf 981886983952629915) (lf 9371864823832450269238) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663051) (lf 16509747208) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 1107994367903711268) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195235)) (node (node (lf 103365905588364) (lf 141296639508488) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157846528083) (lf 9224443970540092112908) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513076) (lf 13153894450) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371648630159615164432)) (node (node (lf 16711622839) (lf 1098966830100152346) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1125981278890655764) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 115462277578826) (lf 139105067245757) (lf 139105067245757)) (lf 9297870667660967264284))) (node (node (node (lf 82209907429036952849055752) (lf 9371864816135868874792) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1614019) (lf 1107970178647539720) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 9224254827052323602458) (lf 778329) (lf 778329)) (lf 3227955)) (node (node (lf 8117414157133615939732) (lf 8855392020763685584954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912724082885) (lf 693631311247785996) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 107756703334442) (lf 69826572574767) (lf 69826572574767)) (lf 3506545)) (node (node (lf 1071961176731410574) (lf 134151224066056) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 882783596853886990) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 1107996566926999602) (lf 140204310421719) (lf 140204310421719)) (lf 9150485859658302554128)) (node (node (lf 138001394393243) (lf 141303619682354) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 1107966880112853012) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881518900173848766) (lf 9224471030620763357266) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7822230220953321111580)))) (node (node (node (node (lf 1677860873) (lf 9298140883638609985564) (lf 1677860873) (lf 1677860873)) (node (lf 16980091067) (lf 14094180434) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 9076843000750429503508) (lf 138003407855771) (lf 138003407855771)) (lf 3293453)) (node (node (lf 954848893111279748) (lf 9297996777246626889772) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8412670172895966150788) (lf 111055640870920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1712289) (lf 9076897047244492931098) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 1319071) (lf 9371900864724097204300) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 1107962482066341900) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731607728) (lf 1107994367903711274) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3375485)) (node (node (lf 29140480991253) (lf 88520618442772) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834291348) (lf 111060204470286) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 7748542345840383574084) (lf 2056315) (lf 2056315)) (lf 7379508360984463310872))) (node (node (node (lf 112709673787525) (lf 7379535385880762466334) (lf 112709673787525) (lf 112709673787525)) (node (lf 17114325179) (lf 909804095508938760) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1071941381091786778) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 12416393365) (lf 7379535397975390371892) (lf 12416393365) (lf 12416393365)) (node (lf 99135754527527676485861384) (lf 945866977925742600) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 409636) (lf 66528037642281) (lf 66528037642281)) (lf 3391829)) (node (node (lf 10920940896786848227336) (lf 9372026973210245202010) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14027448525) (lf 115458116829196) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 15972810794) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 981891931754414110)) (node (node (lf 1564855) (lf 1107974028952256532) (lf 1564855) (lf 1564855)) (node (lf 135804653068487) (lf 693635709831168020) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134010) (lf 8781596043866528170054) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 6420178592157042720796))) (node (node (node (lf 113260302041231) (lf 9150566932148176764958) (lf 113260302041231) (lf 113260302041231)) (node (lf 2105535) (lf 1071938082556772360) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 945840589646479386) (lf 8523604047) (lf 8523604047)) (lf 3424553)) (node (node (lf 15944730714125) (lf 9372062982216054931510) (lf 15944730714125) (lf 15944730714125)) (node (lf 1486246157188972619) (lf 1126030756914511880) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255299691) (lf 1071967769371164708) (lf 8255299691) (lf 8255299691)) (lf 3342691)) (node (node (lf 12617883788) (lf 141297176444936) (lf 12617883788) (lf 12617883788)) (node (lf 120410953392339) (lf 666610813532012558) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 909835981346619442) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7379454313390888255504)) (node (node (lf 16711622825) (lf 2105380) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 909808493555695636) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 134153975529546) (lf 2089087) (lf 2089087)) (lf 6641602571436743295004))) (node (node (node (lf 936845490254913678) (lf 9372026945722454507560) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1613893) (lf 107756703219720) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 8781541976481743814682) (lf 1056857) (lf 1056857)) (lf 3424565)) (node (node (lf 34636696870927) (lf 9150566947541339553850) (lf 34636696870927) (lf 34636696870927)) (node (lf 121509793849485) (lf 7748326142271943819276) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090799) (lf 409642) (lf 132507192090799) (lf 132507192090799)) (lf 3211639)) (node (node (lf 7583703085) (lf 88520081571852) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530389) (lf 9529753614) (lf 119311307530389) (lf 119311307530389)) (node (lf 1117028513516011702) (lf 1108000964973576242) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9372080975723843518480)) (node (node (lf 1126004373065261210) (lf 1044942876494856260) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 7748524305053594992660) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056889) (lf 134156391448686) (lf 1056889) (lf 1056889)) (lf 7527109337371195686940)))) (node (node (node (node (lf 22541666230281) (lf 6862945487022662680606) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091037) (lf 17248977012) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 137448886583316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490065)) (node (node (lf 12282224793) (lf 9298077842039919706156) (lf 12282224793) (lf 12282224793)) (node (lf 1468220762757857351) (lf 134148203626504) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990885) (lf 108856349114404) (lf 1990885) (lf 1990885)) (lf 3244363)) (node (node (lf 29140078370853) (lf 9372062994310682837068) (lf 29140078370853) (lf 29140078370853)) (node (lf 122609439662223) (lf 7453376395475658784780) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 1071967769371164714) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 64324987297813) (lf 891794094777704468) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 9224317870850037137422) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 9224281871739832057924) (lf 68727731871803) (lf 68727731871803)) (lf 7379535382582227583000))) (node (node (node (lf 918828891648401540) (lf 7896044219945569435678) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 17114325167) (lf 1098955282677071880) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 84665751126042) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 32437673631771) (lf 9371783757939645825076) (lf 32437673631771) (lf 32437673631771)) (node (lf 128107132035271) (lf 1107996566926999560) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 909834881834975268) (lf 136904835899561) (lf 136904835899561)) (lf 3375457)) (node (node (lf 32438747504683) (lf 9372063014101892137072) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432137) (lf 127552744914956) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 1099009158747635754) (lf 139104933028021) (lf 139104933028021)) (lf 1144046259834699888)) (node (node (lf 8120639543) (lf 88521021095962) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 8781343814799604269076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372076526007534436538) (lf 8781695123058330501190) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7379409283991684235292))) (node (node (node (lf 26939175854093) (lf 6862963506918730334248) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105533) (lf 84664811470856) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 1098962979258777626) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 85837127663781805736230924) (lf 9150485882748046737466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8634058124478226456770) (lf 7453124193896525578252) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266859) (lf 1126015363751493668) (lf 8255266859) (lf 8255266859)) (lf 3211631)) (node (node (lf 11142328850567662002190) (lf 10804936712) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1089990970819895490) (lf 9002677718788222386190) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 66528440148023) (lf 1098987168514752562) (lf 66528440148023) (lf 66528440148023)) (lf 7379508356586416799760)) (node (node (lf 33539064422427) (lf 141304022384676) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 1098959680723828756) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 9224444004624952574026) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8043555121041219354652))) (node (node (node (lf 46731190542357) (lf 6862972516317008347180) (lf 46731190542357) (lf 46731190542357)) (node (lf 178126521466949) (lf 134148203511816) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 111061009776666) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 10551960982613844549658) (lf 9372026955618059157562) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 990906280989720716) (lf 9224065668171392303116) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773485263) (lf 137447141163050) (lf 140203773485263) (lf 140203773485263)) (lf 3408249)) (node (node (lf 11879702673) (lf 1157552656979132428) (lf 11879702673) (lf 11879702673)) (node (lf 134704470319301) (lf 1044913185855193102) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 1099005860212703282) (lf 66528440393833) (lf 66528440393833)) (lf 6862891440528599253016)) (node (node (lf 4094124085) (lf 1098986072023400516) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 9076689878363098628116) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 9224471046013926146158) (lf 2105593) (lf 2105593)) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 13221601413) (lf 7527172387765978988572) (lf 13221601413) (lf 13221601413)) (node (lf 8389107765) (lf 17248600134) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 9076707892761608142868) (lf 122610245066955) (lf 122610245066955)) (lf 3416479)) (node (node (lf 86321931657349) (lf 7527109346167288709164) (lf 86321931657349) (lf 86321931657349)) (node (lf 117111747289221) (lf 115454224187400) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810641) (lf 9003056027753991962650) (lf 1810641) (lf 1810641)) (lf 3522881)) (node (node (lf 14966579343) (lf 9150566955237920948296) (lf 14966579343) (lf 14966579343)) (node (lf 100949364644900102929432590) (lf 1125976880844193804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913600174) (lf 1107993268392067114) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3539321)) (node (node (lf 32439284441139) (lf 725160913396727822) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704738771093) (lf 1098956382189010958) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905775456473) (lf 1108016358136594482) (lf 136905775456473) (lf 136905775456473)) (lf 7379409281792660979736))) (node (node (node (lf 1155085) (lf 8043564129339985739806) (lf 1155085) (lf 1155085)) (node (lf 4228309023) (lf 1157559260625666158) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 84665751076890) (lf 6241869901) (lf 6241869901)) (lf 3424537)) (node (node (lf 14362591384) (lf 7379508373079091216430) (lf 14362591384) (lf 14362591384)) (node (lf 117661570228418) (lf 1071964470836232200) (lf 117661570228418) (lf 117661570228418)) (node (lf 133056612303042) (lf 130849266024484) (lf 133056612303042) (lf 133056612303042)) (lf 3162451)) (node (node (lf 12282355881) (lf 9150666041026793046100) (lf 12282355881) (lf 12282355881)) (node (lf 8781650092566125265038) (lf 9076689873965052117004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126035163149394130) (lf 1071972167417741354) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3473791)) (node (node (lf 134152768102548) (lf 1044923634168954900) (lf 134152768102548) (lf 134152768102548)) (node (lf 14564384967) (lf 137448483930126) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140443) (lf 134153572876356) (lf 140204713140443) (lf 140204713140443)) (lf 8855337958876459368472))) (node (node (node (lf 25840603766799) (lf 9371783745845017919518) (lf 25840603766799) (lf 25840603766799)) (node (lf 1056831) (lf 693635708220506120) (lf 1056831) (lf 1056831)) (node (lf 16980353181) (lf 10335109146) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 1270064576834289691) (lf 9372080995515052818484) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 972891882211819716) (lf 15570108424) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835670185) (lf 13288128548) (lf 136904835670185) (lf 136904835670185)) (lf 3514795)) (node (node (lf 26941055131685) (lf 2105377) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 135249326424076) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 891820483057057842) (lf 139104664330421) (lf 139104664330421)) (lf 6862891436130552741904)) (node (node (lf 12416639157) (lf 1157552657918656538) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 891794094777729044) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 137452242026566) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 8043492070646436053020))) (node (node (node (lf 82209907356971112272592904) (lf 9371783751342576058408) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 2105521) (lf 10334978056) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 7748515301152875118618) (lf 17114587343) (lf 17114587343)) (lf 3506479)) (node (node (lf 121506572230797) (lf 8855364999165921312826) (lf 121506572230797) (lf 121506572230797)) (node (lf 1679437) (lf 9224011624975863758860) (lf 1679437) (lf 1679437)) (node (lf 137454927306954) (lf 16778215460) (lf 137454927306954) (lf 137454927306954)) (lf 3441009)) (node (node (lf 12819226767) (lf 127554154201096) (lf 12819226767) (lf 12819226767)) (node (lf 64327135158341) (lf 9002704740385986658318) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 13556596786) (lf 140204444672215) (lf 140204444672215)) (lf 7527172381168909221904)) (node (node (lf 67623924949035) (lf 141304022384682) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398212635) (lf 1044916484390141972) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106302) (lf 135254024044626) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 8043564128240474112028)))) (node (node (node (node (lf 581641) (lf 8043735265026314502172) (lf 581641) (lf 581641)) (node (lf 12685107381) (lf 13557309514) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 9224317874148572020756) (lf 138003676356763) (lf 138003676356763)) (lf 3547567)) (node (node (lf 117110136348821) (lf 8043618180232095678508) (lf 117110136348821) (lf 117110136348821)) (node (lf 7822338331541218279556) (lf 135247849406472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105561) (lf 134150754304026) (lf 2105561) (lf 2105561)) (lf 3293509)) (node (node (lf 270365) (lf 9298276015816687157320) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 945832893065084940) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991730552880) (lf 13288128554) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3277179)) (node (node (lf 168229171806259) (lf 10805690382) (lf 168229171806259) (lf 168229171806259)) (node (lf 9003002018649834406084) (lf 9224254820455253835790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812229816) (lf 108864805060676) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6862963498122637312024))) (node (node (node (lf 42334217805837) (lf 8043591150937750011934) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341855) (lf 76968632614920) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 945840589646364698) (lf 6241820701) (lf 6241820701)) (lf 3244315)) (node (node (lf 10330573028833030774804) (lf 9297996778346138517550) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 57729259986953) (lf 13288128520) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155989721284) (lf 108856349179940) (lf 134155989721284) (lf 134155989721284)) (lf 3293523)) (node (node (lf 1491118) (lf 9372026971011221946454) (lf 1491118) (lf 1491118)) (node (lf 7583965257) (lf 8781559983183671934988) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 1071984262045827114) (lf 66528305913909) (lf 66528305913909)) (lf 878304192388087836)) (node (node (lf 1396180759832100919) (lf 17248190484) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 135804116164807) (lf 9224470993237368012814) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578791643) (lf 111063962566726) (lf 140204578791643) (lf 140204578791643)) (lf 9372080980121890029592))) (node (node (node (lf 113811198713999) (lf 8043735266125826129950) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564861) (lf 882786895388639240) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1125984577425588250) (lf 6376087583) (lf 6376087583)) (lf 3260709)) (node (node (lf 119859250954395) (lf 9371900852629469298742) (lf 119859250954395) (lf 119859250954395)) (node (lf 12175328519692063703115) (lf 16778215432) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1117020815994978472) (lf 1126008766681628708) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3228003)) (node (node (lf 12617908397) (lf 88520215609352) (lf 12617908397) (lf 12617908397)) (node (lf 185823237144659) (lf 9224479999337111142412) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618382004) (lf 1071964470836232242) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 6862900443329807499280)) (node (node (lf 12416622761) (lf 1157562553523453978) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 81367216242708) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 9224317903835385970762) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9371657643955939688476))) (node (node (node (lf 97316511015053) (lf 9298140890235679752232) (lf 97316511015053) (lf 97316511015053)) (node (lf 1630403) (lf 1125984577425457160) (lf 1630403) (lf 1630403)) (node (lf 778321) (lf 7453376403172240179226) (lf 778321) (lf 778321)) (lf 3277107)) (node (node (lf 8117414157133615939724) (lf 9371900854828492554298) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912724082829) (lf 693631311784656908) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856700463) (lf 108856349179946) (lf 62129856700463) (lf 62129856700463)) (lf 3539313)) (node (node (lf 3288719377) (lf 137449758998536) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 891790796242845710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 1126010965704917042) (lf 140204310192311) (lf 140204310192311)) (lf 9298059812248247402512)) (node (node (lf 138001528610971) (lf 141304022384690) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626341195851) (lf 1125981278890770452) (lf 67626341195851) (lf 67626341195851)) (node (lf 2105473) (lf 134155988795496) (lf 2105473) (lf 2105473)) (lf 8043591149838238384156)))) (node (node (node (node (lf 2751602697) (lf 9371927859933582409756) (lf 2751602697) (lf 2751602697)) (node (lf 12685058221) (lf 17248698450) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 130851816718356) (lf 138003407790235) (lf 138003407790235)) (lf 3375377)) (node (node (lf 954862087519273109) (lf 9371783753541599313964) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1630279) (lf 115454224252936) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 9224480007033692536858) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424585)) (node (node (lf 1319069) (lf 9150666036628746534988) (lf 1319069) (lf 1319069)) (node (lf 122609439694991) (lf 1125976880844259340) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464106941382832) (lf 1126008766681628714) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3391869)) (node (node (lf 64324987412517) (lf 88520618491924) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 9002920913168100835342) (lf 1761367) (lf 1761367)) (node (lf 69827377979499) (lf 111063828348996) (lf 69827377979499) (lf 69827377979499)) (lf 8043591147639215128600))) (node (node (node (lf 112710479093893) (lf 7527109338470707314718) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292319) (lf 945832893064773640) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1098962979258662938) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 14563877013) (lf 8043618184630142189620) (lf 14563877013) (lf 14563877013)) (node (lf 114912455614661) (lf 13556596744) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 130849266090020) (lf 62129453998121) (lf 62129453998121)) (lf 3424597)) (node (node (lf 15637815465) (lf 9298276025712291807322) (lf 15637815465) (lf 15637815465)) (node (lf 14027448521) (lf 8781596011980690964492) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 16375513130) (lf 139104664576213) (lf 139104664576213)) (lf 1144021519950659638)) (node (node (lf 16577454263) (lf 1157560354097512468) (lf 16577454263) (lf 16577454263)) (node (lf 14967038151) (lf 7305604288900155785236) (lf 14967038151) (lf 14967038151)) (node (lf 9372081034555501002938) (lf 9002956972751445442630) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 6641539521041959993372))) (node (node (node (lf 113261375783055) (lf 9298140884738121613342) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548473) (lf 1098959680723648520) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1044919782925025306) (lf 6375989279) (lf 6375989279)) (lf 3162411)) (node (node (lf 51129237069845) (lf 9372080996614564446262) (lf 51129237069845) (lf 51129237069845)) (node (lf 120410416455883) (lf 1126034055449444360) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 1107996566926999588) (lf 7449960523) (lf 7449960523)) (lf 3178857)) (node (node (lf 103365905588364) (lf 88521021014024) (lf 103365905588364) (lf 103365905588364)) (node (lf 133605361377491) (lf 7231790287708884205582) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 945864778902454322) (lf 2023543) (lf 2023543)) (lf 6862963493724590800912)) (node (node (lf 16711622809) (lf 134151224066084) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 945837291111530516) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 135253487173706) (lf 69827243729007) (lf 69827243729007)) (lf 6862963500321660567580))) (node (node (node (lf 936845490254913676) (lf 9298275998224501112872) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 46734412161093) (lf 115454224138248) (lf 46734412161093) (lf 46734412161093)) (node (lf 729121) (lf 9002902905366661087258) (lf 729121) (lf 729121)) (lf 3408183)) (node (node (lf 52228882915343) (lf 9298140900131284402234) (lf 52228882915343) (lf 52228882915343)) (node (lf 121509793800333) (lf 84671790792716) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735759) (lf 130849266090026) (lf 140203907735759) (lf 140203907735759)) (lf 3252619)) (node (node (lf 3288670225) (lf 141296639705100) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785989) (lf 1107963581577854990) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371592886) (lf 1126015363751493682) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 5829873772398985314328)) (node (node (lf 1126004373065261210) (lf 1157552660737228868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 108861583835156) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 135255903092846) (lf 1056881) (lf 1056881)) (lf 7600896313666168111132)))) (node (node (node (node (lf 40133852274697) (lf 8043537107742221467678) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228341815) (lf 16510099574) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 9224443974938138624020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522833)) (node (node (lf 14429708441) (lf 9371864818334892130348) (lf 14429708441) (lf 14429708441)) (node (lf 118211393167559) (lf 135247849472008) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 111055640805412) (lf 1876163) (lf 1876163)) (lf 3260747)) (node (node (lf 1315079681447624741) (lf 9372081008709192351820) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 131405532684431) (lf 7748524300655548481548) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1098989367538040874) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 93091568025198314593222676) (lf 891801246838079508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856315822150) (lf 127552879132686) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827243499579) (lf 115461874925636) (lf 69827243499579) (lf 69827243499579)) (lf 8043618169236979400728))) (node (node (node (lf 918828892453732493) (lf 8043618172535514284062) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325151) (lf 1107962482066030600) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 882790193923702810) (lf 14832804045) (lf 14832804045)) (lf 3359007)) (node (node (lf 50029859676187) (lf 9371864822732938641460) (lf 50029859676187) (lf 50029859676187)) (node (lf 128107668906183) (lf 1126010965704917000) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 13153894436) (lf 128108474212521) (lf 128108474212521)) (lf 3408225)) (node (node (lf 1342130966160048171) (lf 9372081028500401651824) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16174948557) (lf 8781695091172493295628) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 1108016358136594474) (lf 136905641205973) (lf 136905641205973)) (lf 1144052856904466556)) (node (node (lf 3825639449) (lf 141297579278362) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 9002704743684521541652) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 9076843028238220197958) (lf 2072701) (lf 2072701)) (lf 7526983236581629083676))) (node (node (node (lf 44531361898509) (lf 7379508369780556333096) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515697) (lf 84665214124040) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 1107970178647736346) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 86322065875085) (lf 9298059835337991585850) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982156300482) (lf 78074720927756) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7181262891) (lf 15570108452) (lf 7181262891) (lf 7181262891)) (lf 3244399)) (node (node (lf 11142328850567594852366) (lf 107762944606216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 9224038647673139658766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69826975031351) (lf 1107994367903711282) (lf 69826975031351) (lf 69826975031351)) (lf 7822230214356251344912)) (node (node (lf 67624059232283) (lf 17247387690) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 1107966880112787476) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 9224471026222716846154) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9297933718055750565916))) (node (node (node (lf 46732801155093) (lf 6862999537914772619308) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747322053) (lf 137447141048328) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 115459056353306) (lf 1827025) (lf 1827025)) (lf 3408193)) (node (node (lf 86441664369572614550798350) (lf 9298276008120105762874) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1695823) (lf 9395535884) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 891820483057057834) (lf 140203773485231) (lf 140203773485231)) (lf 3424633)) (node (node (lf 16174686383) (lf 9395511308) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 9529802766) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955258445950812216) (lf 15972810802) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379400274593406222360)) (node (node (lf 4094124077) (lf 1044943976006484038) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 9224263830953043476500) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 9224480053213180903534) (lf 2105585) (lf 2105585)) (lf 8855274910680699322396))))))
set_option maxRecDepth 524288 in
private def p24017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b3c13d491580ee1dca46ac86d0926123c16585ff0bfa17e446a8a19127a243446bc4b910e92356249848f059617f42fc8a1913f625ac159891110d712d443548d3804225a2467c5fd0bf61534047854a917f396c452489f855a28023cdc5ff0bfa13442fc893d0f5a21d448684b9004625a239dc38d10c11ba62fe85f9123a17ec48f826304ba1cec0d186e914391cee39d8131113e1e6a39dc9d50f3617e439d85fd123a17ec48f88bf122a14ac50e83cb10c21d840c889fb055222cc13c48bf93d627543cd85f90bfa24742fd891f06c222fc4fd827d11961a2c0c8852d032a180450e89af0cd21a9c254854d0702146c28e8a17144228941a783510aba16740c748bf93d627542fe85f9123a17ec48f88cf117e14b40ca8a1d071a26ba467c26304ba3a540d048cb84fa22ce7678122913f12a4768461f8c1e187a441c2670bf209740ab8ec9113d21b6133826302751e6e2fc85fd123a17fc48d826704c6286425a813b10d91cde14e8e1d0931180e3018e188e3317f42fd848f091215341e5851f0721067e087819e8dd314b445f46e79d9a09f2365c6cb0931182624c8e3f05a1155631b87190c49153e30586e88a2325944b082ab12d10f2e2aa849d0a9d0b662fc85ff11a60b64465832f0bfa235425985fb11ae3b5c44185ef02ea144437386090c4e1cdc50e852d1166233c3cd81c502220f2c131825d035601e40574ed784ce09740a74ed580f20e52467c737119e17e42fe88d50bf6235c247826904c628742968ed511651cde2ff85fd05b21cdc76b48cf8bf617e446b85fd11aa233c29582d91dae1d8450e4ed78bf217fc46982d9119617f446a88cd896628623b0c5ff0bfa1cde25484c885b317e42fe88d50bfe17ec46b87370926123c16c8761119e14ac50e8861059612a42658555026206444f5818b0cd218044ea8649024521862fe85fb04c609742568555052a00240d047618ec20a0c76c47618bf20b64466849304d2099c43080771dae1d82430cedf091e124c163848904d2098c05c8391076202a216cc5f90e6e17fc2fe8493091e122416c886104fe0bf416584cb0952234676d839490c317ec2fc88d70bfa2354467852b0bfe234c16c8861096a0b9c50c8a1d0952234216cc26704c60b64258813a85b33b7450e82e70926122450c84bf11a209fc16c82fc91a30aa42fc85fd0bf6123c24085550a96064428d851f1442285c4f5818b0cd21804345827913f60aec50383bd073a234216cca19097e3b7450e85f90e6e124c247848904fe3ad417c8edf0722147c25382d91d813b7e2fc87371db53b762fc85fd11aa17ec46b87370926123c24485290a56233c13f839505fa3b6e00280029db317e439b80029daf17e4133825d130600b40a988828e2f1c6438b4ed5811602e2769c36f1d461bf2768c5fd0bfe132a737c4991cde1b2a767c6510d1f1aec347462d8c1e18b2766c4990d163b2e38486ca9d9327944c1814b13a9183631e860d0e3a1722763c1e71ca53b1608180ca8d330bac34c4ec38926123c00382ca9d830ec475e4ebf833a04923efcebf040607fc3ef4ebf8fae082c4014ebd84de0a9a75ac33d1d693a9675280dc9d5312042fc8ea89d7711e42ee87210d793ae608b8213046209aa75bceb108353ad613f82c68a3317fc28c4eb38cfe0932756c3371d5a125a758c35906b6149420f4eaf84da0a4a750cea104993ab615c83229d5709bc0014ea986460c9c27185049d4f183c36446ff8c121bfa752c4790c6e1c6435f4ea38e321ad2362c60d0d8a11e2750c67d0e431c8c3904e9f99ba0fdc66c4e9d818e1aac317c6f70c5d3a6e0f48cec9d3312141654e9789560a4a74ac38d034525de263859292eb25dc4ba826a93bb139417c49db93b627741354675898e152a0cfc0dd033e18e438086749d2714842534e918dc61972717ce2f02813a3e34e86aa9d1b1aec3884e8b89c2129a150c26f054117862f885e09d1317cc21a824d01ba19fc743c7190c6d3a162fb850f049a1ba437586829d071aac740c6f70e191ae639186b88d4b1c8c35246cd8d9a126273fc26704ba001c0ab46958d761a5273ec2ff1c69181630286609cf7137c73cc2d51c5e050a73bc3b1015939d62708e738bfe17e428146938d261c2c354469d8dee1a7232dc65b0242180c3264e7186ce395a329c6050ca539be3008649024939b672486569cd7388c3534e698012000a733c0d50189399604880029cc70e5c1a94e618a5a14ac72fc18d1ca20d4272ec6bb0d5d396e01689828da31b4424c4e598a62395e24c83510da31b44356c6e30d59395615d84c89ca70d4c0c78e518d5e1aec3384e3b893238ec0c7408581aa0212727c6d1093139360cb8e411c9704943348e498e121922723ca1d1c8b3904721ce3b093139060cb818c9c7f382434e4e3d8932063471dc6d11c731b8c3374e379c1a050271ace2705a938ce24c83010da638c671682d48d330b4c34c82789c5f197c716c6bb0d4138ae71382d29c53001c0014e279c2a1a72712ce1b0d351a6634c8e238e121a2a710c5fd0bf20ebc2b84e1f84fe0be270ec6cd1c371c2c3494e198cb60502705c4991c16050a70bc6f70cb538563018e138d9e1262708c4a30942383e1d8835e9c1b1264705c65b1c131bdc3674e0789b2050a702c30105a9380e26c89e49c03124c247829f0589) (q (ReplayFast.packedGroup 6 0x1da030c5f90bf61cfc249848f059238a4030411d8bf617e408e8ed7114904762fc85fb0526152446384a9095a17ec2fc85fd1282124c247826704c604ec165887b10d604744e842938bf617f425484ad0bf2250402e8493091e0a4c16288cd12250a4e24e82930bf617e439f88ce852712a425680910bf617e42fe894100ba124c2478489072224b414984b30596244a149c9a913ee0da450940918bf617e439f80910526126c24e8edb0c490a4e30685fb0bf21cfc249848f0c020b244898511071a002414946018c1a17e42fd85fd091e120430086fd071a152c28d83bd0d1624c23f0c51b0f9f12a425347ad8bf617e43adc73f00051d3609d887a8c1b09bc76d8060811710d430688d480c309bc03080911cd21d32030c06104de17e4249848904d2099c12e80f10eb61ba44c1807701151dce1d880a68eb71d342fe85fb04c60974001828703420f2a3a6c4930e7b122417e46fd895a27b235ac71d0c7b1b1c31e467f8a36129a323c28705f9189624984890c4a129a31bc4ad094d03ee07d8817100a030c3e740fb81f6211c05f88f88c4b12b417e460f84de129a303c97d138e03544d443c784fe0bf21e1c26f0a3e383a0dec1bd078607a40f589de8787279c0f289ee85b3183c32341bd937e273c0f389c0833f01742fe85f9120212d443340fb818202f442c409d83d60502045c08b0e9a00bc3ad408b805600b43f0405d811617e42ff849304d21cf4244825d00ba20640788e1900120bf2045c5f90bfe124c13382690e7a01dc3b9808b0e7a0182045c6e90e7a17fc2fc8e5b11450186133825d0299017e1aa839080bb018402e86070c6e1cf42ff85f90926122417e809d00be022c494827f121902762fc85ff0e7a097413381571146124c13480291229018639e85ff0bf2099c12e86e902ae228c017898280bf17e42ff849304ce09a439e80770ee61ad431b85fb127e10d408785fd127a122429583c700c223541b8802b04ea017a030c5ff0bf2123c134826300f201f4030408b8bf217fc249826704d21cf403b87730bf624fc1068435021e123c13180dd129a01e400f806181721eb202fc2fd110501762fc85ff021e1cf42fe893d092609a413386250dfa0174462805f0f5a0f3c0e280b1015e01e403b8773003a21d42f7826704c609740d5813b0a5212c42c1405f8e7a17e42ff849304d2099c48a85f90bfa17fc49e808b125e0f0c35f86410bf624fc21a810f0e7a17bc0308243037a0b6404e885b08a611e4080806300be2532030c6fd0bf217fc2fe893d011624bc1e1819f0d7e19fc32085fb127e083421a810f0e7a17bc12e8255049a0184500857f0aba0b6404e885b08a6088c23c88fd03e202ec76380fb00c625320cfc5ff0bf2123c1348263049605dc43a80b90bf217f42ff893d0bde28040398582811717e42ff805d118a1bf433f85fb127e0834087873d0bfa24f42f7849304d2099c04f80a110b60b640de8227049a0184500808b00ee24a43b983c702ee160c43a8073896221b2030c48f04d2098c05c405d8cfe190431285fb0bf217fc49f820d021e1cf42fe893d0bde124c1348267038238743d6819f08da0f0c497809f0142216c16c8227049a040402180730ee601842ff85f9048a0174080809f10b501862fc85ff0bfa24f40cf83c3125e11b43128e1d0f5a070433f86410bf624fc106810f0e7a17bc04f80a110b60b64113824d020201844a6419f8bf217fc2fe893d0c4a38743d6848f04d2098c0cf807901713b1e35f86410bf617e42ff893f086a043c39e85fd127a17bc249826904ce157416c809d10b6114c23c80fb0086017c0398772833f17e42fe85ff127a07042fd893f0a5a17bc37e85830c4a38743d6848f04d2098c05c819f096217e42fe85ff127a0644069873d092609a4133826300ee1dcc01588831d8e04ec4354ec78926123c165800904fe026a0cfc4b10bf217f42ff893d038217ec49f852d041a10d439e826704c6067c4a6813b026621d270ec1c1021e0f3c03d80ae93db17f42fd837d0a3e152a313c7010c4d2766249826904ce013c03a479b83421c6239ece1d0bfe17e42fd893f0e7a17f449e826704c609740018005000e0684462852d13b21c642548ec302761e6a4ecc9d9136606544f646818d02093274ac4ab0991394608880b300da38fe31387010c3138764f98e198bfe17e439e8002940317ec2fc85ff127e17f449e852b0a5a24a404588c493e7123c1348263000a02e2315c6c70c55234e25b88d291af06e42b948d5841a0372288c51111a921ae2ff85f910d612cc46b486b8bfe17e4435890c92c311e4034860b0d85246e31f86bc8c37189c38086c08c17182c30d463f8e4618fa46ac9f313ee0abc4b0473b80120a52048c73b0121233e1d8835a8deb1c2c37a489f83d238ea3b0c34f1ca2062a14cc29904f51cee136873a8123024430088d48a231444159889e8d17281c50b839d144118062478493058e1d82048c8d5095217fc2fe84cb09920aa413789eb13f6099c09884a90dd217f42fd85f9092609a4300854d0a96233c0c8836101223b5c020807713aa260c48d802f005a1d32300c1310a3a1a2c0c88a2513aa048c32486010cd206344b2c1e713c91a2e28f851d094217f42fd83cb06c2285c512827b0d161804353835107ca0fd41718a10923b0fd4763491b823e) (ReplayFast.packedGroup 6 0x175275ac13102553ac60b5812a9d4f0c7c1514ea5832a389274bc1ad1c9704bc09681590262392a74ace25024a06b4326812f1c2e056409f4e9187ee17540f286ab1ca63a3670b8e89835a050c0ac812e9d070aa472dc2ff0545392e32d813e9c6705ac4334e29832e3896725818a9c43048409f8e1d826238660ac812a8c6f09b428e863692ef1b1439448d585520a8a3adc2ff1d791c8e17f82d08e1739741a747098da21752380ce2505a11bc606f80ce8dd70fdc0f282d5031e1b8e33986a28db30fdc16a45d587ee0d4a141c56506a617541f285bc821f043c752411182220a0a045c10f01151b5e1398eb08da7043c74446c787921d6a312c5f30c491aee08788d48cf717f44bb45838bea160a2c0c5f50b01036e08780da81b3043c06c40dd821e03722eec5f10bb9177e2f885de80cb044c03240678226019a2bfc5f50afd170e2f985c280db044c0364069822601a2059c111016502be08880ae8163044405845c58be617122e4c5f30b91171e2f985c68a1b17dc28646458d8e1912339c67b0ce5188e33d86228c2719ec30946338d7618ca310c6bb0c41185635d86148ccb1bac33246b78e021ada34bc7010d2d004e39180128c631b8c31846c98e161b62361c7090de11b0638486d689331b4c24c44798d9211e235fc6c308f11af636084788d0b1afc23c46838d7a11e2126c68504991846341824c802718440094e1584da38a207ec10d01f903fe08680fe80d7044c0354101821a04024fbc4d513ed1d362fc874c8e7f17ec39f403b800e00ea30dc2070c35018608980608e7709b439d4e0f87b23ad2704c26d1d2d01de08d807681db045c076429184da0a42077c11701dd0b8613882e08a2f17fc28b45158bfe1452147c26d051d0a56136829486b709cc1ad435984e60d62509c4df05a50a36136828c854b09bc15242a384de0a8a1aec27306b90d7e139835e85bb09c416e42e584e20b9205cc11901710b7e13882de85c709c417145d38bf6174a2c9c5fd0b2517b62fc85ec8b2317f42c8458f8bfa163a2c6c5fd0b19042608a81088bd717e42f545e98bf217a22f3c5f90bcd17962fc85e48ba317ec2e845cf8bf6173a32ac7010ca921860c7866f02811a1e12684791d4e1a1a33ec67d04991a2612686890d0d1c360c781430cdf3a4433746f782060152367c3e5137d0a9e137831f054d1abe24c8e3b0da61b3c35d86f70d5e1c3443083529403136c26e8d1a93ef136469d49ef873a27b61fa89e785aa277e74783528dbf126470486de93a3135c508487389aa21ca331c7230cc5273e0d6818e938f0e5c45049c18c920482441c5fd0bf215cc0d6888292a3003c008895092430f9471a49058bfa17e402e892109662412350c5a31d1a1a824c8c0111321220e24c86d31c761aec42d8882937f040c06849b389aa286a4d4c3e5121f076472949078bfe17f4249848f09a2132c25582c684d317f42fd890f0b32241a03ac2690926099c03a497d896a21a24b4c57d0ac5255620982e4929b17ec2fc84110b651be637186f88e1f1b8c387494180060224053493f882e16ca49ec4d71c65192624c8ecb0c9121c62fe85f900ba24e425a8870926707a4498c5d7125f0fe447c492d8bfe17ec02e89330b3623ca494c3e506a5247e37b86de923713542eb83f911f9245626a85d711f9191e24984890c8d244e26d83fb05a924361f288fd8b46385438648e98192076471d48e787f22282467c14b028123360ac8e0a918f0bfc43ac1590a1112e62ff85fd0bf612e2435c5fd0bf201744358875096e2442462c5a31d060d4a45fc103015922963d685ff0bf2239c27688e88e2706b471d46618cc2168c33d871291470e74450c6d106a5220e357835290f7137470548798b36166473c48758bfa17e4435887890e7175c27948678206016a36ec70b0db91b5636a849890c3157c2d144b9927621cc25c890a90b7167c2ce802290b3286c1808a06908f137c304481b910e1f5c0158756903307ac71b481785ce1822402c2ab04f11ebe447859b11411eb627884ef00b91e6e024804b104d1dd61fd84db1c551d6e087807d038602ca29bc5370a86129a3a6c45f0bd91cfe10e85d08e7b0cf421c84968a1f17dc28746fd8bf6074429e858e81e3045c0784625841a171a30ec4791236040230dc5f3085a14c42e4460d832e06745f142938a3e09cc1c0835c850707141e784790c3602ba011c2830bf217ec3ad8023000a0a4a141c5fb0bf209a4249826704ba01dc3ba828302a617e42fd88bf123d0a0e249873d00471eb401185fb0bf217f44a082690926123c244826704c60974003800901e201dc0d580b910361dd446387af00f626cc4aa852f003e24b414189128c0317fc2fe82bb1d290a4e01185fb0bf209a4247848904c609740d580b905260e5446387af136601fc49645498a46388201dc2f300750a4e01185fb0bf217f44a0848f0912098c12e81ab072a231c297892c823b28744ea819d135d0246363861c80c305e4199806880470474048826304ba1e6c2fd85f900461cfc3d6828105062182011c5fd004604742ff84c8804717e42fd80910bfa250402e82690926123c133826300c202e416587af122612cc4b480230e9901862fc85fb01220184489805d0bf617e42fe894109661cfc1348493091e099c13180b912d21ebc00f87751c52))) (q (ReplayFast.packedGroup 6 0x27cc00280cf072a06840de85290952144446f88b5110a01d63f9879d041601ec045403f82e2097412a849b129a07cc24e85fd04ce098c1ae83e508260b5c0de82850952068c0a7803f111621fc449852f143900fe12e8267029e12247648a25000a03b401f80750632286c48a8a20865f17fc02e88ed0f4222e403f89b68517281c4fd82ad12d50a167008511037a097412a81f30bfa17e447088dd13ca288451289eb0ab6137471d417184ba095424d894d03e612742ff849304ce12ac1458007050a21b473f835d00ee3b2420981bd110a22443ab88d310b9013e24f849d06b6000c1458493091e05c4254804f03830b2c152404f893a0d6c1c084a906be0b5c209849b129a097412a81f7037a0974133814f1eea122407685ff0926120412a804f1d52042403a81c0809f0974133814f091203b424d85ff09023e347b4804f038302b401f81271d9221743eb8891110a12dc3034171893e12741af85fd00060b5c209835b093625342ff8493091e1224240826704ba09541ca80791cca25040028089011a04247b4815700ee0c5416381f71d9206f443f87d7111a1e3c4488893110e1d5c442887d03820f040b8832f0056007c7284e5b9c2638ac70b885b028524e61ce870a8e6f156439b44b982b221dc4f240739efa01cc25c8a24920b09bc74544b98552284415182ff13ca12e40ac887789be17ec2fc86d50932181471681431ee60b5243ac5fb0bf21b5472786050d5a050c7b983528973284415489e509be0a941cb85fb0bf204bc0d689eb0762285c71d8e4f03b21ab478443ef80ee028c0294175832e3dea039c17507de0aa403984b887df28440ba805d13ca0ac62cc859b09b617fc2fc8f710daa384c17f86050f5a050c43a8a1a82eb284415484b310ee27944a384db065e17bc24c8e2d1f320b9c21889051436231c0ba850d0dda3afc503893913f60ac436283ef1e6524e614880071d91241626d8493090213a449c885906423dc4482493989b6165412e82551cb63dc416a83e503e624e27ccc4db093238b436a86050c123cc47cbc2ff05462162798c4db0bfe17e41688a1305fe216c79885089efb281c75fc2af12d521de258886d10ed231e26d86d51c26181434e8f7d0bfe17e409f88c705a939e636186ca926f079c0a1492d89be17ec2fc85b30b6a0f940ec8e7890ef0aa42fe85fb097212dc259887691f70674091486f82963afa432c4df0e19067e432819f10b621c2432c5ff0bfa17ec437885b0b3223ec47f84b510c921be2fd892d126e12d4437859b10c524de2fe85fb126e166c47a46df8dbe21ca49cc5fd0bf224e442d8900929b14944a64f9587620d7a7c9c4d509313e462ff85f90626140a330c66102853e3e387865c869b3974347836704f63cd41a64f8d84c6099c09d812a9f170bac30447ad9c2e1a740a187ad05a9196e32d81409f131c5c3424f87819200cc0294f859d9a09ea718ce310cbd3e0e0f38e3a9f030fd41a94f7f87ea22827bec85b02813dee721818a915b0b5c20c48a9915a22a27bcc3bb1d7922b62ff85f9115a22c24ddc3bb054922b627588ac936f26ec2eb89b69eef028c02c4f758926123c1644ed782963b5a7b9c3e503b216da7b8c5991c693dbe0a589c09edb079c4304a278a5a289a125c5010bd907360e685908227044c35f86bd0c16189c035824b01650f5e242847d07ba0f5c75b4f6b886e107a7b4cf6100a20b827b3c0511ec13d960bf85149ec705b40bd812c9ec308ec0844f5f8a4a10541ae4f5d80b63d6e02a817d82fa01da2b1c57b0ac53b660ac8ed8827b056409e8f4a9eb30c041684f5788ce0c827aac2a905493d4e2e287171d653d460d6812c9e9f05640d6870c9e9b356c54dc00f15353d2e389812e9e93105478d4f4784e6000a7a2c57d097514ce2be85328303060428a4f43814a0f5c1de4f4186720a8a750cea10bbd3cfe1fb8e1309321a7472e8ece9e7b1d6c2ea4f3b872e3af279cc36107ca0d4279bc34f1e6b0aa41cb82a4939f273c0974f339cb60b52797c3b11d820a9419b8f2e9e6305640a14f2f854a3c6c15f84089e5b14941ae835b07421022795c5bb0b6a08e43a64f29839a163a186c30d057a0a8a793c12b098a141a54bc00f14ed19360078a968c07180c3264f2582823c8e337818c9e430ec41524f1f85fe3b02391c2a90e4510261ff8409092d3c761be835a9e3714941af4f19827204aa78bc4e11dfd3c5609c81b102593c4e07280c8867f0cfc28a4f1186721452787c19107953a3e16a8e8f06a13c36664800f14f53c2e27086369e1324a42db416382c63c1e09b812a9e0b038c0654f038196045c07384969e030dac1a74eff8a3a1f3a763c3f71d8d3bf615b82a28b730aec15145b78b7212842db4efb82b604fa77cc30105393bde322824c9deb0bfc079805a9de70aec15241ef895607bc24c4ef187aa163a0f7ce2d1cba0b4417381ef05193bbe13684ab094d3bb60cb818a9dd706b4098812c8a6b15f429a4ee982320454053470b8e161262773c10300a507be1b0834e83db07b40f74ee58332062a0f7c1ef04d53b8e223821d01e13b8617b82949dbf0ce476f47238e460a8a76fc1850a313b7609981209db306b40974ed79c26385c09f81590d9639240958ed182620482767c5d505aa1d6e1cb875a9d970fdc15182a505fe0e5c763c2d51d1e) (q (ReplayFast.packedGroup 6 0x284426d826f0bf6051476d89d509321b2c3478e4904f6048c1b08191079604720cdca1b0336284450b83f5091216542408419011601cc30089fb007217fc2fe84cb026217ec24789d504d2194409081231d9206441588a1d071e0d9c492852d12450ac601c8073011618041378edb0e3109a650885fd0bfe00e403984c9011618044fd83f50552136c2fd868f1c5a0d3413d82d5143a0d8417f854b094239ca0cdca1100e6022c30080390bfe17f426485491436279451089fb128e0aa426581310962136c2fd8e1309321b2c4638e170d3a1a3c7248f3104f60ba41b089d5028e0524091819107962874298852f0336008c49d85d91d0901ce03989e484cf384c34e8e4f0d5a0ac4167419f9cba0d42039ca11033e0fd442d84db00e6384c70b81411d92001c2884073833e284426d85ff0bf6124c24482f900e6051437485991232384c3048e170d3a13ac7988a1a80e7099c131813b1432067c1f2803900e6022c13785ff0bf6000c76184af04d216644be890a833f284426d859501161224240819f0832384c34e832e85630bfc7318ebc833f28640cf886d10e1067e50c8a1104ce098c15881d90276067a158c4db1c260ac474085a08abf0e5c73e8ebc8a0707ac0a144bf92a2281a045c96b001e281a01ec8f7017a205201cc0391422126c2ff85f9011614140ac850305fe12744f2892d09be00f417382d1144a1a8c302814310b638aa01ec9e5093617e42ff808b0a060bfc24e850502b224b4512803d095212b42fc849b0bfe022c28182ff0a0a05644f284df097e17ec133826313f628644ea855f1d8612bc4b5813b10f204cc15988688abf127c00144af84ce098c761813b10d500f62fc849b0bfe022c28182ff0a0a05644f284df097e127c2fd848f0912098c12e803d095627ec50e8edb023a0e544d781ab06da230443c88c2807b12fc01e84ae8ab70fec0f58e7a8a233d1c50b403d84ba099c0a78007093617fc2fc808b0a0a140c4ec803c897f126c2ff85f9011614140ac850305fe127425f892d13c912fe51289e51d92231c045414593f60bac4c1408b828a022c25f886c8783049c052414580720514508428b9c5a19420a2c039085a022c09889d5028a14447cb8a1b095212ac01c85fb092612044f2855b07820c8414589028783008c4fd8a1d007217ec247848909020f0451285d7144215241c78a1708320d9c1fa89248ab700e42168a1b13ca022c09885110926122425582f9095228744fd855f0bde15c44ea8561093e17f42fc848f0ab6244413b88d11255181e72481228ae3127424d84ed09d621e42b845ef811604c401c842d0926122428884ab05f2286c4ea84a9143a27ec4f28561093e17fc2fe848f0ab6242413b88d1124d156e296855a8ac317fc2fe85fb0dd217bc48c8561122d17be24e849b09da13ac72d8571925a28922b0c52d0a56232a2afc9d50bfa17ec764898302420bac328889d11361a3c295827c8ab71924091451190da022a216c9d114350f062fc85fb093612742da81d90b660f9401c89d10f5a384a1ccc6ff0d79022e01c8a1b13a2127424d8a11011621644f28e19125a289409681ad1f0627aa045ca1b0116289401c89d10732384a045ca1b0782022c5108039142212742168915096f25944f5442d87ca0fd41af8a168783286c01c8a11085a0fd41e0442d8072274472783970d5a0d4c1e0c3b1142d022e01c8a1113a212742fe85f90ae215cc2a48397035a285c0458f7f1449022e50b849d093617ec2fc85b30b6a0f940ec808a873300e450889d1093a126c2fd85f90b6616d41f281d90f5a2792197cf1f05a90cb671c818a85e7037c0204145828a270201cc03909360bcc7c88a1a85e7281c01c8a1b0bf2126c2ff8503063225420b8c00501be026a076c0f302b2016a02ec3e5114100e624e85fd0bf2235c01c8171144a03b42fc85fb093a126c2d985b503b2380c50b8a2113960f9472786ad06a61a2c02e855f050b38ec4f5405d804601741f289470bde384c727862f0d5a0d4c1a8839707320e6c2168ebd05ae1ba41968685018a082e38b862482e313a44d98039142e12744f58171037a220c51041bd89d226cc2fe85fb0bae1b3436a8e4f00461bd433986ad0ac20d4c1a7852b10b60d8450e8f0f031905c627489b3093a17f42fc826704c60e5c2b88a210d16175c36682a51d7a1b7417f84f302b204ac25f813a81db127424d85fb0bf224fa045ce5313d501d62eb88c4809f056c705403f88260b8a01cc49b129a127c133825d04aa00fc73989551d8207dc0278039037a01d40b6808b13222822045c8a5115101d624d8e73093e12742fe85f90926123c244826304ba0b8400182fd13e6001401b8035058e009c0d0805700ea12a44838395024e286c2b9832f0516236427588e080eb124c24782c70bf617bc25785110a52237c03a88b48073013c24d894d093e00fc4aa8ec101da0b84249848f093e0b1c12a825d03ee126c73981bd000600e4045888509521442076c04f093600fc249848905fa0b82027c49b129a127c01f89551ce612b40278ec901170974133814f04aa07dc2ff85fd0bf617e413181bd0346222444b88911126225443f84eb144d013e17982e0807f127c001804f0762097412a849b129a0ecc0f985fb0bde123c244826302e200fc1aa82e30c8e383c01c8037004e) (ReplayFast.packedGroup 6 0x1960028119022a1e1c08b877f00ca032c3d280bf0236045412d8045131221dc02940658232045c3bf8261022a096c053805f0f4602040d087948027073c009801512bd004e00c80050782188403e807b04f61a3470d8119022a0064053800504c2096c0098045034220aa009c397003a05dc08d8115129e019402a861705fe0a740094621803200141e0801d0c42098408b825b0eaa25721e0c621022a045c08c887f0fa20f0408b81150f7a1884130811b04b6014c3f28047131a1d560d081950fd5188608d8115022e04644ac801d014a18843de87d1024e014c3aa87e48c43046408a8959014a007408d807b0c42217c415812700a6229c3aac04713151886130825b03410066310811b022a046405287931296003400c89710eaa1e6609380528f27188400a894a8c43046c08a81190e821e1c43e86210f321e4c093878b002e252a441c22f0f5521f608a811910f921fe03e807b0509188608d81150c41017e248848b00bd21f60d680a48c430564023805312e1073e08d8115022e0464003894b039e1d243de877f003a1f44052812700a621f43f241cf800e252c3108131039d1886003800912e6098408d811504b60464310807b014a06843ae882b10be049c02988a710fb011c4b84621800e002443e41cf800e00240e7862110fb25cc129826504c2096c4ba8119034225e40ca87948c4325cc130811b04b601ec00e81a10eb9073e4b9826104b604643c5807b0342217a0e3c2b30556258a041c1cf038e04b200dc6210d1e020c00d827a90f30fe41a9487782ce07c20aac9bf019210f4078415182a209640aa487589ae3d62438c1790666143a436c1c5079e02c471f806a90d70f4c1de4869808e08ac080485d838a15fa42dc3f906a10f661ec83d10549216623d84870649212e1a78e6b04f508e611c84630ade17b2411c31505c1142675e85070a1213841f1482185463af41e982ca9017138c18c82e08fb306d409747d7887617423d9c33d1d320bf23d6c1cb02591e8622f85b10bd11e3e11e824a8eb316dc2de851d0ba51d5e1518ebd03f7116c0fd473d85d609e238cc3f51d1d1ba67c485c48d6b0fd41a8468b888a03c228bc2b304f10d0e1a185168cf705ac0974659887e06a2324c3bb0151191e23385ea8497119c125460183a602922ffc4c7027517f61ce8ec68bf70d6c7b5835e83f70f4c0fd45f985e20ae40d445ef87f6168a2ecc36d04f515c61a886230d6115860f980c88abb0f442aac4610351152626e8f828a0b14142858edf025514e60d680a88a5f1044171451189ca0b8a25fc56b1e5112e61ea859088ef11c423a84770b3608947a944b78766148c1ad44af83aa19ea24bc6b50b8d0f8e23182390ade17a20ebc3e303ae02e2017c497005600bc3ac44978fb200b43a4449389ea1452247c5190a2a12262e884e109033bfc2e9442d8aaa02ba204c5390436129c27085d0865f10e421f835c84d704e40d9812c8047008c797426380463c0a12ec0231e590956011840883db008c0f641fb80461cf20fcc0231d7106f60118eac8353008c24b41a7804609aa047c1e703d62ed2039c1f9049e07ea01cc1a904ae069a011c9d500e627ac0478a1b1c06008c01c851d1c8d01ce4f589e5004601cc2fd85f903b207942db84171395023e0118e7500e61394047403980e6008c27285fb0bf2097412a85b30b6a105c0f8402380e600e425080231ce6023e18c8f91097d008e50d80390046146c51289b30daa19cc510825d04aa07cc131842d144a17f42fc89e513d6079c0de818f0aba2402011c25d04aa07cc51284b7143a17f42fc82631202008c2168349144a26cc24784890a5614b419788ef117a0e4c047890d019d098e2168a25136600e42fe85fb04ba0954240851b03e627944f58a1d03ce124c4f28a25007212044f581e7085a146c50e825d04aa07cc4d985fd04c616647308e59034622ea249c8ff0bfa17e471d86d5035a19cc2bb818d072e14bc385448194361204512442d807228942168a170a46286c240c5d7144110b650b8023007228942fe85f904c6097412a851f03e627944f58a1d03ce24040d1852d11790d3601e885685f302fc401403980e609c401c82f909c6129a197c9cb144a17e42448481142e107449742f985f2286c4f28a2504ba09544f581f303ce22944f28a2513d6079c43d42f9943628944f284dd13d6079c17c81591e950be617f82f885630ac445742f993ca28940f384dd0bfa17e40a1870d0cb206b436e857310e62882158c8b10b3222aa142c8b304f509a622c822f1d75099e11785de833706647bd41459016212c05e88e2823b1054065408b8f66208c060882080e727ac5088039011601cc512811d142e14944f28905143610b40a283e5082a272c0f287ad1e3e39ec3368159139d051601c8073144a047450b8525011609bc70884a6823b27ac4f28073144a051421689d50d96392408e88751c3204f4768414580e6289450885ff0bf239d427082ff0289047604583971d7a0bfc0398a25142217fc2fc811d09c2051625c8504823b2794508842d00e62894709869d01160e5c75e82ff0bf617e443b82d502b20f9409785b7035a0764142407381162844249848909b601cc30082f90336047437485d71442152450b83f504cd047604580730c0227ec01c85ff0bfa132415484cb0262)))) (q (q (ReplayFast.packedGroup 6 0x1d3c0bc884083bf1654123848304a617ac27485e90aae16640ef459f822a045c42180bf10010be608a811705f1166608d81170ab202fc11587470fc60ccc27c87fe8ab3046c08a874f06660cac42084f71071091e08a811702321df405f878483bf091412383f307d204540858117092a09941e782b10d8a12c437685190a1a210405f87fe82271654241825300ce17ac274848b04b6174408d8115021612541328119022614642cf81df107e1d9447b879f11ea23cc2f9820d038a0f3c0bc83330ab2187c316868901ea078e03080d5015d077e08d81150216077c0f1834d017a215442b87530b32214a2cfc11b0216045c08c87fd102a204c3a587811022077c0f185998be607140bc83330d121566377850c82271654241825300ce17a42ab85eb0916096c2e884b10ab2044a2cbc4e90236045c3a588710656204427b880c8ab307ac4f144c3817a10d442b434d822a045c08c8789017a1e02158c5f5038a0f3c1cc8580822713a408d81150216045c08c883f0eca23dc3fe879f11ea17cc21a81c5079e160438187050a9e21c447984f711ca115c19586c480cf122c12d85950ba2046c08a810b022e1254132811901f617c41a68599107e1d9447b87fd0f3e116421a859f0ab205cc0bc817702de1ebc47988630562060428c84c3098a13ec47a88db11ca0f3c00f833100921afc089860b01aa019a2acc1170ffa122c12d85950ba223dc21a820d022a20fc22c822f02321e7c08d87650be2042c24a82650eaa0934344872b0bc2155c3ae88f30a32156447a84c111b60cc41e686868ab3045c3fe848b04b616542e888f7086a165c08a883f08b204643cf811b0eca17c40858559079e23c436283310656236c39b88e5053e280a3aec10b0d121bbc08c879f02361d942488261066621c434384b1079e164447a4755822a20fc22c822f02321e7c08d87650be21244130810b038606ec0e281bf10c6232447a88b70c2223cc19987550b22192c2ab856b11d6178447883bf12ed1d5625884c70a1e236c37683cd0d89184624a8265098614622cfc48b04b616542e88115022e03ec1a685990ffa23dc106883f08b208bc08d87650be2125413284e90a2a23cc276817906660ac408c879f02361d9408a883f02160994129816d0086167c464812710c600740e1806b80d6182c308459f83763bdc080459b877606e4055434d822a045c2cf859b0699166608a81170b320be617c88448ea30e74780470186023abc14a82a905ce1c0477c474987b206a23a0c2a31d7a1aee154839710951ade0a58120838319040e0468d8bd23c5c2f6464b83a215042c9438987060e240d44643837219ea320c2a5066e3af210bc217034118f643c83f91d3918e6171833505c918d6364864a8c4319b4355818d06a206441b0809a8c2f11ac2f445cf89b212622d8c4a106bd15760038ee0892f128424d854b03a2154a197c3350a4a0cbc2928f1b0aba0d72239c3731c1110b61b4835086eb0dd41d1835887830aec25584cc80eb135403a42cf8262133a145c11b022a01520fbc11b022a073e18a805481ff065471e40fd832a063206dc11502321dca032c5850a99017e14582ce80332784156895a802f284c26f8e2e8027124408d8115022e122c08c81cf0032001400987490e821d4400b807d00f61da43ae83950a82151c294876d0ede07141e7820d086a3ba402f80cb0ed602fc06d89c312ae26f431c887f0dfe04cc2c1401782360454009875102321d0408b8749003200140e7825312a63ba400b805f0ed210bc1e480a500ca07dc1e080fd1326116406480ff0ee10f0608d81150ea2045c3a48253017a1d8c07f877108b2003408042498c4e1a020fbc6410c863a1c31380dd049202ba07fc56f0f4101961208243085a037200bc11b022a1d4408b874901961dac05f899280270064002801312a6005400c8005039e045408b81190efe1e1c00b80bf0f4a03fc2178019000a004c0e7899b002e02ec08c81150f0e045c3bf80bf017a1e741e087a508e607dc2d680650f521c7431e86ba83ef046408b877f022a1e1c00b80bb017a1e7412d825303ed11ce130825b091604642948367035626943ca84110a62173c3d443c182321e9408b877f0906122c20f85950b5a1ea435d820d092d005e08c81170efe00640028013039e04544c980cb01fe10bc00b40ff823204543d180d980be029a00bc115022e006400280131326032c00b841504c2096c245811901b214a40d585cf0f2a14c43d440d98026046408b877f01b218ec30586390d6e18d431f8017069204543c3836f08da11cc1e080ff048a01a21e0c115023201143c34017822e045400c80050026264c06480cb02321dfc0e7899b0922120c24589a507221e8c217836701b218f438e80650832005c4cb40658b2a16b43d48063841a171200bc0130232045c3bf81cf00320014248848b07221e8c21780d91d0e26944cd8363022a264c06481d901960f943c3894512a6042c20b89b909ba005c02380630cc211643424017822a045c00c80050026264c0658417019204643c384830236094c4c3805500a60c6403285eb1105004e00c81cf0026005a032c119022a1e1c12986350c7618fc30580ff00c211643d387ab09f616c43234017823204543c381170efe046c03280c90f3a02f44ab8017008a1e2c4c487990149) (q (ReplayFast.packedGroup 6 0x115c195868681ef116413340d784b6122c24440af823201ac3cf811311ea0f3c0e28157022e1ff408d8765022a20fc085825b04ca05e419980d7015e08240a7888e81af04643cf811b0eca045441f80f50456089c43688ab119200740938862815f03dc19981790d0e093406b862b015d03de0bc80f901ee0934048862b03c5044e0ab806b0e7204643cf81170ffa046c3b28115107e019c24882610216096c24581ff0226070c0dd81bf10c6232445b861109d623cc07d833308b206042e9858f095e00f42ab88db086a0f34134418182321e7c08b87fd022a20fc08585290a8214f4475803d085e0f24374415780d61ce408a883f00ce045c12d8495091609942fb85f10be6252447980fb007a16942408518822701ac10081ff022604643cf81170ffa046c3b28115107e019c085825b09160934759862b0e2e0604431801d0d8e23ac0ab85d3007a10d4312418180d608040ff811300ce0602100c739022a20fc08b822f044e03ec27588c883ff045c03587fd022a20fc12d848b040a083445b850d0079060608c879f022e1ff408d8765022a20fc248810b049a3acc315871702ee236c257815711d60f2403e80ae82ef18ac04883cd0561055e294853b007a10d42e2411382361d940bb817910c61844479406b80ce046c08a810b022e0d3408980bd04021cd43a9806b08da11d423883c9078a0f341e7884f10a2212442a815702e603ec0c081ff0d1205dc0bc881f07d2214a0ffc491022a070c0df881f105e150425741818922098408a872b0e3e17742ab858f0a5214ec1f941738922120c13082530ace1644346858e82af045439a8117043e089441984eb01f501ae08a8113017a046c3a9873504020d3403382610216045c12d8173103e00740bb81c303fe03ec03588530bee0ccc0c0821f106613ac42a84b502ae3944036807900f6186441786ff0b0614a40d54157822a045c12d8265004e00a40ab808a8303070c0bb801d049a0604048822280d7046c08a875302161254132851509ee11544268059104e0cac3cd8221128601aa0ffc34d0386046c08a80bd0ea605dc00e82010216125413285f1044a0604344824d01aa1cac048806d08de0ccc2ef885309d214520b9c115022602f408d87530e6a0d34033810b022e096c24581ff02e6090c0dd81c5037e20cc42a882f0c22214c19984eb01f613e42ab856b10a211442ee87290d8a130c286c53d0ba513e608a8117017a1cd427580fb02361d4c19982010922098408586fd0b223ca426188570b6e12c42948a290b8a1c6c38e854f0d8a176c43844eb8922120c13082530ad216443468f2882e7044c05e811502e6088410f8827024e20ca249c5e31445115624a826509f214520b9c113017a07fc08d81150ea6019c085811704b61254245826502e605bc0bc882710a6124c28a83e909d213ec27c8849109a03ec3ac833108aa17442ef84c312ed0fce2e2885682e7044c05e811502e620bc1a6811b0ea6042c0ff82010d02189c344871f04b6122c1f985d30a8e10c442741738216044c05e81ff04021a04313834d00f605cc059443180fa005405943f3822602f403381150986189442b43e9892a099426285188563007c19882498166088e06a806c83ff04542fb85f510a6184442a41738226045405e834d023600543a94113869a098408d81150216045c12d848b04ca04643e3874b0446044c40a85d302e614f429d87ef012e203c0fe81bf00fe0f244a281810fa6184440881790d02189c059801f0bfe20220c0c01d02ee092405941738916096c08b8113102a17442e9851d022a1f1c1118731069a12541328813038a0f3c0b98519102206042d281ff03fa1fbc2a284a683ff045c08d874b066605e41e781c50bea14a4241810b04a61a2438386ef10ba155c2f684e90a19060608b811b0e96099424a8113102a0d3440981c5079e05cc28c881102f217d4245825b0ba2174c28e81150f8e088c033810b0b7a03ec26984e508b2278c0ee86890e56177c2758e35141d05ce08b88130bea122c12d85d10ba614a408a87c70446046c3a587310216125413284b11e2e160c28a8707102205e434481ff029e1f720a2c48304a616943f0868c8227045408b87c70446046c3a5834d092a16fc101811310260ac42db814509620fa40b9816f02f21f743f3881109f206021f4c5bf0b6e0f3c0e285f3022e046c3a581150f8e120c08582530d1219f438386ef0cc616042ab85ed09d2165c742881109ee13e440687e7009205720a2c5bf038a0f3c15885b70be6045c08d874b0906042c24a826504a61464408817906661a2438381450b023a142ab84e90bd9051638f811704ca125428c88110b7e019c08a848b096620242e185c70afa14ac2188a1f101e0514290827f13ba16ea158c0671445044e2df80670226077e2db8a22822716fc248848304c2094c08985ed0bd2163c270851d0b75044e08a811903bd019e241811504a604642ca80670bd2044c0efc5690ace02aa089c0670916096c2ca85d1022a045c08981df018603042ce87cc83bf165424182530bd2155c2f5811b022e167c0ef82b10ab202fc3a3833306561ffc27b87f68563091c1e781c50916096c2ca85d105f217cc1f983e90236042c08b849504ca0ac436284b10e0a14642bf85c10d0e166405f874702f21ffa2ccc11b022a) (ReplayFast.packedGroup 6 0x18b434b85c50a5200743de801f056a09d402587cb0b1e25bc2f185b6809714a408a8119022e1ddc248848b038a14ac0598ed50f8500762948049022a045c396849504ca145428c80d70f9a046c3a181190eee098412d806307d21f2c3d881c50a5a00743db80b300f206aa024c1150232045c3bb83cd079e1ef403187ca808f00ac08a803d0186030408b872d092a099428a851901ae1f3410185f309d2046c3a181190eee019c085846f06560cc43e087bd00d613ec03180fb0f6a1f2c112816f038a3a82015c03d00ce046c08a810b022e096c24a848b04ca091c02387330f761d3c05780490b3e0714015846f06660cac42088390a2a01ac27d848f09d203ec41282f9045a05bc1068ea0805700f412380490b3e0f3c0e280af022a045c02387bb0856046c3a7806702161254132802b01f6113436284790e52187c316804b0a2a13a42ef8245056203e441a801d07d22072025c03d048e01242cf83cf0216045408b80470f7610ac057802b01f611340a2402b807a091c024859f079e07140578115022e011c3dd842b02361d3c085849504ca02ac23c802b0a2a044a015c0af007a091c024859f079e045408b80470f7610ac08580ab08f218b430f86c50e0a071408d874f0e66125413281351072053c28c84550962035c412858305f205bc025852b056201a441d802b1069053e08a8047015e00f412380490b3e0f3c08b87bb0856042c055814588f2071408d81130e9d04d6057803d048e01242cf83cf022a045c02387bb0856042c0558479038a046c3a7806b0227166400a80f98c5a187c12440ab807a01242cf8115022e011c3dd842b0e66091c033844907e20fb4225883d107201ac42080ab01f213f40898a2301eb178c07a4113822a0a7c18988350966283207ac4910906096c24583bd0a4a16ec07a835c81f30f3c08a81170f761ccc241825b0916094c2f685eb0aae15b407b84e50b76129c2e985450a52150c414885d107601ec76940f78906125419083af141502ae0238115007a112c41c806b0b32112441e82470092167c1e781c502361d3c08b87bb0e66120c12d84950916094c25880ab0bda17ac2ab856d0b021c140bb8835053e3d5c27287e10ba616ea055c4b1008e0454420803d022e1eec215811b0e9e1ccc03384e901ae21c417c820b0dc901ae24a826509ee1452024c0af022a011c399803d022e01ac05580490892113441e817301f502be08a80470e66019c08b825b092a122c13285f70be217cc4a4884101f6211428c81450ba502ae08a8047022e1eec399803d048e124413083c9078a0f3441d883d106a05cc07d80630b3200ac05585910b26192c2b5853b105220c417c820700f606fc11486d28157018c2cc811500d6046c3a784b1098e207400e81c300da186432a81348057045408d874f022e1eec24a848b004e00ac1e3883680c71254132806280d7045408d874f092a09941998331108220d4031c4c10a31012601e8115022e011c3dd842b02161b1423c871d0c5a00f408a8117008e1eec215824700ce096c24580490a52174c31282f88093045408d874f022e1eec12d848b00c621142e9853b0a7a20ec41481bf0861011e01e824702360454085811704b6122c08c80bf089e1d1c02380fb0be201243ff833300d617442e987590a521394055859f0a7614f43fc87e9012e10941e4807f0d0a268c75183f706dd02ae245825b00d61744023875909ca126c2e985290236045c01e80bf0e8e01243ff8333022a03ec2f8844f048e12540e283cf015e03e425987f30156045c01e80bf00921ffc2278115008e03ec2f8811b0e8e0ccc245825b00d617443ac8247079e278c269806702161b1439486d501ee1814276814281f3042c506858307ce0e62057c57b0236045c3a387ff0666042c24a848b096213242c187050d8a02ae21384250fea387c3fc406b808e019c0ef405984b6122c27087588093045c023803d017e1cbc033849504ca145428c80d703bd011e08d8117007a02fc3a38115092a099402487ff0a2a115427b87e300b2011c4c74049822e00f405f872f022a0464024806b0156167a035c11b022e02fc3a387e3066617dc227824702160f3c03586830c7e21a2035c11704b6122c214880301f21742024c06b007a02fc241811704a601242f685eb0aae02bc2cf81130852200c07cc5a501f1044e01e8247079e071408d8117017e1d1c19981790bee01ac227810b04b6122c13286870d8a1c142bf85290ba6053c3ef40af822e02fc3978115023202ae27581730155012608d8117017e1d1c19985f70e5e113c123810b09d213fc28087f7009203e4057859f02e61fec1e2861c815f0f3c05740f9822e1cbc12d848b0852109440187f901eb14dc2e940af8236045c3a3833302f217dc248810b092a1b1434186ed0d4a143c18384b109660a5c16487f280d7046c08b803d017e1d1c3978247022a091411780f50456089c07d87e30fe2115427587ff0b3e0ccc00a886c807b045408b806b107e02bc479803d045e08ac07d8455115500f608b806b0ffa045441f8739092a099405788f30a2a146406b803d041a10d427481190f3e044c47a83cf038a055c08d876500ce042c07c80fb08b2177c394872b0d8a1a24195816f11ca13ec45540f9892a099428a811b0eca045441f810b08aa13dc45588e502de))) (q (q (ReplayFast.packedGroup 6 0x1b5227bce971d4910a621484ad095637ba276c1591de913ae17f805a898707941f8866f1c8113061b48f84897f003c55b44b589be12ce1fb84991c6a3974257c29b0ba907f672e81fc892734b42548d36891f338c2548cde88e311c46f04489983212a460844819ba212a46ea44799dd6112223bccbf095a338a23acd7909523602239c4ad163511c62548de488df06746c0446d8372392a22ac197032a2f72228c0c7089f18cc338424983320922226c65308910b9620b82e48897003c5294449832a048a0a0c00f158104f60a1813d028110d60ac8066886315ec25d442b801e2a0a214cda70952368a213cd0918da07946a944259a0613646d24423832a07f20e4c12f039204aa210c18307a910260f5863c87e7003c56543f183ca05021f6c0970322048a1f4c9f707cf37e426e8d3487c735fc26c8cf487ab04ac09781b102750f3e0078a78879b06e4096429d8d260a721e4c2ad0bb10f1e36a865311f50f1623d848706410e661b3836917f50e5622e8f6a86df19441a6c68f1c5a1c8c13c43338d1e3974198cf3704f50cbe0d1821901290a161598284865b3b34035428582660a12195c0d301890c1e15584dd1f090be6098812285eb0f8416542f389b21b5215ace4b035a2182131c23d0ae5044e1778112844f089c13142438462090a134c49d04d10ac632981591d6a048a134c3a107b20d6a05ac0b5014204b4133c12f02f604ea126c1e504971b5471d86051d1109260f2818c848f0b9431c8554848b06c4300812c848708cc097422d88f611f41ca4227890e12341ca42258afa22ea049c119022e024a102c20516ba06545c3422387420afc15242218246087e196864e841708f42f54209893a126c10e81f90b69081e329867303c508160cb819d16a9080e0cb81e284030fdc0f28e5e83ff0fdc16941fd8ca219c40f1c12302623d440c541df87420a920b7c16f0549077615f81c5874e0a920e1c38f07ba024a0a9c4d702a506fe21b843f05c506ee26f82d483572e5426f8b7e83032d6426f8b5282f3001404c415389321a3c0b7815282ef1d5c17240ab882202ac19782e482e710dc0d4416f872e1c2a0abce490cd239020a9cf5504f5053e5d384db172905161fa84db1cad04d60f483f91ca5044e17a81a88223107400e410b83d20fe472f40fb86260a8c75e82e103f60b9207cc3e505ce0b8a07bc4d70e0103d626e866081af137c37540cd856e17e2061c5f50221030628f8f1c816712b4004838d1d5d02c61618472815f001417940ab89ca14ba048c23f0c2d022e1ea84be80db111c39f406b856609ea034c42308f61082033c1b9025d018e322810080c310d42e44059829639ba025c5bb0b6e1484125404989aa1b7a023c1e702b221ea022c5d70ac9007608a8117019a00744e4403d808a2622016c4a90b0a132a015c9df05a5007e1fa8e2a803b1244130811b022a042c08b825b09160464033803d0056030c06087770e8600743e485f702f20ccc00f802d09d2011c07d8059044a17442ef87cd0e4a1c9c390842904061c5c2a786830b8a143c1e785290962164c3e54047805a13a400f8117007a00ac061811b022a03043a1801d0f920ccc2fb872d0216096c2458047009221c437686c5085210943e687c30ba2174c2d28536809300f401580c3018200b400f8117022a00743e48067092612c40238117023604543a1833302f217dc08c8777092209842c887cb038a12cc3de8049022e046c08a8743023200543bb4049822e046c08a874302321ddc0858495091602c431486270c161af40368427084a009c3df83c70f8500b6033825b091600b42e981df022e00f401580c3022a0304245825b0ba61f341018429003e046c3a1801d0f920ccc2fb80670216011c34287170b8d011e08b81150e5a04643bb83c5079e1f140b987ca805b007c08b803d0056030c08d811501821d0c00e87c9066605e42fb872d02321ddc033810b0a5200b43e684290406171438e86c507920f141e787c30f8a1f2c2a081730f6e03ec0df8476805b007c08b803d0056030c08d811501821d0c00e87c9066605e42fb872d02321ddc085825b0916174428e802d0a7a151c2a287cb0f86129c0e283cf084a169436280fb044a09340ee89e2805b122c12d85d1003e045c01e802b0186046c08a80c10e8600743e481790bee04643bb80670216125413282530f6e07f40df804701f61d6411284e5049a1a24048872b0bbe13b43da816d0086018401382fb02a61efc016808a808f045c08a87b70916096c2e8872d02321ddc2d285370f86025c03f89ac803f00f401580c3022e0454060872d02321ddc241825b0916094c224844d07e20fb422587c501f61f0400f85ed0bd615bc2b680f70f72139425385bb0ba6150c2a287c30f6e025c03f81871331007e08b803d0056030406181150e5a096c245801f040607f43e687b70ba61514204401f805600f406180c1022a045c22680fb08961f0428087b5044213f427481190eee1cb422487c502e61f2c0e2811b0e8600743e4833302f2042c74284b30f7a0a7c07a83e3025d007601e802b0182030c08a8117092a099428a801d089a112c07d84f70f81007601e802b018603040248047022a045c396849504ca145428c80d70f9a080c21485f30962046c3a181190eee019c248826102161b1423c86bd0e3a) (ReplayFast.packedGroup 6 0x544cf89b1022a046405280a7055e06b41cb808b136a26540cb850d0316266c33586f512d2269c11082bb09560b3a00ac0150076285408a81170232029405381ad072e062c3388e5d06a60f94065401584b609840d2848b09220e4c50a811b022a00544e289cd03320dac3af882d0ac207dc01e4015942a005401dc199032a275a00ac25b04c2069424584910726046c08b8119017a0da41b589fd12da00ec3bd80150e8900ee241811b022a045c245811900fa03543c18985017e00ec20d8796817b045408b87ed105a02fc05e8e5e8eaf18dc27285608223120c088459b8906045408b848b003a032420d42af822a04642cd41c7855e071c4f8475589be04fa32ac011001e253a157c1c713ea0abc4af45618906096c24582530ca9047608a811704b6094c08e85608ea7136477d474f9c6204fa32ac1f10ca91d2e0dc83bc838f071c4b382ad13fd0c86241811b022a1254029805502d60c823a4c3e51c550e2e0f8801c870b0e141c581a88b2305ec097823b034d12e62c884b907b60d6a0bdc12d02f604ba3a3c18300ed1d0e0f581e7184d08de11b80a88d2f1d0c63786971b591d0e3a18db907f631c23a1c3f707ea31ea223c4470ba51d0610c80f086f30de439543f183ca3c8c1f8457186d615c404245eb86d617aa370c8730bae1b820b4c1690fb11cfe39f874107ee0fe46ce47419b420fec6ca473f98da319c1fa8c6489f713ec61d8c2f07ea30b227dce9f07f60fe466843278e920c9a19cc33909f63d9239bc43905ae107a39ac439083d1b862d1870f0dc11cce24284188e631a6c397c6dd10e51cb661c85d7186903be22380ee8e57147c1ae458d87be16320e8c51d0aa6152c1ef81d10b211ca61d380b901490f4621b83d108b606a2393c7271d5d0b4e17582d28e4f0a540fd835c8e4b118419246599d5e0a441e886588e470af47a084c8888b18e422282fc883b0cdc20e420984b20822390c4dd1ed916762aa859c8157139405540658952019204ec4dd0139140e26e85028e3f037c064471d882e1bc2189c31305451c6e26c82f30c0a0fc2383c4df1d211c1613884e51dfd1a460f2886481f31ac434880f88e0713740a1470184e2000a032c51b00c91a5626b830109321c2c34a8ef904ee182202cc4d900b11bfe0078a808dfb003c56646fb801e2a3a37cc4df19a51bbe0078a708ddb07f421646eb89ae12ca374c2ab073a212a094c6cb1c7639240d6812902411516272854485cb139417246e589b2370236fc369053105161b481448da706dc0b3812e8da304bc2b9857508c6082a363c4cf030a1452362c39d19d51b0e0078ad48d7f003c548452d873a01d206ec52d01b904a609881288d7b07a473344e389c6145214cc6cb0e16388c14c46b98d7236c426f8d168d73137426d8d0a8d4b1a946e584d91a2d1a9626e84d51a211a8e1ce83011d8d1a5e1fc8db08d270e7443c84db0da11a366c284e51acd1a2623185e48d0b0fdc35886a31d9d1a062eb80f48cfb0d1416545ed801a2b122e3c5c71dc908fe11f85ec8cdf136c0fa466596f2003453f45638dea158a2ffc4d50bfd16665b4800d14e114361b385990a19198e1888ebc8cc32a240068b7e8b3b167468d451987ea011428c83528cab106c00e464f83ce384c74685488b6b06540c586730b69192e3258d2b09aa349a325c4dd09b237aa1c7c491071d18ee31d8d1909b634aa31dc4dd09be373a1c7c48b071e14ea316c14b0d6e39b41f8462b89ba13646fc461f8c3e280469d46298c4a189e26d84d71bf118966ec84d51ba5187e26e84df1bb118660f48d3a8c2f100c171401785d6052c00b4431832210c42a8433186ce0cc2308c4f10b45182e1fa81e71cf5157e0cb8606873f1ae41cf41f587ea157c7bf411184a6122c12d81f5022117ae0cc810a827b079c09e444988c617aa10fc21f0891181e10386d48c0307ac48a4509862a3af218fc31f1d62108428484c5054517fe72786f900891076243847f067a107416f45f78a3617da2f0c1e9031d0b662f0810105b21caa2fcc3690e8117de2c285508be70fec16945f196e6003453b45e98aa215342e583908bc70af428a4113822606a42efc40305bd177611a85ec8bb7110c17e4509863e05ac284867a8ba3154c2a581d1097103ee27180fa8b93066466545c78cd21b0c29a45c5801a2a6211ec23d0a02191a2e1c4df03ca0fdc74883971d7a0bfc06b8ed91cf517061d782a48b7b003453d45b586d214322d2c24d1855167e126859d89b2374a2ccc6530ce6080a2cbc1310c0d165626b86d48b07137c1264581973e12a45d1457f826611222b7c083034115b60ad8e068ad736ec2548dc28ad30c7418781a88acf0c7475e4565869a126223cc19508f115660ca84df08f1153e1fb84d70a9d1146228818e884709f4211455589ae137c69a454f8a8e397479e8e3482df135c0b7431b86363af22a3c4d70931151620b82e28a8339742e7453d89b205ba29dc11904b6045c13081a3012d14be26c824c8a5b199431d452b83ce063a210c2a7063e05ac33d8eb108423dda28cce5d0df5143e74e835082ef07dc0bb450d8d621a44198427d86d20cca0b7c36902de130207cc27d01f20d420b7c2a902dd13fe0f48d16874b0afc1d282a482ef208c18a817689fb0dac1a844f9801e2a5223cc6d51ef6194c23c444d889a)) (q (ReplayFast.packedGroup 6 0x131c11d85770a02022a0d9c1b70366069a370c4d50dc10cc63478e5d06611c2e291835e8c8f02740f5846e81173de41dd808b0c8e15da17dc5cb05f5099615d82648b5b11f424288ac809b08ac026457587ea23f2176c5ad0fad075e17681a8811306e42ba80a90112075a308c5230c2115ce1be872a88930c2477e42358aea15cc11a84488db312ac19346bd86be0d74345c3ab06ee06a21a2ce790a690cde24d84a10aa1015619b834500a90b1618582e084cb12ac15282a3058a12ac1324111895a0df428f828d02223aba33fc49d06b503c676289bf042603c214bc4db052d19ae26f8a888cb31b4c0bd81a68cab059c3ec441f88b6107a1d4c0a5075202e231ac52504e63a2a181c303102e0a520b2c10302ca069c0f68f1282cb059403780528c230ebc301c35f0bc70d6c75e864108ba10dc1ec81a88ba7117419a81a8899f133c2f184ca84cb118413245c1857617020f1c19503c516d64fb8e4e8b37343c2c9c00f15111646272863684c33bcc2dc82bb08c209822b4c0d10196084c3454561832e052c712429182961d52130c00905223abc19a82608677139428e860e85970a9405380b70595068e029833b00b502661ad8095816a026404a808303450cbe1978098834708640d144f18c6a12ea16cc1ed0b75093e24e83b3038e12da026c459009a13c416c416d849e09640b644c5857616e477981dd08c20c2410f81a905e20a321f7c45d06490e3e0ca8199186d0c8e576838f15f9058e1bb856706b2121c242847b053e15842ae835d098a128417183c50646058c33d816b07dd15861bb85608acf0a342b0c49d06b914fe2558e55078207547788ef2898b0b2414641c387a606a2000c27304da00040e1809a841b147c1c0835a80c308340304343830a13141a1453b824e1332163c567058d01f61d8835880f701ec3c6807d110101ee040807b0f2114de05c81a9039611840564531867a06a228accc71a1e13460a58b208987083c11981a6897b38e4356870f031a0d4429885a0861b0c3411181a907560c6a19dc33b0e8d096e31c83b101f60c541888359037e096a24ac3f509be079c38c83510d56385c74086110285124630282f286ab0d542a9448b83d207945484237846e0422241cbbf032a3172237c65f0c66031220dc41b032a06746be441b9826065c5f3441188220654237441197d2065c60c43dd97de065c61043d186d22eea1cac38f162e079457e438f83d6079c577438b820603221c4cc33070b2bdc0a58c46864f00241bf80128643117475e411d814e02b41ee811c8627040c053423d9d823e541d8802303ba11741578641080206a2105c1b907763af4152812f025a082c0e084c7011608f42bb420b88fa0f7c04585770a02082a07ac1eb01e90b4631b85d2859f0b3c54e819d14990b3e0cb819514ad0b1619a82c105210abe1ad839506bd0a5e1fa8e34851732140f38c54850f13940bb401380260d6a0b9c49d1f2a0ec40b9401380261c9a132c0130cb109860098384848f004c123425d80260f4212dc013064d095600985908227004c0894253802615a2055c013015503ee00980fa843f004c1c441fb802607ea066c0130199008e009802283ef004c12e41f1802609520f6c01303d906f600981bc8353004c0d441a78026069a0b9c0131d7a1174320835b04d205ca0e3c1b9025a15d425e81d50a7e0f6c2c9402b89b60fd40154105820a3d720d2c103117e0536053811d839602e208dc26d095a19fa08cc78f0b65045e1808912822b155416840db8296180c35b40d989b627b205fc14b0985024e0ec8914811714842ba407f832e088201ec369109500be26b86d880530da43854013802627a200ec7d50ef201fc3ed40198296206200ac14b1c6d004e009801501b6280a009c01504e6000c24a8491007a005406d8019058a0074241811b022a096c13286550642015408e84110e6e071c0098029004e0532014c0130236045c01788070ece00a444c4019802a036c01e801d0126045408c80a51dd20d541ab808b035a124424a8411017e009c1638013001e257c4b78549003102fe139800b0a7612a425382db05161952049c01504c2045c12d8119017e02541c081a3012502fe00a803d01b612441308115092a099408c82c7017e12dc05281ad0caa0364093816b0a2a133426884a90b1d0366095813113a602f44d640bf803a00f408a811901b1007612d801d04a607c408a8117019502f60ca821e807b00f400a80db04e6045412d82530232029400181ad0012001c04580bd0ce202fc1c54111850e0d7205fc63307ca1044007895712a6252c35e896e817b062c0c781d9003a104405e8195137207a44c940bd84c2096c132825313b607a44de408b8642195201ec11d002b005414b803c802b280c00a8a15022a046405280a7035a0e5c05e89f9142a022c08a8119014a06b44d685b513a502f608a8117017a03244d480ca817b1d5c088408b802a28542488115022e125408c803d04de029405382af035a0e5c0458361071a0d3c3588673031e0764064859b02221c14272851d059614dc1898f2a8117045408b825b04a6046404b8191031619c472e835307ca007406581f0807b1244241811502323ba401dc74b0149005650a8117023200541c78009012a024c1b08191022a046405280a7035a0e5c3b04015942a) (ReplayFast.packedGroup 6 0x19ec7b043ab8a9606842e943a1875e0eac1d084ad06fa0b2419a81a88bc7147c2f183c28c070ec4301470383ce1c0a158c4d500920ac436a423d8a3e08f2307c4a90c1d1d8e1b083e500f91ba60958f6500590ffe0078a5c86f30ffc1bc45db96c2003452e42e385c618e42ed41c388b6070a345c3011f1519fe51c8aa505d62ada2f2c14b0e41119e23385e48ceb191411746638c7e08ba328cc79001e29b22d8c00f091515ae0a58b10846f08dc05344bd897a15ac30c8c468ad7079c0f28c92897b33d46c281eb18b1124e25e8e4e867b3bcc2dc839705fe036210ec3b10299072e05c81cb1ced03be10e80ee85bb0eec056403f8ad600fa157c5b1007d0a860f4818c852b0c2c3b1427f876200241bf867f052909a6134827e83e30ddc34581f108160abc150426986e60ae4134828c84ff09fc22482dd07fa0c44249427f861212841ad837306ee0a9415b8663035105360a680ac847710fc19e827f057208ec1ac461586be0dfc21c845d1d6d10fe21c843f06b116060c18341006a01da27fc58119de13fc62045818c2a16040f58d608c2b314c0f38c7a8c270354323435f86fe0d62116c35f06b2147c116458183d2079468b456b89420d722b3c6750ba10c262b583ab0742075c184829f0d160ff42b3456b9dfa0eac1d081d707fa0b7a16ec44907fa0b722aecb350296336a2a6cde70bae37a2298c0070e010b26256851f0ba210ec2b9428f835214c414784ab05910a3e0038377051d14c61bb855c8727121c2468393066b0adc14683351df9145e15d84ab09910cae195809a85e30aec08841d785e2075a24fcd530bae353a249c1630351123e7ad8866891316e40ee825289030b9c00f447583d613741fc88c4880f056428143fd880e0ff2213c42708ea07ac0f38c5088eb3a6c61f44738266196a238c14b0049110e3ab8b7487d7003453e438785463af41db853086db0bcc13cc14b0ca61814710403188420aec753402182960bac148865f0cae18543478e49006209e40108120866314742e6854c8643003454242d19b1e0e641b68db6838f08440d34173876e0c82012c0251621030e0078a3080f70bfc061402595fe28e40e381d9004a127c006800f160a2b7c590817303ca01ec59a8af7165a000c08189bf09be09141f28e7116360fac0048eed035a0e52159c3310b9d071e1688adf160a0acc3348e490ce60e1c57f81c7024604c4096812b1d6206b40ac8b4309b21c321c3c4b105e62d0c210838716410fae1688b0515be19a47248673004a2bfc0cb812302620bcc7588b4285a3003451c42b3804a390457f402588e200945a2407b893a126c0ec81e503ce2bdc5a48545082e18e42dd80cf043a110c03d82fc838f2bfc0cb801a81870564433402594720b440c88aff095209d4588819515d2071c1c38b21004a0e5c0e082a50c8202dc1ef82cb012e0f2c10e80ef0206003456f4025870e2c842948a39003612a401285170d1e00345828adf0b9e11ca012c38702e62cd4294801b14720acc57f8b1110960d941b18b2105a20654099898112fe12a424d800d08ea2c1456f86130ca605dc2108edd165a2d0c2ce814705d2173c3658e5d0d820d4c25d83eb018625840124387801e28e20e3c52914720b4457f8b11032a2ba400d82b3095209d41b0838707022cd442583970382071c59086e9168d0b462948aff00360b440078b210ca611d6254800d160a2b7c179847388422d0a238c473168905ce0b98b2088530e74473430380120dfc18141e3832e137c303401b8b02120424784930036194432f81e30eda1d920f1c49f00060014244801b0ce219440f1848e80371d9c2c08481091e10a424f876f05d61d940018005091211d40ca801b001e0da4238856a8edf1a3c3b385810902124c26f8429069a09e4156856a8edb1adc3b5ce1d05210dbe17584df06de0d34098865f02560564148436f89be0bac1b786b683c7078c23a447182e611c23b4c49b06d203e22c0c5810ecf2b2c2548ac68ecb2d142548b3c8b03126c006800f0b0205dc2b5436d86da2fd20abc15707b50c16182815b1cf51d8e18b81a88ebf00345b541df8572077a3aec5c319511d5e0068a7883a7074c3d6475385ee35dc1fd8d6285ef0fdc1fc8d6e82db05b41ea428f85ee0a3a3a7c00d155d1d2e128813a888f08742234729833a0162342c4df013a181434246c794ea00345b644c98d8e13221fec3fd03510f6e0cb82d0839b15342a983db03990e5639480ac86470e541918b0103d22c1a39bc1610366196238cc1b9015916b6004837f1c110b460998122858f11fc163407b89360b4200ec07b0039007e26d801e820b11fc08244c589b61c6212bc4ab0989071e24e81c68413095c104445989b627ba117c22f08b111ae2d6846a84c312ac13045f788ba1cda2e9c4a90bed0bb610a82ec88d710e42e9423f88d608fa2f4c51d0bd1152e2c2851b0952152c10d85f68e8f0bcc30287528e8b09b4734446f83ca11bc0a1472796fe2dd40a58ade88b31164080470f89be1d3a306c5c917b114062808d5d0c1a32ba341c00f15a517761758ade8b932f2c0a58ae88aef31041ce8c428a0314040ca819717f514062e48bc6898f04741ad41f183e23c6a1cfc39f0d05118e23185dc88171af411dc40b035106de200837b06b1022e4dd8f79077606e403383cd015a))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0dc8f7905ba11a47b34013803e194400f8c7d00be152c0098023022a00e42a5833080730d246138c3b186e1d0c27d84928047004c02f801f18fa152c011803907fe028470986d51c2e19cc04a82f10132054c19f40998162317204ac3ff0daa19cc7098e170eda0254642815319010256004809906fe127439d809505ce1d241af40a198fa008c02f854b003e004c01c83ff01420c34058ce130daa0bc470b86530ce602c40a9c19703ce24dc76c818881632ed44378e1515dd02860118c7d00be152c00f801300720ffc145802300123c542558c7d00be152c00f801300720dfc2d680b10e760cbc16082e71c2638ac70b83e506be0eb4050828f025e05641c48754807330946218c41187a126423c8e2d1766002404c837f0942127439d83031d5e0b9c5b18e2b0c1221d41f282ff18920d7c0b58f270129004e02f801f18fa152c011803900261d1424c8e5d0eda11e45db87651781047e0078a468027017c00f802300260b243bd40138072008c02f8c7d0a961d140098c5508f22ee2009c0230e8a3c5401184ad00be01cc28f80c106fa116439580130582070c0fd843b087a001c2a98567042e04ac0be838915ee12f440d403987fe007e63e805f0a96008c00f8c39189a317c01c8c95032e0c9a01ccc9703ce30e407b8c8314da0cf464481330cb6052c14c401f98fa017c2a580230072007c6198c47023e0bc419e8202823f152c03c826102a60a5c74181b2803f00e402f8c7d0a96008c08f82cb003e07d4178cbc108f2318200fc4ad0a9601e4130838d0e760b9c00f815394de322c0998f6f02a50b2e2a58c4f187a120409ec4791765047e011805f00720d24034807318fa309461d84fb14ba1d0c09e80310ee500e602f8c7d0a96008c1658039023e0bc4145c28b18aa391464042f198fa0ec42fb8ec103be19040a682ff08d206a41bb8225924201f208fcc4307623c8477982a9023d00e663e802300be0b2c0398c2f184a309c61d8c3707623c842fb87431de6163401c8bb118620e3c11242cb8a9603dc6218c8518aa384c70b8048822b0d242a585771efe313a07bc2f10741017e0118c7d00be045407b8c908533385457d40f787fe316407b8bbb032a0b2a07bc4cf07fe0a6400484ad1e160e346468c73073a03da19fc4830c0d0cc63b6855f06190c9e3038c38822b31f46198c590046045464781970597133c3034115899e045423c8bba822b3c2c25684cf04c202cc1c682b90e76074470982e70b961a7408a82ff070d080e10186d50ca60b2c193819d06d60d12193cbb507b6291a165cc570836181a101cc5d14d6321c5df8133089906ce36686d50d92194c33982cb040606ca165ca6b190e04cc7b787348367298462b857d026612ea08fcc3d1896297c622857d07b604cc278405f804631f40d98c7f00be316426782991865026600486d906fe026202fc52504da12b41be8f0b0c6e0de40608573064e000c1d683a307ca16a400381a9092e17442a98389058206440d0828d04b20b9c19f84cd0262133c6198c8d023e0c0402f41b3836631ca14cc55f191d06ce1e08c7e805b14840168585095204dc19881b280471ddc011417982c23c1a05ac3010d2a0a641a58e34804730cc6398c69004602d463e854b093239741a682eb06660da43b3815395fa18545e040b5804631f40a984cf09320d341758af718b2181c1998191032a0d845dd8179016a02dc0e04153804609bc63e8c590a1a323c78b8c8d02a60da42678499069a2eec175861515ed04f661d872d0d4223e417f86891d79008e63f813d0045093e23c8c58827b0ecc1274023804631fa024c4db0279008e6488c690ef231f401183af1866152c36a865309321a3c30183b11e42171c28f86410552312c02485d918922ecc21081690636042416543af8a4a180c3bc430d98ee003c53542f986020ac2011c0230ef108f663d800f14dd008e63f8c9118d2008c6198c7d05f208f462c8c8d061a11ec62383af191e12f40cb81891d823c8433882ff05521df21d7c1ad025e0ebc73b42f998fa13a427382f90a3e183a3bec68f1c5a09ec3b181ba85f3152c36a86530b8e01266278c4b187a01240cb82f88ef731c40078a648047008c3bccc730eef003c5334773801a2d82350c4db0d4206ea3b8c301052d1dbe32985948e6b385457c4367832e0d9c72f418b832a062a1ffc3ff185518560028eaa890312b41c684810e7517de13f826d07621854760445986fa0444060828d08b61cd2178c2bb09560df417885b90bee0a3220fc30108b10b261be80c10ae60b2420f476d98a6003c53041f7866a07da1d0c3a101811d9e14b82ff1e763e02360c4db0d811d961ce8f808e170a941cb8f808d830e747bf45e385d620122e3c4991c5a3b041d882ff054a06ec15483e51f0a0d8403e45af9882003c52f454b89b6137c62744f58762178a267c4df188d0f0629286028047008c63f43b586d606642e343398b0a146c2558ef304c61c8c13583b5026e06cc10f854a84c716e40958339078106ce0d981a704c604ba016c02d025505fe09883cc805b146c01685850952183c0bf84f5099d10c636a86cb1f0a194c36083610862048a024c12b025a05640d680490eb617fa2bcc2bb1375117e0ca83690ec1093e2918273096e06e4127870b0af2129c22f85af1ed50f2676683c8875f) (q (ReplayFast.packedGroup 6 0x7840c38e5d06660d3432986c90dea06440c9836506c60ba413b8c1102663b7425d81470af617d460e8361183226ac28e83370d0e0e6c141435b854e06dc211826f1db62f62153c2a704de0d6c76d838189be11e45f8435b84de2dec2108d0509ae3b6c12d42a7801a066615381990cd60d5e16684990cfe0d320ccca83033228ca153c1b704de3b6c1ab84231496137c1534357950615645274341954e108c52a42a7854e0ac62118a52854f11e4527427f883210f4064406d80da154a0d1c1a3025506de03e8cdb036e09fc03e8e150aba137c27b8745181509fe0db84df00fa09bc6cf836f166a3b6c0e0427b829613da129c583002508961588ac2841b003403e8ac083bf1dbc2bf41c188f2302a0dbc07d1a49066626f80be82c73a5c2b0411d872e243a083c2eb09be1264423868f05fe235439e40f783ce2452060c14b0e8d00ae1fa82eb0d323cd401540bf8daa3dbc302876a817707a447e40a78abe34a203ec3b1020e142405380f700fa31f2053c3b1020e0c4c75e82a50c820c741f081b7035101f605d80f70782041c1d882a700fa030477985f7014e35bc6588d6b1ad2359454a8be509aa04cc1e340a7817617dc053826f020e000c07983b10182385407b83c1054e3af415281df04a601441408625017e04bc0b181e9035a0f94228407d820e18441e0820d01ee0ec4153826f03823b0417f807d1ade35b46588d6b1ad20ac41c3819d1db62f9203ec20d023a0f0408383b1054e03dc3128f151e420aa40ee861104de3e141b0807d07ca089476d80b90a720662112c625017e193c10ec1e91a3a2454690411d81ee0f0408383b1054e0e3c65e40a7876209bc053821d023a0f5c03e40f781ee0ec408383c1054e189c13d420d87820ec4083851f078608341ad81731ed6040c08e40f78682041c1d882a70c220f0416680f703ba3b0412981b7002609fc78a822484ff354c6a78d5104fe33b20dbc1b70349089676082ff020e094c1e083b1054e189c11283c1020e0ec41538627034a02e4213871301510d0616681c1020e0f041d882a70c4e3af40ef82ff04a610fc490816283830ec40838ebd054a070418e848507b20f8418986d6817f33646918ddf017e2cca11dc1eb01b507c67058e3502b213aa074c0e9019d03de0f880f684470d0417e41118a3e0e0425c83ca81ef041c111830f05763bcc22080f704760d5c08840f781ee11060838223061e097c2dc443b8d12119c75e441b89be13746b743fd8bae17ba1f7c5491b550e7e26f862486e70dcc5a4437983b2092a192c1590ab50c461758774861313a426b862484d30fec48a425b99362f4423c8cec833338ec7bd825b03ce2f540cc8d1e84b7377c0cd8c08829f02f46034107829e096c083814e84b70c2413482a51d7a0c44066422d83d615b20f1c4550c0d053e0f1822d01f6359c0f1822d01f6096c5b883c109ea053c1cf4321801a2afa12dc22d04b60f7407d81e30641096e11680fb03c600341e08abe845b096c1d8826f0459013e26a804e84b70ec430186411e423b04250831104b6104c1bc83fc845b180c3208ec107de0c9403e8469128208b21f7c3571d7a19041f7440b832a0a82027c1e7009d100626e8ed687ff193c5b443dd89ba193a1d0c4dd07410f6e26c836c875f11e45ab43a18296392c0d68720873f157c5cb438f9b32367427a84d503d239146cd4387961a35bc6b48cf109aa0db21bfc4d50c9d0dee0bd812d0e963d8a0dec4df1a05041e08381bc863707a41fd8450820f0ec418d8106837b0ec43208f211d82041c0ef81bd10b211a42fb8537014d08de26f84db1955072e269801b094d041e7608f210762077c0de82370bee072c08380b882db09640b6437987c208da1b9c2eb0ac9078e1e081e3170a0b3427a814f06e62de42af8bae86e713d47098e1700922e042af8b6883c7078c006837704f63b0417f8f21059a2a845498e13037a1a741b9437789be136c67e41e3801a0ddc27a8a7f15ae078c548437789b613d43278a710abe2a321b9c913002509ee24c8e2d0d1e0ec41528ec105520bfc13d876305a90b1e23e82c684b7096c76042af88260aba1afc4db0be50436086861c84bf14fc28b8f1104be163a1a5c00d14e909fe1fd86008477102c20086bc837b0ec40ef823b04fe087423481bc869306541ee422586f608920dec1bd0802058a187c30f1df90cae1958aa285eb0eec4dd83130c820f8417a874503490d1620a8f5f06070c9c181433f980a185459740d787ee079434880d709da1142198ce1514710cbe1df839e850b06541b482848657385451a432780060234762430d9c2a0c0e762844101e1080e70a82bb0206122420285691d8a110410142f18206123a16ec1d90d9d0b2e2d984630b75067e1b0819e858314743074299873a1c22147c3e5127907de0b88f390de100be180802e83e3149477784ab0b820aec27081f706fa0dcc29f81f10a263c442dc428b9c2e188210bc4e11ddd080e255828c83f70aec76541f5801202c20eac19d0ae1071613884170a8a06ce00180371d8906262908eee82fb1d14078415380121c0208ac54505ca0c440eb80cd0389042626c8c5a820f094408440b186c20d2c19540a1801e28da04cc0050e01025671681ba80bf1b440ea813a8047146c0114039820e17ea011c5850da1004e0098779003f) (ReplayFast.packedGroup 6 0x32a20f7c06d00460b3405f807b861e385408181a305e209140ac831d072a06b438681d904fe26fa011c06d079e2f1c6578c9d079e3314667849506d6332c1e78ccf03ce33141fa830516de008c66681ef00f61a02036c06d04bd033632780cc857b0da45a8425f817e199412f82bb8ebe29ca12fc64f0b31095e2dc844904ae15e40ee825e84a309c400184491d7a0a8c1d383b70502177c0d440cd99ba330429e8bcc80db01b40668cd1179232f41b483cf1986094466c40cd819a0c5475e81c3054509b65e18ca1007a326a0e1c2710206029402a8403038509461998f92819b0f3c12880bf019909466678cdd19822f3418a85f880db02fc1e7806d1986327c6588cd903ce3854081824503463d3c1ca406d817e0f3c03684a102ee333c066ccaf0c9e3272036c0bf079e385403682c104da0c541518251019a177c15e426d995e327428081e70a2a3c92036c3cf0582385405f806d0806103415e8caf193a14540f38861035a008c132406d858212b470a826d057632bc64e851503ce3c940c88ec5060601b2160ce15199e0c5422482f0857b0c5422482a3057206a215dc3150546094406682de856f0fec49e425585de0b12054c7190152074c12a42af883205f2156c3f903d214b2153c45b083212141de429788c204120e8c1ad04c906ce77781d10a4d039e13583aa811309cc0448002807f039c0d9803e851f0a3c13d40a58006040c4df8ec50066084c0f9800b0462021c05241fb8bae0fec0fd427b937e3b14123c2130487090c0f9423384e60d1201fc2730826040c2b48303007d00ce08189bf1d8a084c01981f30466014a073c2730826039c76240898a460ecc04484b6836709cc20983031d8a0dd41ac835d01c6128412340e78366039c15782df07460a52133c2e500a2151420b856884cb040c7a188be84c70ab426042519c2a04120fdc1eb0d4107be0f385d70d41017e0be8487078a0bc2011c51b0046019c0dc83cd02c2017a0edc1b9117d0746256848d0586072e2c484c88077040c05c814d00760c5c1de403b82060694082803a804706e40114045873a01120c0c3e10625055e2eb8474817f02fc67484d9195502fe26e84d5194d00c60038027006101262a38e5d0ecd00c60dc8648804f074c0dc82670799001e059800709be34e2003c025004e09940038261016606dc018833d18462d3c13d8d44806306dc01280b3004e0b340fd801303b60034132800705760a8c17f8ef3072e09844f383e504c6080c5728bad02c62e0a013c0270166012401284df09ae00c40068ba4806300c469f404982ae02fc0ab80b3004a1b543028745184601245ef415788f2009405980270abe1d1415b8c148167012c05980bf859a187c23c40b380960b34059861f009600940db826f02ae193c05f8e691c2a2baa0abc2cd1e7e004c1538be116a60a5c70a830f06ad02ce00680268097009c0258195004a06dc303820709a6137c26b86b10de618dc00680b306d63c0429a83971de6055a059cb81006234f2025c027004a0b340258261016600342af818109be135c0188bda816700941308ef30b720bfc1cb82bb036e0af40f7404b804e009402580b30abe137c26b800d02af2df40188d2e8167012c608804b016634c413784df017e3b6c5a040b3804a06dc166826f095a1474059838d0c6e0cd40e581d10e7612643038f3f0b560bec72e819103ee004a025c027036e04cc16081970abe055c103822109a6076435886db0de606b47a28533025a04bc0bd82a90b7e04ec15282a304a20e5c494804a8583009c01282b7854e0adc15ec4d309be18dc5ee42b7854e04cc3658e4902422f6470a85c8854f0024755426384de098c78b8139026e07b40f0c0cf01a23b8c11f85b6804f009c0ed84df09b62a420edc02708f206dc0f08e131c2e02fc0ed41e18cde2a420edc26f03b601240f040278cd611e4012802704c209945258007017e28aa013c0250662009c05f82cd1496157c54684ad01660e340e882b705f61cea0f0ca411db6296a0edca2f1db6292a0dec3690d75061e56d81638296058a012c2cd030e187c012818709be06dc0de850d09a60b0469b4187804a06f40ed81b708460b3479f8013001a0a9c15e81b7093200341668f3f002601f41a682eb03c2092c0ec8337030d078672e8ad903c22c1a1abc2ff05e10af61378edb09323974166807d057a092c32781d916be0cde4df810302e609fa15ecbe116a63e040ee839703490a9e0ed81b709320ccc1b08607032200341668f3f0026143421184b104de006c1538edb17b230645ad824b058214740ec85530b5226fa153c2cd036e3cfc009850d093200340c384b100360ccc1b0860703220d341758103160a2d1412582c10a3a07642a985a901a1076e0db866b084609bc1ab8edb14a506f60de81da8507079c0cc427783ba3c54081814d072a0e5c0d6851883c30a5c38582ff057a0bc20edc47904de076c76d838117a1076e0ed8d0283330fd42eb80750eb61a820c3c4990bba0d32012c1b703c2061c0cc828306de137c286864f09320ccc1a68277167a04cc1b7802509be2d141b9851d08610a0e0f0818703320a0c0068b7f08421552141c499069a0bac58241e1830e340c26f81db817e2c6a0c3c1b7054e0664137835b1db6137c28684230c9e092c24c86d50d9a181c60d81d903b6))) (q (q (ReplayFast.packedGroup 6 0xf3c70a81dd013b384c70b824f013a193c2b5424f849e2eea12fc14b0c25035670a84d101a9089676b8af483af065402c4181801e2a1a0a8c00f158901c60198701024e01c401a81511b661c0409386a51b8a370427f8e131c2e31cc0c081ad025e05640a1891b1a2d06060c081d707f235820a8ce1500e200cc28a8db301ab2fdc6878b2118e6371c06a815080e300cc03883cf044a1c0409382558c9607060e08d70844b1c04093822507ce1c0409383cf04aa3694099800f14a909566c48d870852316a112c3cf044a135426c8cfd17c204cc68442258dfa393c356839d127208941a94247801e292a112c1dd07f20f4463441dd801e2b3a0e5cc511aa6127c23a407180661c0470a812700e206ce0078ac880e305041e7807119222d1c69c8c1b1bf603540a5815187f2191a038c127073a05440388c4719ea0ab469d415195ee2c441568b4880e30f3c0a5807302a212f44468689112e003c2eb8ace806b077466440338e02049c01a8071006633246de8d5b1b9634445fc81e7032a06343348e490afe2ac2089cd731b122fac67b8d4f1af60da4183403b87de3412019c0a9006a0f3c380803b036635fc6f1803307ca10340e88112836700ec0058700822737dc6d2839d08be394c5ed81e7183d00ee70a8035079e040c123822d048a099413f803b035a0b5c08981cb095a0a32099c19506d211e410384d301f1049e18c816b04be202a038c0a9006a04cc6e081b3006a04cc1e78701020600cc0a6840d04ca06b403882550352044c09381cb9afe0a84007862b151506ce09982bd036504ce18c8e32806b02a401a404586c2039a01ac1331c2a080c3808103006605341f2840d04ca06b401a81cb008a06060c08d5708f22fd20c0ce4f0d5a075c0c08be283af11e471d8bff03ce2f4a022c203008a072e274864b09aa13645488cfd17c234241428d32830310b46a34045808a0b0432640458d9a1bd40c082af008a066e0078aa08303393c356847906a60e740078a58806b06b4019840d07ca13a40388255035200d417f811313ee049c0c08db305a2395a0c0c20309d227dc09381810336003c16782248303393c3568353073a0a846c141278952072a089c86b030100d637b803505c101c6206849b05b6219c37b8161024e01c427184cd09960f7c08941338206091c20682c3050613a415d86a504061c0400580a903ae099424681b505e2055417f825900ee014c0ac85150d9a1b5436e865309e604845578dc70bae04cc6df42c3850613a40d9c701001606cc0eb42bd82063c5412382db04fd0a361c1828c836712ac15e81b283af0b0c18b829503ae185a161c10503ae0b82160c479181e15245eb42bd891a161c16184c884471bdc11182e08577080c0818247081a0f94380800b015209940d681b1036a09fc01d815505fe0c2c16b825900ee014c0ac89f705761b3436e854d09e50aee24c8e5d1cae0d4c1b08397073a0c4c1f0828d095a0a84157c00f153d0a867bd8e3b0692079c22a42838206091c16d824504ff02a4178848d007509b626a84d9189d066e6bb8c0f033637b212fc0570b0204aa123c0d1048e032a0fcc0d103f2032a0aac1f302a908b623f83171eb9087e153841908fa06920a6c47b090a0ef40a6420389d207720f7c48508fa0aba0eec02303a701f4036416f83a6069a011c023088504762978a5c804732d4011806d050e047400981bb02de153c64f416f80da008c143811d0a5e004a08eccb500da008c08e8a79050e06ec0ee8bc3193e05bc64d41dd83ba0a1c0dd84d9197e2f2c66f8369065907765e5820b0962136414381bb197e33941b48103048a07741ca81a5035a0e5c0cd8761069e006c67181910d52158c2f4411d823a2f2a0dec103048a26fc0d1816103d9047670a802300da0a1c0dd830f04ea080c66f810305ea0bc412281a319ca0c741ca8161035a07b41da89bf0192338c23b84051dc61d0428e821f0aa502a608181b90e3209141d44023879e008c040c07d198d008e05482bb015217c40548023017e19942ed811d14e229240408a42823b00341ff40a9996a01b4054811d037706dc668411d99ce008c054806d01db13ec0348073019902a667384d50152193c65040a980da02a467384d5004603b408e416d8546107441040ed83d20fe418a82a30a120aa41cb887904da1aac3178e17018e03b40a1411d862a30a45d882a3037a1422054c06d004602a40db8ca119a230bc298855d0e3502a6011807319ce01b4054806909f6033600981e9003e10ec47c85d70eba335a054c3150a6230cc0548bc30b921c6a054c1e907f23af41cb88790d5618bc7338afe81030fe426a822d02b6197c32e846f1cba38e41a88081054101b61e78cc680d7117420c4023804601b403582bb036e02a4332859907ea1b1c0f38495060a0af2054c599036e19940f3828307ea0cf4182816d16ee06e41dd80a880d701b40dd806b193232cc5e28cbb195a0fd42a0842c80d706ec011806d059a02fc0db80cd178632ac5388c9b07ea0da421686a71c4601ac651826f0206029478a81dd07ca05cc20c843d072a069406481ad023906ee011806d061e07bc64c8cb319760fd419e8e150206068c17882f502b20bfc65c8731037507be011806d017e06dc0f78cab07ea0c3c70a810303460bc40ac82ff067a0b5417a869b0e5e) (ReplayFast.packedGroup 6 0x17426a86a500e3136435f406180ce0f3412281610275017600e82710e8a02941f281031db608b43808265035a06d402e81f30192021c4e3831280bb040c07088e880ab040c00e82711db608b40bc8f150caa069c07080c903b2015445f839706a61ab42da405584e23b6c0818745035a394c1cb8313016e0a540d4822300b61bdc02a8347093614ea01ec4f91aa900ce1fd81eb0bae07ec34082ff09de05641518935068604aa00ec033063e00746f1820300660c7c12a801d8066007400f801d00e601740348033002601c418f843b007a01845e78beb17da2f945f7808f033101860038bd5180e301460481e5126100f60398013063e00f40308cf10c4e3cfa030c2f708760e7c79f80499ad235b46b785d703d623e201ec31f087601cc0098423000e189401e8d1d1a4224cc691403d832a0fc40a5803d1b3a3854599403d83ca0fe4030401d81520072014c50d14ad007602e8071006600740148bdf17aa02cc5e74029803a00cc02e831f00522fac5f68be517de0fd40498336805300cc18f805d073e0074038826f000e301c6028c0903ce01ec48a83e501490076019805d00e20c7c00e802919e233f40248cf680530c7c003862508f10076019805d00e20c7c137839f017e007405c82a9017600a416380a50e660692014c2a9072e0a7c1e98029007a1bdc6a88d4f04ee19f205dc4c11aa502e615282a3072e0bfc05c80d9005300a46a440b98052354a00ec0331c2a0c3c05d8033054a0c3c70a81030caa0cdc0f78155048a083c1098211017209641ca81f904ba15ac00e40bf80660c7c02e839f08f201c205dc2b905e20a7c0d2405d806602fc00f8033017e05dc2698071063e017406a8bdf17662f6c5e78be10bae0fe405d40d58a120e5c06a8beb17da2fbc0ab8bb481ab14241cb8c1d009a2eea02ec31505460aa4284839702ee134c380831f007a035412d828100ba0b7a06ac509072e0c5415182a9007a1c0406a80f103963542078c31505461c0470a828105be0f9462c8d8504be2c4206ac39705460aa401e819501aa31a40268da881ab0e5c151828105be0f940fe8352817f0114019407180660c7c1018ce9194e02fc3278cb6809b21e409a86ab035a385c203812e808b0c54151850904a2070a019c045006633146dc8d0d17ea355c0ca81e700e206340ac86690b2e04aa019c0450066331c0268d1717a6342c67783f501aa33fc70a8b0301e2004c27f840b089e399a06ac1950dd901360198045009a331c2ab86b901e2004c034869700e613fc08580d517fe2f8c4d0899d09321c1c3198e2d1cba0314063891306be1ad4219845706520cba06ac12304be01845858e1501a9048e6b0819504020fc41b4814b1b263854594410b9b622fcc0308d5481ab05146a34071832a079c7918702809b01140268cc51b7234345fa8d57032a079c0c686690ce6392409182f302623ac46da404d808a013468b80331a160fd45e98c9d19de065406a801309fe102c085867106d218cc67f8e671c2a2c0a026c04500660354009804d0cf606b40388be301ae2fca026c033008a1ae4026807117f22ff45f18bf30bae079c2ba4071809a00cc02286b9198e0354009869704be1b5472b867306d2102c6a38e15161501860218195093217ac20588b70c6619b404181a1043603140638e8111ee01842d186630e29013601980450d72331c5ff84791ac1011601980f1008a004c038804d194234645eb8d2b19e6102c3388e2d022e190c693404d806601c4078804500262a5c321863b0aae04f40268c01181a044e7138116809b18ec089864d07f607ac20584990cda18cc7168e171d02031c4898503009a168a09ecc0f08f235da038c0f1006601140098071079e190c0c583f9027a0a6c49e8bda85370a34338840b0a8e33da146ce2d1cba12bc489418b9a461bac6a04071808a190c01980f1079e004c1cf80710966062a13fc32500cd062e0c5864f17c9062e1fc825f09f206540858369001e0caa038c4b31ade11e460440458066011431d8070808b00cc078804500260f3c0a786fb04fe19ec1ce85d50d6219cc0d6869317c2062c67e427f8c4e090e37d85fd0602087e0078a8a829f003c5424045806603c41e780450cf63ac400981ad026212d40a7841b1ada10a46b7414f83ca063c3388e5d029e0e7443c80bd181101161cf804500260a6424c8e2d005e1a0a022cc7d008a078e0078abc808b0e7424c8e5d10f201120eeccb119b2335c0e0c39d026904f63128bd508f233c2089cc0108f2358a078c0a901ab040c019814d043e26fc07880cb01ca090a04ac3f50a562474338829b012901160078abe806b3ac40b583d503063b9a019c0451b661c040938045006a1a9401980d517a611e467740d589fe1c0409386a504962f8c6b08c5307f2035472b83691a8d027626882b4808b1c0409380450c9601c60e083ce808b164c02280330e02049c1e781dd1bf21374327809d022501163808127079e01c4019813d03c633dc6a08bdb189206542f5810b008a34f20f1c701024e04f401983e7079e09fc380812703c6027670a809c83c7362423c8c1e827b0f3c038803303ba27dc72786ad050a04f41fc885b06c2039c0f18cf909fa2f3a09ec13d18790a165f0847919f9077626c803303ba09fe13f864f0507003c54c427f9b521b7c60e41dd89b2)) (q (ReplayFast.packedGroup 6 0x73c0798da90c7a314457883a1187d00be0178001003a02dc0658069008601cc066807509d205ac33d8013035a034c0318cef19e20104033829919f5018e1fc81e9026a114445584530456057c031866681a7032c00983f91d6204c433d81ad02d613a4039807909ba07ac45580b1007a034c06d8b0a81a7137406c864308522c52058c1eb09ba0fe4021849908a221842f286331cba08ac0a48147018a216c0ae842f01b901d600e8001016e032c0668073005e18a4069801300ea33dc677877119e101d6314806900ea02c4078874519fd03c62ab81e907f2010c14686710e2206340c785a30b42064c11481af0cf219dc3228717045e186c28740b18e8a340203ac1e907f218a407880b11a2201d468a40b18162341420f8d06816307a41468671031a064400480b1053234fa058c1e907f20c0408b89e7098a1a7c31880b081e3342c68e82ad1a41034e00980d301aa03c46ac80d916260c0413f40f18e8a352206ac1eb07f203540788d5f1ab62c2c1fe8f8f119d03c606c8b13083e2c5206cc1eb119e0a3432f40d59aaa35b42968d6881a707ac1fc84990c663974063887901e60e5c38c84991cba21e442d83bf03d60fe431980c5085e034c063845301e638b403c804301aa12cc489835f065203644bd80df821e090408640d9872e03cc05640d581aa363458e80090516233a06ac397073a2cc4056c0ad035a1792017c01d000202dc065802f1a2e313c6918cfd07ee062c33d8643035a35141ce85b11ca500be00e8001016e032c066802f0cf63ac400981ad0262190c06a841b1ac235bc14c8d8a81ab07940c786690cda392470b80d509be1adc59940d583ca233c59984b31651033603980691c2a001400184270e7e1ce2017c013019a00bc3a98d611ade2c5c6c4814b060210d4387402f8c52079424c8e2d005e052c15a40cd802618a40668d611ade362c3518d88819b004c314824c805f2d34599802f1651032e03c87010012049c065842b19fd032e065842709ba033406a849907f218cc72e80c710f203cc1cb871881ab0fe426e804301aa12643198e5d018e031443c885b1c8a10bc1df845306e21acc31f8101045e08ac07a40d587f23d346a3852d1aa10336531800f18c5032e6c9800f155902de000801d00da02dc03484fb063e01cc0658c991956033465340cb863e004c05d8743003e02fe05d843b11f202fc2e18cb9006632da05fccd70bae335205dccbb0b86336205bc7010a1200241cb8cad1852326c0268cc0815f0e743838cb4810f077466140758bae01d447c83970122179c0da80ac808b192c31d803b824e1c02000c03b003a1d140008615008a01940438cf31ac6352c1b78b0e810f06dc68c8dcf00d70e845954065837632ca022c045000300ec00080b680bb06046864001803a040c13d800102d638cc0b481c900de068c23581790e3e071c0574001803a09ec081803b00ca18ec035805d00021c7c15381d90e2622fa02ec05d010d019601d8065016f19346ab40a782a236e2032c01d04e23b6c081822d00761c04093864b048a19540d18161034e038406481d9042a130c05b83cd00c204c403280a68173157472540a78166029c06d855d1c9a2ce205bc64b0e260992059c3cf1989015665d8cfd162e0dbc6b7403b803a1d1401d831f0c2a01e4105810304f6068c02283e502e6056419b841903b2121c17882ff00aa02cc05b8e7b19ee1b8467d40b79ad21b846b640b399fa39ec6b74055863e015401280a50166245419f83a11a3902ce59883a11a4102963148d2316660db46ee405580aa02943058ca70dc232a2052ccd50dc2335a02accab1cf63362020c37701490006000827a8077010401d80550166190c6ad40b38c862a6a052c41b19e1023e0a5846c80ab00ec02a8041020609ec38c83e5138d010601d801d011e01047a6816b006a07240bc810304f61954719871f034e11ac10880ae808300740478edb04e2037c002874500760154081827b0caa1c7c1f281d903e6083c108817100820d8417380a51abe24546b040a58dce354c6a8841f1a91023e01d809b1e9a09ec02e8265007601540478cef195e3b5c585408f835a0abc1ce800f0bfe2a8202ac4d509b233f201dc055003a09ec01d808f00033b6c25280df000a040c12280670372190c38f80610e6e08d410785850001023e1f2801d020609140dc86430e32018432c839701c20d4c06486b103b2083c10a867300ca3c347208b4b1a7a0e846fe403b84f60f9400e803b1db609c415381030caa22fc38f81ad03b207cc107818f02e2067c338403b84f6015402e809b007634446648dcb164607442f2403b813609ec02a805d003a099401d806b010f106424382f0807706d40d881ad02060f3c1f287450e0202940ec80c901c2021c0d3831302c205e41cb8867011e0d4c17f803b05560a72052c1ad1ca60e7471d8d3f09ba37fa04dc16b0127040c0d1408f9a5e2cfc2f28df28003026c21b800080d70f14035407b812e0644303405d88ba041202ac01d0206015403d8061003a015403d81030caa09140378161034e038406480cb03b20172037c3d500a601bc0d1407b820613a40bc8f150caa069c07080c901960764108805d0e320ee420c8487078a10e405782f080bb0a9c45f81ad061238ea02ac10309d200743a28271014a0f94201805500c2) (ReplayFast.packedGroup 6 0xbf40df80e3004e025a017c55f005e0072028c417037901360b08045848a07b2017c701024e00bc647803389ca105c1728545012618e40288f0505f900be3658e490c0e064427282710a3a129c0178389024204c4095812d02ce05840d68e3b03b23cac07785cd0a8605bc04b402f89ca105c172809305c6046200ec0190e02049c00e802f09b230fc0998bb2805f31ac0998bbc803b1b2c23c8e490c1a0484098812b04ce2eea00ac001079e327438081271992136465785a5193a105c17282710e02049c66482031db61364657809300a20de406840098e02049c00084e504e2002470a8015003a0114749811b051214441f2802f1b022c440ea8be8805f00bc01980498b2613640d94045803a1c040938009002a00042c88e150e02002409380451ab20f8c36a8e4f0c461ab4024804d06d606743a88085162901360078a4c8093003c54e40458e02049c0048e150b2200bc0198045032e081c35880490ea2112a024cdf709b234e2022c1270b2237d42978d3680672c846e18d0f17ee1ca46e0402f8abe11e460c401d8e02049c0048015003a0002015c00f14be136453440238daa04a433980fd0c1900763808009024e00743b685910046323426c8c46804711e42af8bbe803b385438080090033099c0494015879e008c6644001803a000400a80190c2a0c7c015802f002601a4022801f0065011667981b71a3100ce21d8045009206dc6b980331ae901260358d62808b373c0db8d76805f00540158065003100ae00c801d0c2a005400081770e020c5428484d300120a8c0b6841d02f201dc0e780a319b602e46924019805e000400a802b00260074022806900e6006402a8edb0092013402e40559d6204c433d81ad02d613a4021805500c633cc68c81e906360fec0c788ab0cda08ac740815f0b4619d4333406384762cd202acd2b167618b46bb401980e6011403480191db6012402a805d99e634640f483fb0e710156034804d83d61ce43278752809334ac1268d768033029c02e8db300322cac0898b36805f0054059402b802a000400e80b30e02049c1388edb008a029c015805d03d600bc6da8075163d00be76b80a0805708946214015805e018c0008015009a01a400e861500260c7c0398055003e0fe418f862908760124003802b16262c540198b008093012410e8cf0809310ec314864f0091015613a8055003e009405240638002005418f804d002613ec034807300c601c400f806680e3004c0318ca701da3262033c0130e8602fa031c0bb1955013600a831f003a1854017827500020b340bb83150a12134c151816d072e0aa420e82bf02f201dc0e7805701e6028c232815902ce04b40d4809f026204e40d380eb009a018c0338c4710f2212c35383611c920fb2033c409070a392a031c4d30d1a212c1b0807a809b32d4673804d11ce3092026c743009a050c2488c34802b000400a8069005e007403c806309d205ac33d8073002606b403380870d721a5c27f873911563b6c038808f1a1633bc581818f0dc60b4a047c08f01622c2a043c067002a000403180131d6204c433d81ad00e601a400e80870c860fe404a8edb0e7207ac0f48cfb0d8233c204ac0ad0d820a3433880950bc233ea04ac4db012a036458a40ad815a33c40e08d20815b13740f5842901b62cc2043c0150002004c6ec861f0965019e66380150002018c33d81ad0026019c3218013010e08dc72180ad0bc23262056c52b015e32e2033ccbb19b232ac38386430d89018e000801500d200bc00e807300c6019c34b801309fe1ce40388edb015a342c1888b02815b023c585852f1645023e1d080171aa901c66d88d17002e3b6c5944067805e018c00a8629000201cc034801d00ce004c038808f015a33dc0788d1c815b1dc40a7408f87f207ac39c8edb011e02b42598b2e815b03641d08d68811f1dc43278401161901c621480711a4202d469f407187f207ac39c8edb085203542598ddb019a2cc2033c02f002a18a400080130316019c05a824d1add019e2598ddc80c7000403140158e02049c00e8005005e0004031801500ce01c426e84d51a6901c6380800500e2023c68786ff07f207a41b38e131cae181c317800f06c206440638a8d0ba603cc030408f80e207ac056808f013a2c2a056c4010c9e030a038cc4708022bda033c701024e005403880ad011e2c5c191824a802b019c05b80150d4a137426a821e802b0fe400a80cb09fe345448a8d10819710a437d401587f207ac00a80cb1abe372459380cd82961c6a065c9150d5e356a00ac1eb085200540078a3e816f02dc13684dd189102de2d780b709fe31d403a8af2816f384c70b800f14c228b40f388ce80cf019c038c6a500e21b0a033c067015b1afc68b4067847a019c27f8dcb165201d624888ce80cf384c0078e171542290424588ce80c70f3c6578c2b199214bc64e402f8002007405b802f00c6019c009831f0c2a18a403a80ad1e7e33c2056c0ad04c23524584814b0d0902b60f58f3f161a2a546b2814b08e501d60098075015a340400f8006815b09840188d1a80eb07a41fc8615009a170c24c83970c66031c0798745015a2c62033c001005e007405b831f00c6004c31480671e7e35ba033c0671a12348c130803080cf170c2978ddc80c7185438083150a120024151816d072e109c20e817900ee)))) (q (q (ReplayFast.packedGroup 6 0x1d5432b8e49024a065c6c88ab300422c9201fc47917ed00ee00a8025000200dc139803f008e3b6c01d4047802a189c01b804708f2306a023c41108f20be460b403f8c4e09cc01f8edb01260564706804385222d2201fc479183900ee0238092806f074c0004025802a0b3400082730a3e12a425384e702d63c6433d81791e8e024c0818f8703f20bb411881a7000209cc76d851f020609ec072838b098e083c1aa4015802a00dc6b380251d6204c433d81ad002a01fc01d8001004a005433d81ad006e327c37c824d1c76004c0ec8415137d0096000803b002a00dc03e80251ace00fc2ce86d4807f065c000852904e619cc6e98d1b00b22cb401e8edb00260924601403d84e63d247af8415020608cc1d683a3064e0c34113403b802a00dc01d867b035a359c30f817519b2152464f403b802a00dc000807d004a359c31486d50ce6376468d81e71c8100de00080ab007600041f4807d04e600f401b8e131c2e356467a803f097a233c5888edb1c2a2a645f483c91a9900f6000807d00da065c01d83e90c0d005600a800100fa0fcc6e14025879e330a00fc2930b4e044200ac015003e02ac0004015802a00ec00fc00100fa12fc6d74015802a18a46b38d1b0c9e376200ac01500020094000803d003e01f42cd401f8c56007a01ec03f0001009603e82831ab1007e13986d5049a09e41278edb15ed0056000807d079e33246678caf199a080c1498c9d07ca03da001c4d90abd00060018001003e0eec0ed40018002000c1438015004a379c6e6804b1ae1009600a800100060a1c0324015800600f400a8043004a33d4001803d002a010c012831f1a9a35fc1b785cf1622185413e8be8808700f400a800100060a1c18f859d1a36374c6cb82f3093209e4596861504fa300a01ec0150002000c18f828719a6329465f8ce1040618540838afe802b000c00a803d036e35c201ec0150002000c1438dcc802b005470a803d00060004143831f1ace16747098f3f1c2e004c049815919ea15ac09f403d8006005402180310079010e00180150116010a022c40503da03a2021c003000e00f60008003050e0c7c2ce826f1cd211e4601401580060c7c3a2820319c1000e00181411b65002617f892103f1000e0018009000200f46ac8d670dfe137c7588131196a12cc7b78c59002a2c4201ec003001200f402180131ab21bac6bf4043800635640018009007a16740218d7f016a3532021c03d1c2a2a6c49e83e500bd00de1e78cae802f157c68940038006002401b8013002e19ec0d68daf01ae343a00bc0130b3a36bc66380451a1e0fdc02181e50932363c00b86331c5a397406280c703fe17541a8842d085e114c1748a05077e037a022ce150a2a343c1fb8cc703ca12641f886331cba06440ca85d506a207d45fb40378006000401b8eb1026219ec0d6816b0392040c029818303da011466380bd17ed0116081871f013500de00180090b3a36bc6878cc71b8216542a384790496181c13c8e5d17ee07640c881f7164100be28e81030caa09140378161027600bc0f681a7025a1d3406485cd043208240e6402382f2040c78a865503da069c06480e101ca002a001c0090002000c321801d002612fc25a80230067003c335402387ee228c37d401d820605ac00a81a2800700240008003003a008c009814f07ee24f469a40238b3a126472e81b902061c640bd8397125200ba00ec00300120074009859d0486053a00ec003001216741e78001029e087c00e8103004600cc38f804d00dd00ce0bc81031e2a07b438f401d893238b470283e5137e076400e8e3a805f040c02289be804711e412340038012167400080030032008c0818060804705e413581ed02f21b4c13581a7015203841c540038012167400180130966167a001c0090b3a000c70a84bf001e2a9405a8ac88007000c004859d079e00bc0118683127a0f9401980b5001e2aaa019c745020605340be40238b3a008c365800f1c462b1c51c85e31549008e000859d0e8a01441f281e103b22334011402f8012078c2ce8037003b06b41328297117d000e004859d003205e4004859d000200cc0b3802f035a04b409c81ed034e000c072801d019d000e0bc8001025a04e40f68003081e0992017c00100121674019815900921c340ec8055137e0f94017400382f2033c06881e101c608fc07085b7034e1d64223808309361284251858b0aa2023400140558d9e228a028c39d13ce0c040d94049801216746eb803791460b7471d403382f207240f689bf003b0f9400e88a3005f24f4341401d9146375a00cc24d002500560b581c902d20592004c0091b660504004c0150012000400e8d590e02139400c80051b1e00bc2808399040e03e2017c4e504e214742538bf7032a081c3b4402b882e151401b80ce8033343c28a8701024e1b9400c8033013a079463940198032027427b81e5176d0076141801d0e02049c024824d0b25007600a80090e02049c00e83e3000200ac3808005038a29846288263176900ae3808127005601440848c3c8057014461e8ed715dd007600a80090e02049c00e8005000200ac212813317b2136460b402b88f2071408f401d8e0200040048015024e0074028802a803b007401786070d96064472484e50a42015420b802705c605e413582d880ab0e240bf8120804f139420b85450c72) (q (ReplayFast.packedGroup 5 0x3455a400180020224000807d0012356414180098002002400e86351d6204c433d81ad02d607242708017002a0b3403e82730032004c01080bd044206440cb802317a6344c78b801f0a09008e03e827309be006c76d8bf68043160c64e401d802e000403e8d0f002a0b34004801704a60074166800100fa09cc7af84150b3a26fc19381d901fe2fda00ec0810001006e0f2847110c1005e0008009002e18d475881310cf606b4270816b002a0b3400c8013003a088405e819700360f540c2850705fe00cc1268e35001e0f9454682931495006e258801a803b007426f86ee803b09343774019803a002200bc1b3002a0b3400480170026003c26b824d1511005e0008f5f1e8e00f41be8023005d002600b8009000201f46ac400980120064758816b07aa060c00a82cd006a004c00b804103360fec73e80568033005416680170032004c16680410932066c71681171535006600a8017051e2a6a004c017000201f46ac8015059a005c0208001003205ac33d8009002636141fd8e3505fe016c04880a30a16128401c4009803219ec0b58f1902f2005416680170082002200cc015059a005c00c802100260fec49e8a9a804309ec1f281791e2a19540d38103079e005c00a82cd008238d436a893d05fe181467b886703e205640ec82910716039458940198336005e00c800100fa343c00c80170cf606b400a82cd004200d4009861f0c3238ea010c019002e19ec0d68015059a187c0108013113e1afa010c017006e19ec0d68019002a0b3430f800104e6026c0128edb08aa3dea00cc01509be005c1668021006a0062010c01509be0b3400c801702d619ec0bc801509be0724004c1030012016a00bc015059a000403e80170026008401d8d151a2e344427f8268807700840008015059a00dc01d80170026012402182731db6189c24c8e2d059a0b24023803e8093005401b8021002e0b340098627050a0adc69a403b802a0b3400080170026139c01b807d0076008468780438c4e384c34e8043008f045c69a40438abe350a01dc2730a3e1f3a010c015059a005c00986270499005e000807d002e343c2c9801780020054313803700fa005c0108dc71c9e079c71c80fd17ed005e00a80010c4e00dc00b80218daa18141398edb012605643278042802f005c00a8627006e393c71c802103ce03f42254021983a37e46f881df159d005e00080150c4e00dc03e80250042005c31382731c26247c01d8edb0e8a024c0ac803f1a6a34e41808872807f189c6a08b070d16342201dc62708f20a1422a8bdb05f22f7a010c02500020054313803700fa09cc01d803f1db61d14268809302b2) (ReplayFast.packedGroup 4 0x136400b8701000a0814303401789b2005c26c850d06da2b8a00bc187171900565c5850d1751002607d8531002e164408a8019035a002426c87271c5221840f28b6680132ea42b08ae0800701f43308003002a00740db8008803b1d5c3308003002a0074006826f1db60ac4552401d801a0072010c26b032200b200ecaa514720dbc55b401b8116001a00ac20d002a03ec00d87050039006e07d8019035a16f410184d902b61c340ec81e518661c7400d401d8b7a0fac159834a8037139420b8545088a033a00ac00d01f6006c38080050682136400e8705002a108c2af8aa8803b03ec00d8701000a0d0400c81ad09b2056c38681d903ca00ac533401b81f6006c382801d0a1a2a9c51984d902c5007656883db1479006e07d84e5003206b4010801d0a3a0cec00d8023082e151417187b30b6608e4152402394d20e143a3401b8036136456440218a1a1584519401d95a2030451e40038cc200740018757001a138455b8007031200c2001c757001a000c0108339000e2ada010c031156d000e00f80311572000c55d401f80fa09842558ef30b720e4c392401d822a03ec00b8019035a1644298801d001a047453d401d801a007456885611475007626c815b0e1a07945358163145900661bd812e802f03ec12b401580fa293c0148a508013))) (q (q (ReplayFast.packedGroup 3 0x160068ad48007000c5c285c50007000c5c8874f000701f43308003000a001c0db8b92800f2dd403e826f0012005400b800b1e2e12a45ca80070b8609ac2c283a5002600b43918edb0dd215bc0738137008a0e4200bc1ab0e4e2e54003803100423a5200acba30a1a2e22004c00900160ce40038b94801700c45ca40099c2a06ac00480070062148410b801e80132e5c0b18adc800b000c03e8b9b00062dd40018661001203ec00a851d0e0a005c0058701000a0ebc2118b5a801703ec00c81ad0e4e38940c8800b174214bc5b2400b81f6139438084170a8a002c17187b3004e0b2c152401789b22e8200ac0fb002a) (ReplayFast.packedGroup 2 0x2e07d8bab0a62098457381d716bd001e1378031173203ec5d584d905e611e45af8edb04f22b9a002c661000600141ee800d000e00c419040058cc2000c00583dd01f60012005c04f001601f42f684d908461b54006827914b60264520400b86fe136423c800d155a054c52d400980362e62003c01b157d)) (q (ReplayFast.packedGroup 1 0x44001c44300062e443a78003800a000c5c240058b8a000e33083dd000a19840018007001203ec5d584d900fa2e740058b8f08462d7c04c836d15cd) (ReplayFast.packedGroup 0 0x1000a000c0078a44800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24017 : (runProg 6 (evenMask 217) (s24017,get4 s24017 0) p24017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h73 h75 h82 h83 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s24017 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z5145,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1522 32),Z6580,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z7265,Z2328,Z2328⟩,Z3318⟩,⟨⟨Z478,Z5436,Z478,Z478⟩,⟨Z1751,(R (R (R Z6818 u68 68) u85 85) u89 89),Z1751,Z1751⟩,⟨(R u112 Z2475 112),Z7471,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩,⟨⟨(R Z749 u11 11),Z5751,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1989,(R (R Z6971 u85 85) u89 89),Z1989,Z1989⟩,⟨Z2833,(R Z7644 u85 85),Z2833,Z2833⟩,Z3861⟩,⟨⟨(R u96 Z1242 96),(R (R Z6083 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2172,(R Z7115 u85 85),Z2172,Z2172⟩,⟨Z3077,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3077,Z3077⟩,Z4916⟩⟩,⟨⟨⟨Z160,Z5211,Z160,Z160⟩,⟨(R u32 Z1574 32),(R (R Z6684 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,Z7291,Z2346,Z2346⟩,Z3418⟩,⟨⟨(R u75 Z548 75),Z5501,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1812 u115 115),(R (R Z6838 u68 68) u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2515 113),(R (R Z7505 u82 82) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3668⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5836,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2024,(R (R Z7004 u54 54) u118 118),Z2024,Z2024⟩,⟨(R u113 Z2930 113),(R Z7665 u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3880⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z6199,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2217,(R (R Z7163 u54 54) u118 118),Z2217,Z2217⟩,⟨(R Z3130 u57 57),Z7753,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5008⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5264,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1627 32),(R Z6730 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),(R Z7425 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3462⟩,⟨⟨Z628,Z5636,Z628,Z628⟩,⟨Z1856,(R (R (R Z6864 u54 54) u68 68) u118 118),Z1856,Z1856⟩,⟨Z2671,(R Z7530 u82 82),Z2671,Z2671⟩,Z3760⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5872,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u112 Z2071 112),Z7024,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7684 u85 85),Z2988,Z2988⟩,Z4741⟩,⟨⟨(R u32 Z1426 32),(R Z6308 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z7201,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3165,(R (R Z7787 u54 54) u118 118),Z3165,Z3165⟩,Z5065⟩⟩,⟨⟨⟨Z359,Z5362,Z359,Z359⟩,⟨(R u96 Z1653 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z7443 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3525⟩,⟨⟨Z703,Z5716,Z703,Z703⟩,⟨(R Z1920 u69 69),Z6897,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2718 113),(R (R (R Z7557 u54 54) u82 82) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3822⟩,⟨⟨(R u83 Z1180 83),(R Z5992 u68 68),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2136,(R Z7068 u82 82),Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7704 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4848⟩,⟨⟨Z1477,(R Z6458 u85 85),Z1477,Z1477⟩,⟨(R u112 Z2286 112),(R Z7237 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,(R (R Z7818 u54 54) u118 118),Z3236,Z3236⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5152,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1533 32),Z6588,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z7271,Z2333,Z2333⟩,Z3333⟩,⟨⟨Z500,Z5456,Z500,Z500⟩,⟨Z1757,(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118),Z1757,Z1757⟩,⟨(R u112 Z2479 112),Z7477,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩,⟨⟨Z774,Z5783,Z774,Z774⟩,⟨Z2004,(R Z6982 u89 89),Z2004,Z2004⟩,⟨(R Z2838 u115 115),(R Z7651 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3866⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6110,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2179,(R (R Z7132 u54 54) u118 118),Z2179,Z2179⟩,⟨Z3092,(R Z7729 u89 89),Z3092,Z3092⟩,Z4932⟩⟩,⟨⟨⟨Z261,Z5236,Z261,Z261⟩,⟨(R u32 Z1579 32),Z6710,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z7401 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3436⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5534,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1818,(R Z6845 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R (R Z7510 u82 82) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3699⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5849,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u48 Z2032 48),Z7008,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7670 u85 85),Z2946,Z2946⟩,Z3885⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z6212,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u75 Z2225 75),Z7167,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3139,(R (R Z7762 u54 54) u118 118),Z3139,Z3139⟩,Z5019⟩⟩,⟨⟨⟨Z309,Z5272,Z309,Z309⟩,⟨(R u32 Z1632 32),(R (R Z6750 u68 68) u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),(R Z7430 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5658,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1869 u68 68),(R (R (R Z6874 u54 54) u68 68) u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2675 u115 115),(R Z7535 u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3764⟩,⟨⟨Z1100,Z5951,Z1100,Z1100⟩,⟨Z2083,(R (R Z7030 u54 54) u118 118),Z2083,Z2083⟩,⟨Z2992,(R Z7689 u89 89),Z2992,Z2992⟩,Z4758⟩,⟨⟨(R u96 Z1444 96),(R (R Z6330 u54 54) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z7207 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3184 u54 54),Z7792,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5069⟩⟩,⟨⟨⟨Z377,Z5380,Z377,Z377⟩,⟨(R u96 Z1657 96),(R Z6789 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R (R Z7448 u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3553⟩,⟨⟨Z707,Z5731,Z707,Z707⟩,⟨Z1925,(R (R Z6912 u54 54) u118 118),Z1925,Z1925⟩,⟨Z2787,(R Z7563 u82 82),Z2787,Z2787⟩,Z3829⟩,⟨⟨(R u83 Z1192 83),(R Z6008 u68 68),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2145,(R (R Z7083 u82 82) u85 85),Z2145,Z2145⟩,⟨Z3032,(R Z7708 u89 89),Z3032,Z3032⟩,Z4861⟩,⟨⟨Z1485,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1485,Z1485⟩,⟨Z2305,(R (R (R Z7243 u54 54) u89 89) u118 118),Z2305,Z2305⟩,⟨Z3260,(R (R Z7826 u54 54) u118 118),Z3260,Z3260⟩,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5183,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1547 96),(R (R Z6612 u54 54) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R (R Z7278 u54 54) u118 118),Z2338,Z2338⟩,Z3340⟩,⟨⟨Z505,Z5460,Z505,Z505⟩,⟨Z1761,(R (R Z6828 u68 68) u85 85),Z1761,Z1761⟩,⟨(R u112 Z2483 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5787,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2014,(R (R (R Z6987 u54 54) u89 89) u118 118),Z2014,Z2014⟩,⟨(R Z2866 u54 54),(R Z7656 u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3871⟩,⟨⟨Z1307,Z6156,Z1307,Z1307⟩,⟨Z2184,(R (R Z7140 u54 54) u118 118),Z2184,Z2184⟩,⟨Z3103,Z7738,Z3103,Z3103⟩,Z4959⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5247,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z7405 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3446⟩,⟨⟨(R Z590 u11 11),Z5541,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1832,(R Z6852 u68 68),Z1832,Z1832⟩,⟨Z2628,(R (R Z7514 u82 82) u89 89),Z2628,Z2628⟩,Z3706⟩,⟨⟨Z989,Z5862,Z989,Z989⟩,⟨(R u48 Z2048 48),Z7014,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7675 u85 85),Z2965,Z2965⟩,Z4172⟩,⟨⟨(R u83 (R u75 Z1394 75) 83),Z6222,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u75 Z2230 75),(R Z7188 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3147,Z7775,Z3147,Z3147⟩,Z5057⟩⟩,⟨⟨⟨Z346,Z5298,Z346,Z346⟩,⟨(R u96 Z1644 96),(R Z6757 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z7434 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5697,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6878 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2679 u115 115),(R Z7539 u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3771⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z5960 u68 68),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7039 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2996,(R Z7695 u89 89),Z2996,Z2996⟩,Z4774⟩,⟨⟨(R u96 Z1452 96),(R Z6380 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R Z7228 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),(R (R Z7803 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5078⟩⟩,⟨⟨⟨Z383,Z5411,Z383,Z383⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),Z7454,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3560⟩,⟨⟨Z723,Z5738,Z723,Z723⟩,⟨Z1955,Z6936,Z1955,Z1955⟩,⟨Z2807,(R (R Z7635 u85 85) u89 89),Z2807,Z2807⟩,Z3842⟩,⟨⟨(R u32 Z1210 32),Z6030,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2162,(R Z7087 u82 82),Z2162,Z2162⟩,⟨(R Z3046 u115 115),(R (R (R Z7713 u54 54) u89 89) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4867⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z6534,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2310,(R (R Z7252 u54 54) u118 118),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7836 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5189,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u96 Z1557 96),(R (R Z6656 u54 54) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R (R Z7284 u54 54) u118 118),Z2342,Z2342⟩,Z3394⟩,⟨⟨(R Z509 u73 73),Z5464,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u3 Z1774 3),(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5812,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2019,Z6993,Z2019,Z2019⟩,⟨(R Z2892 u118 118),(R Z7660 u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3875⟩,⟨⟨Z1317,(R Z6190 u89 89),Z1317,Z1317⟩,⟨Z2192,Z7151,Z2192,Z2192⟩,⟨Z3108,Z7744,Z3108,Z3108⟩,Z4992⟩⟩,⟨⟨⟨Z292,Z5260,Z292,Z292⟩,⟨(R u96 Z1605 96),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z7409 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3454⟩,⟨⟨(R Z617 u68 68),Z5604,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1846,(R Z6859 u68 68),Z1846,Z1846⟩,⟨Z2648,(R (R Z7520 u82 82) u89 89),Z2648,Z2648⟩,Z3716⟩,⟨⟨(R u83 Z1024 83),Z5867,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u112 Z2064 112),Z7019,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,(R (R (R Z7680 u54 54) u85 85) u118 118),Z2979,Z2979⟩,Z4536⟩,⟨⟨(R u83 (R u75 Z1406 75) 83),Z6230,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u75 Z2234 75),Z7195,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3155,Z7781,Z3155,Z3155⟩,Z5061⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5306,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1649 96),(R Z6762 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7439 u54 54) u89 89) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨Z693,Z5709,Z693,Z693⟩,⟨Z1900,(R Z6889 u85 85),Z1900,Z1900⟩,⟨(R u49 Z2694 49),(R Z7545 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩,⟨⟨Z1148,(R (R Z5974 u68 68) u82 82),Z1148,Z1148⟩,⟨(R Z2131 u73 73),Z7045,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3005,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3005,Z3005⟩,Z4803⟩,⟨⟨Z1466,(R Z6392 u82 82),Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R (R (R Z7233 u54 54) u85 85) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,(R (R Z7811 u54 54) u118 118),Z3224,Z3224⟩,Z5092⟩⟩,⟨⟨⟨Z459,Z5416,Z459,Z459⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7459,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3578⟩,⟨⟨Z740,Z5746,Z740,Z740⟩,⟨(R Z1971 u118 118),Z6943,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2822,(R (R Z7640 u85 85) u89 89),Z2822,Z2822⟩,Z3855⟩,⟨⟨(R u32 Z1221 32),(R Z6058 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2168,(R Z7094 u82 82),Z2168,Z2168⟩,⟨(R Z3051 u115 115),(R (R (R Z7718 u54 54) u89 89) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4906⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z6550 u54 54) u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2314,Z7261,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7845 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z5146,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1523 32),(R (R Z6582 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R (R Z7267 u54 54) u118 118),Z2330,Z2330⟩,Z3322⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5453,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1753,(R (R Z6819 u68 68) u85 85),Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z7472,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩,⟨⟨(R u75 Z761 75),Z5766,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1990,(R Z6973 u85 85),Z1990,Z1990⟩,⟨(R Z2834 u115 115),(R (R (R Z7647 u54 54) u85 85) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3862⟩,⟨⟨(R u96 Z1244 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2176,(R Z7116 u85 85),Z2176,Z2176⟩,⟨Z3078,(R (R (R Z7725 u54 54) u89 89) u118 118),Z3078,Z3078⟩,Z4924⟩⟩,⟨⟨⟨Z161,Z5217,Z161,Z161⟩,⟨(R u32 Z1575 32),(R (R Z6686 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,Z7292,Z2347,Z2347⟩,Z3420⟩,⟨⟨(R u75 Z557 75),Z5505,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6840 u68 68),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2516 113),(R (R Z7506 u82 82) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3670⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5844,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2025,Z7005,Z2025,Z2025⟩,⟨(R u113 Z2933 113),(R Z7666 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z6202,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u75 Z2219 75),(R (R Z7164 u54 54) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3131 u57 57),(R (R Z7754 u54 54) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5014⟩⟩,⟨⟨⟨Z300,Z5265,Z300,Z300⟩,⟨(R u32 Z1628 32),(R (R Z6734 u68 68) u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R Z7427 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3463⟩,⟨⟨Z634,Z5637,Z634,Z634⟩,⟨Z1858,(R Z6867 u68 68),Z1858,Z1858⟩,⟨Z2672,(R Z7531 u82 82),Z2672,Z2672⟩,Z3761⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5883,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u112 Z2073 112),(R (R Z7027 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2989,(R Z7686 u85 85),Z2989,Z2989⟩,Z4751⟩,⟨⟨(R u32 Z1430 32),Z6310,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),(R (R Z7203 u82 82) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3180 u54 54),(R (R Z7788 u54 54) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z5066⟩⟩,⟨⟨⟨Z360,Z5368,Z360,Z360⟩,⟨(R u96 Z1654 96),(R Z6783 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z7444,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3536⟩,⟨⟨Z704,Z5720,Z704,Z704⟩,⟨(R Z1922 u69 69),Z6898,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2719 113),(R (R (R Z7558 u54 54) u82 82) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3823⟩,⟨⟨(R u83 Z1181 83),(R Z5994 u68 68),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2138,(R Z7070 u85 85),Z2138,Z2138⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7705 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4849⟩,⟨⟨Z1482,(R (R (R Z6474 u54 54) u85 85) u118 118),Z1482,Z1482⟩,⟨(R u112 Z2287 112),(R Z7239 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3248,(R (R Z7823 u54 54) u118 118),Z3248,Z3248⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5160,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u32 Z1534 32),Z6602,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2334,(R (R Z7273 u54 54) u118 118),Z2334,Z2334⟩,Z3335⟩,⟨⟨Z501,Z5457,Z501,Z501⟩,⟨Z1758,(R (R Z6825 u68 68) u85 85),Z1758,Z1758⟩,⟨(R u112 Z2480 112),Z7478,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3632⟩,⟨⟨Z777,Z5784,Z777,Z777⟩,⟨Z2007,(R Z6983 u89 89),Z2007,Z2007⟩,⟨(R Z2839 u115 115),(R Z7652 u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3868⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6114 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2180,Z7133,Z2180,Z2180⟩,⟨Z3093,(R Z7732 u89 89),Z3093,Z3093⟩,Z4942⟩⟩,⟨⟨⟨Z262,Z5237,Z262,Z262⟩,⟨(R u32 Z1580 32),(R Z6714 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z7402 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3437⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5537,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1821,(R Z6846 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z7511 u82 82) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3701⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5851,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2039 48),Z7009,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R Z7672 u85 85),Z2958,Z2958⟩,Z3886⟩,⟨⟨(R Z1359 u82 82),(R (R Z6213 u54 54) u118 118),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2226,Z7169,Z2226,Z2226⟩,⟨Z3140,Z7765,Z3140,Z3140⟩,Z5020⟩⟩,⟨⟨⟨Z310,Z5280,Z310,Z310⟩,⟨(R u32 Z1636 32),(R (R Z6752 u68 68) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R Z7431 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3489⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5671,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1870 u68 68),(R (R (R Z6875 u54 54) u68 68) u118 118),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2676 u115 115),(R Z7536 u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3765⟩,⟨⟨Z1101,(R Z5954 u68 68),Z1101,Z1101⟩,⟨Z2084,Z7031,Z2084,Z2084⟩,⟨Z2993,(R Z7690 u89 89),Z2993,Z2993⟩,Z4763⟩,⟨⟨(R u96 Z1445 96),(R (R Z6332 u54 54) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7210 u54 54) u82 82) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3190,Z7793,Z3190,Z3190⟩,Z5070⟩⟩,⟨⟨⟨Z378,Z5381,Z378,Z378⟩,⟨(R u96 Z1658 96),(R Z6790 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z7449,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555⟩,⟨⟨Z716,Z5733,Z716,Z716⟩,⟨Z1931,Z6916,Z1931,Z1931⟩,⟨Z2795,(R Z7566 u82 82),Z2795,Z2795⟩,Z3830⟩,⟨⟨(R u83 Z1193 83),(R (R (R Z6012 u54 54) u68 68) u118 118),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2146,(R (R Z7084 u82 82) u89 89),Z2146,Z2146⟩,⟨Z3035,(R Z7709 u89 89),Z3035,Z3035⟩,Z4863⟩,⟨⟨Z1486,(R (R (R Z6516 u54 54) u89 89) u118 118),Z1486,Z1486⟩,⟨Z2306,(R Z7244 u89 89),Z2306,Z2306⟩,⟨Z3261,Z7829,Z3261,Z3261⟩,Z5117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u11 11) u19 19),Z5184,(R (R (R u3 Z113 3) u11 11) u19 19),(R (R (R u3 Z113 3) u11 11) u19 19)⟩,⟨(R u96 Z1548 96),Z6632,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z7280,Z2339,Z2339⟩,Z3359⟩,⟨⟨(R Z506 u73 73),Z5461,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1762,(R (R Z6829 u68 68) u89 89),Z1762,Z1762⟩,⟨(R u112 Z2484 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5788,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2015,(R Z6988 u89 89),Z2015,Z2015⟩,⟨Z2885,(R Z7657 u85 85),Z2885,Z2885⟩,Z3872⟩,⟨⟨Z1309,Z6174,Z1309,Z1309⟩,⟨Z2185,Z7145,Z2185,Z2185⟩,⟨Z3104,Z7740,Z3104,Z3104⟩,Z4969⟩⟩,⟨⟨⟨Z284,Z5253,Z284,Z284⟩,⟨(R u96 Z1600 96),(R Z6721 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7406 u54 54) u82 82) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3447⟩,⟨⟨Z591,Z5597,Z591,Z591⟩,⟨Z1834,(R Z6853 u68 68),Z1834,Z1834⟩,⟨Z2645,(R (R Z7515 u82 82) u89 89),Z2645,Z2645⟩,Z3707⟩,⟨⟨Z1005,Z5864,Z1005,Z1005⟩,⟨(R u48 Z2050 48),Z7015,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7677 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4212⟩,⟨⟨(R u83 Z1395 83),Z6224,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u75 Z2231 75),(R Z7190 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3152,(R (R Z7777 u54 54) u118 118),Z3152,Z3152⟩,Z5058⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5303,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R (R (R Z6759 u54 54) u68 68) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R Z7435 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨Z671,Z5704,Z671,Z671⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6879 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2681,(R (R (R Z7541 u54 54) u82 82) u118 118),Z2681,Z2681⟩,Z3773⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5962 u68 68),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7041 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R Z7696 u89 89),Z2997,Z2997⟩,Z4779⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z6382 u54 54) u82 82) u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z7229 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),(R (R Z7808 u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5083⟩⟩,⟨⟨⟨Z403,Z5413,Z403,Z403⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7456 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3561⟩,⟨⟨Z724,Z5743,Z724,Z724⟩,⟨Z1957,Z6937,Z1957,Z1957⟩,⟨(R Z2813 u51 51),(R (R Z7636 u85 85) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3849⟩,⟨⟨(R u32 Z1215 32),Z6034,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2164,(R Z7088 u82 82),Z2164,Z2164⟩,⟨(R Z3047 u115 115),(R Z7714 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4900⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z6536,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2311,Z7257,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7839,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5192,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1558 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,(R (R Z7285 u54 54) u118 118),Z2343,Z2343⟩,Z3395⟩,⟨⟨(R Z510 u73 73),Z5478,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u3 Z1783 3),(R (R Z6835 u68 68) u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2507 113),(R (R Z7502 u82 82) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5813,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2020,(R (R Z6996 u54 54) u118 118),Z2020,Z2020⟩,⟨(R u113 Z2921 113),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3877⟩,⟨⟨Z1322,Z6194,Z1322,Z1322⟩,⟨Z2201,(R (R Z7153 u54 54) u118 118),Z2201,Z2201⟩,⟨Z3109,Z7745,Z3109,Z3109⟩,Z5001⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5261,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1606 96),(R Z6727 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R Z7410 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3455⟩,⟨⟨Z618,Z5605,Z618,Z618⟩,⟨Z1847,(R Z6860 u68 68),Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7521 u82 82) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3756⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5869,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u112 Z2065 112),Z7021,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,(R (R (R Z7681 u54 54) u85 85) u118 118),Z2984,Z2984⟩,Z4620⟩,⟨⟨(R u32 Z1419 32),Z6232,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2235 75),(R (R Z7197 u54 54) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3156,(R (R Z7782 u54 54) u118 118),Z3156,Z3156⟩,Z5062⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5309,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),(R Z6763 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R Z7440 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨Z695,Z5712,Z695,Z695⟩,⟨Z1911,Z6891,Z1911,Z1911⟩,⟨(R u49 Z2698 49),(R (R (R Z7547 u54 54) u82 82) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3800⟩,⟨⟨Z1164,(R (R Z5982 u68 68) u85 85),Z1164,Z1164⟩,⟨(R Z2133 u73 73),(R (R Z7048 u54 54) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3006,(R Z7701 u89 89),Z3006,Z3006⟩,Z4812⟩,⟨⟨Z1471,(R Z6398 u82 82),Z1471,Z1471⟩,⟨(R u112 Z2280 112),(R Z7234 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3228,Z7813,Z3228,Z3228⟩,Z5095⟩⟩,⟨⟨⟨Z471,Z5417,Z471,Z471⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6802 u68 68) u82 82),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z7460,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨(R Z746 u11 11),Z5748,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1974 u118 118),Z6944,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2823,(R (R Z7641 u85 85) u89 89),Z2823,Z2823⟩,Z3856⟩,⟨⟨(R u96 Z1232 96),Z6067,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2169,(R Z7108 u85 85),Z2169,Z2169⟩,⟨Z3052,(R Z7719 u89 89),Z3052,Z3052⟩,Z4908⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R (R Z6552 u54 54) u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2315,Z7262,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7848 u54 54) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z5147,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1531 32),(R (R Z6583 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2331,Z7268,Z2331,Z2331⟩,Z3328⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5454,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1754,(R (R Z6821 u68 68) u85 85),Z1754,Z1754⟩,⟨(R u112 Z2477 112),Z7473,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩,⟨⟨Z765,Z5767,Z765,Z765⟩,⟨Z1993,(R (R (R Z6977 u54 54) u85 85) u118 118),Z1993,Z1993⟩,⟨(R Z2835 u115 115),(R Z7648 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3863⟩,⟨⟨(R u96 Z1245 96),Z6090,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2177,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2177,Z2177⟩,⟨Z3080,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3080,Z3080⟩,Z4926⟩⟩,⟨⟨⟨(R Z167 u2 2),Z5224,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u32 Z1576 32),(R (R Z6688 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R (R Z7399 u82 82) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5508,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z6843 u54 54) u68 68) u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3680⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5845,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2027,Z7006,Z2027,Z2027⟩,⟨(R u113 Z2936 113),(R (R (R Z7668 u54 54) u85 85) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3882⟩,⟨⟨(R Z1356 u89 89),Z6206,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2223,(R (R Z7165 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3133,(R (R Z7759 u54 54) u118 118),Z3133,Z3133⟩,Z5016⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5266,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1629 32),(R (R (R Z6743 u54 54) u68 68) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R Z7428 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5649,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1865,(R Z6868 u68 68),Z1865,Z1865⟩,⟨Z2673,(R Z7532 u82 82),Z2673,Z2673⟩,Z3762⟩,⟨⟨Z1095,Z5887,Z1095,Z1095⟩,⟨(R u112 Z2074 112),(R (R Z7028 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2990,(R Z7687 u85 85),Z2990,Z2990⟩,Z4755⟩,⟨⟨(R u32 Z1432 32),Z6314,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R (R Z7789 u54 54) u118 118),Z3181,Z3181⟩,Z5067⟩⟩,⟨⟨⟨Z374,Z5371,Z374,Z374⟩,⟨(R u96 Z1655 96),(R Z6786 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7445,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3540⟩,⟨⟨Z705,Z5727,Z705,Z705⟩,⟨(R Z1923 u69 69),Z6899,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2724 113),(R (R (R Z7559 u54 54) u82 82) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3827⟩,⟨⟨Z1184,(R Z5996 u68 68),Z1184,Z1184⟩,⟨Z2141,(R (R Z7077 u54 54) u118 118),Z2141,Z2141⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7706 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4854⟩,⟨⟨Z1483,(R (R (R Z6476 u54 54) u85 85) u118 118),Z1483,Z1483⟩,⟨Z2295,(R Z7240 u89 89),Z2295,Z2295⟩,⟨Z3258,(R (R Z7824 u54 54) u118 118),Z3258,Z3258⟩,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5167,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1535 32),Z6606,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,Z7274,Z2336,Z2336⟩,Z3337⟩,⟨⟨Z503,Z5458,Z503,Z503⟩,⟨Z1759,(R (R Z6826 u68 68) u85 85),Z1759,Z1759⟩,⟨(R u112 Z2481 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5785,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2009,(R Z6984 u89 89),Z2009,Z2009⟩,⟨(R Z2864 u54 54),(R Z7653 u85 85),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3869⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6126 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2182,Z7134,Z2182,Z2182⟩,⟨Z3099,Z7733,Z3099,Z3099⟩,Z4953⟩⟩,⟨⟨⟨Z263,Z5240,Z263,Z263⟩,⟨(R u32 Z1581 32),(R Z6716 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R Z7403 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3439⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5538,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1822,(R Z6847 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R Z7512 u82 82) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3703⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5852,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2044 48),(R (R Z7011 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R (R (R Z7673 u54 54) u85 85) u118 118),Z2959,Z2959⟩,Z4124⟩,⟨⟨Z1360,(R (R Z6214 u54 54) u118 118),Z1360,Z1360⟩,⟨(R u75 Z2228 75),Z7170,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3141,Z7769,Z3141,Z3141⟩,Z5053⟩⟩,⟨⟨⟨Z320,Z5287,Z320,Z320⟩,⟨(R u32 Z1642 32),(R (R Z6753 u68 68) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R Z7432 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3491⟩,⟨⟨(R Z667 u73 73),Z5679,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1871,(R (R (R Z6876 u54 54) u68 68) u118 118),Z1871,Z1871⟩,⟨(R Z2677 u115 115),(R Z7537 u82 82),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3767⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5956 u68 68),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7033,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2994,(R (R (R Z7692 u54 54) u89 89) u118 118),Z2994,Z2994⟩,Z4767⟩,⟨⟨(R u96 Z1446 96),Z6338,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z7214 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,(R (R Z7798 u54 54) u118 118),Z3191,Z3191⟩,Z5071⟩⟩,⟨⟨⟨Z379,Z5389,Z379,Z379⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6791 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),Z7452,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3557⟩,⟨⟨Z720,Z5734,Z720,Z720⟩,⟨Z1951,(R Z6934 u85 85),Z1951,Z1951⟩,⟨Z2796,(R (R Z7633 u85 85) u89 89),Z2796,Z2796⟩,Z3831⟩,⟨⟨(R Z1198 u85 85),(R Z6018 u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2156,(R Z7085 u82 82),Z2156,Z2156⟩,⟨Z3037,(R Z7710 u89 89),Z3037,Z3037⟩,Z4865⟩,⟨⟨Z1502,(R Z6524 u89 89),Z1502,Z1502⟩,⟨Z2308,(R Z7246 u89 89),Z2308,Z2308⟩,⟨Z3262,Z7831,Z3262,Z3262⟩,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5185,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u96 Z1549 96),(R (R Z6634 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z7281,Z2340,Z2340⟩,Z3378⟩,⟨⟨(R Z507 u73 73),Z5462,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1763,(R (R Z6831 u68 68) u89 89),Z1763,Z1763⟩,⟨(R u112 Z2485 112),Z7486,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5801,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R Z6990 u89 89),Z2016,Z2016⟩,⟨(R Z2890 u118 118),(R Z7658 u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3873⟩,⟨⟨Z1315,(R Z6178 u82 82),Z1315,Z1315⟩,⟨Z2188,(R (R Z7147 u54 54) u118 118),Z2188,Z2188⟩,⟨Z3105,Z7741,Z3105,Z3105⟩,Z4981⟩⟩,⟨⟨⟨Z286,Z5258,Z286,Z286⟩,⟨(R u96 Z1602 96),(R Z6723 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R Z7407 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3451⟩,⟨⟨(R u75 Z594 75),Z5598,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1844,(R Z6856 u68 68),Z1844,Z1844⟩,⟨Z2646,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),Z2646,Z2646⟩,Z3708⟩,⟨⟨(R Z1014 u19 19),Z5865,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u112 Z2058 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7678 u54 54) u85 85) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4236⟩,⟨⟨(R u83 (R u75 Z1403 75) 83),Z6226,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨Z2232,(R Z7191 u89 89),Z2232,Z2232⟩,⟨Z3153,Z7778,Z3153,Z3153⟩,Z5059⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5304,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R Z6760 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R Z7437 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3510⟩,⟨⟨Z676,Z5706,Z676,Z676⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6880 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),(R Z7542 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3774⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z5964 u68 68),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2110,(R Z7042 u89 89),Z2110,Z2110⟩,⟨Z2998,(R Z7697 u89 89),Z2998,Z2998⟩,Z4789⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z6384 u54 54) u82 82) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z7230 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R Z7809 u54 54) u118 118),Z3211,Z3211⟩,Z5089⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5414,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1712,(R (R Z6796 u68 68) u82 82),Z1712,Z1712⟩,⟨(R u48 Z2466 48),Z7457,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3566⟩,⟨⟨Z738,Z5744,Z738,Z738⟩,⟨Z1959,Z6939,Z1959,Z1959⟩,⟨Z2817,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z2817,Z2817⟩,Z3852⟩,⟨⟨(R u32 Z1216 32),(R Z6046 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2166,(R (R (R Z7090 u54 54) u82 82) u118 118),Z2166,Z2166⟩,⟨(R Z3049 u115 115),(R Z7716 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4903⟩,⟨⟨(R Z1515 u89 89),Z6546,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,Z7258,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7843 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨Z158,Z5197,Z158,Z158⟩,⟨(R u96 Z1561 96),(R (R Z6680 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,(R (R Z7286 u54 54) u118 118),Z2344,Z2344⟩,Z3397⟩,⟨⟨(R u75 Z544 75),Z5479,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6836 u68 68) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2508 113),(R (R Z7503 u82 82) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3665⟩,⟨⟨Z894,Z5815,Z894,Z894⟩,⟨Z2021,Z7001,Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R Z7663 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩,⟨⟨Z1327,Z6197,Z1327,Z1327⟩,⟨Z2203,Z7157,Z2203,Z2203⟩,⟨Z3115,Z7747,Z3115,Z3115⟩,Z5002⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5262,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1607 96),(R Z6728 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3456⟩,⟨⟨Z621,Z5607,Z621,Z621⟩,⟨Z1850,(R Z6861 u68 68),Z1850,Z1850⟩,⟨Z2669,(R Z7523 u82 82),Z2669,Z2669⟩,Z3758⟩,⟨⟨Z1044,Z5870,Z1044,Z1044⟩,⟨(R u112 Z2067 112),(R (R Z7022 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R Z7682 u85 85),Z2985,Z2985⟩,Z4720⟩,⟨⟨(R u32 Z1420 32),(R Z6294 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z7198,Z2236,Z2236⟩,⟨Z3157,Z7783,Z3157,Z3157⟩,Z5063⟩⟩,⟨⟨⟨Z356,Z5316,Z356,Z356⟩,⟨(R u96 Z1651 96),(R (R Z6779 u68 68) u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R Z7441 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨Z697,Z5714,Z697,Z697⟩,⟨Z1918,Z6893,Z1918,Z1918⟩,⟨(R u49 Z2699 49),(R Z7551 u82 82),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3820⟩,⟨⟨(R Z1173 u19 19),(R (R Z5986 u68 68) u89 89),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R Z2134 u73 73),Z7050,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3009,(R Z7702 u89 89),Z3009,Z3009⟩,Z4828⟩,⟨⟨Z1474,(R Z6400 u82 82),Z1474,Z1474⟩,⟨(R u112 Z2281 112),(R Z7235 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7814,Z3234,Z3234⟩,Z5097⟩⟩,⟨⟨⟨Z472,Z5420,Z472,Z472⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6803 u68 68) u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7463 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩,⟨⟨(R Z747 u11 11),Z5749,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1976 u118 118),Z6945,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2827,(R (R Z7642 u85 85) u89 89),Z2827,Z2827⟩,Z3859⟩,⟨⟨(R u96 Z1235 96),Z6080,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2170,(R Z7112 u85 85),Z2170,Z2170⟩,⟨Z3054,(R Z7720 u89 89),Z3054,Z3054⟩,Z4910⟩,⟨⟨(R u32 Z1520 32),Z6558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z7263,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7850,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z68 65),Z5148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1532 32),(R (R Z6584 u54 54) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z7270,Z2332,Z2332⟩,Z3331⟩,⟨⟨Z496,Z5455,Z496,Z496⟩,⟨Z1756,(R (R Z6822 u68 68) u85 85),Z1756,Z1756⟩,⟨(R u112 Z2478 112),Z7476,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩,⟨⟨(R u75 Z768 75),Z5780,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z2002,(R Z6981 u85 85),Z2002,Z2002⟩,⟨(R Z2836 u115 115),(R Z7650 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3864⟩,⟨⟨Z1255,Z6102,Z1255,Z1255⟩,⟨Z2178,(R Z7125 u89 89),Z2178,Z2178⟩,⟨Z3086,(R Z7728 u89 89),Z3086,Z3086⟩,Z4927⟩⟩,⟨⟨⟨Z247,Z5230,Z247,Z247⟩,⟨(R u32 Z1578 32),Z6692,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5511,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6844 u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z7508 u82 82) u85 85),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3697⟩,⟨⟨(R u83 Z967 83),Z5847,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z2028,Z7007,Z2028,Z2028⟩,⟨(R Z2942 u89 89),(R Z7669 u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3884⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z6210,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u75 Z2224 75),(R (R Z7166 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3134,(R (R Z7760 u54 54) u118 118),Z3134,Z3134⟩,Z5017⟩⟩,⟨⟨⟨Z308,Z5267,Z308,Z308⟩,⟨(R u32 Z1631 32),(R Z6749 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7429 u54 54) u85 85) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3467⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5652,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1866 u68 68),(R (R (R Z6869 u54 54) u68 68) u118 118),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2674,(R (R (R Z7534 u54 54) u82 82) u118 118),Z2674,Z2674⟩,Z3763⟩,⟨⟨Z1096,(R (R Z5934 u54 54) u118 118),Z1096,Z1096⟩,⟨(R u112 Z2076 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z7688 u89 89),Z2991,Z2991⟩,Z4757⟩,⟨⟨(R u96 Z1440 96),Z6328,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z7206 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3182 u54 54),(R (R Z7790 u54 54) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5068⟩⟩,⟨⟨⟨Z375,Z5372,Z375,Z375⟩,⟨(R u96 Z1656 96),(R (R (R Z6788 u54 54) u68 68) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z7446,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3542⟩,⟨⟨Z706,Z5728,Z706,Z706⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z7560 u54 54) u82 82) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3828⟩,⟨⟨(R u83 Z1191 83),(R Z6006 u68 68),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2144,Z7079,Z2144,Z2144⟩,⟨Z3031,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3031,Z3031⟩,Z4859⟩,⟨⟨Z1484,(R Z6492 u85 85),Z1484,Z1484⟩,⟨Z2304,(R Z7242 u89 89),Z2304,Z2304⟩,⟨Z3259,(R (R Z7825 u54 54) u118 118),Z3259,Z3259⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5173,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1546 96),(R (R Z6610 u54 54) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,Z7277,Z2337,Z2337⟩,Z3339⟩,⟨⟨Z504,Z5459,Z504,Z504⟩,⟨Z1760,(R (R Z6827 u68 68) u85 85),Z1760,Z1760⟩,⟨(R u112 Z2482 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3639⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5786,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2010,(R Z6985 u89 89),Z2010,Z2010⟩,⟨Z2865,(R (R (R Z7655 u54 54) u85 85) u118 118),Z2865,Z2865⟩,Z3870⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6150 u54 54) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2183,Z7136,Z2183,Z2183⟩,⟨Z3101,(R (R Z7736 u54 54) u118 118),Z3101,Z3101⟩,Z4955⟩⟩,⟨⟨⟨Z267,Z5242,Z267,Z267⟩,⟨(R u32 Z1582 32),(R (R Z6719 u68 68) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z7404 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3445⟩,⟨⟨(R Z588 u11 11),Z5540,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1828,(R (R (R Z6851 u54 54) u68 68) u118 118),Z1828,Z1828⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z7513 u82 82) u89 89),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3704⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5859,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2047 48),Z7012,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R Z7674 u85 85),Z2962,Z2962⟩,Z4148⟩,⟨⟨(R (R Z1385 u11 11) u19 19),(R (R Z6216 u54 54) u118 118),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2229,Z7171,Z2229,Z2229⟩,⟨Z3145,(R (R Z7771 u54 54) u118 118),Z3145,Z3145⟩,Z5056⟩⟩,⟨⟨⟨Z336,Z5293,Z336,Z336⟩,⟨(R u96 Z1643 96),(R Z6754 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z7433 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3493⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5692,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1892 u33 33),(R (R (R Z6877 u54 54) u68 68) u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2678 u115 115),(R Z7538 u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3769⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z5958 u68 68),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7036,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2995,(R Z7693 u89 89),Z2995,Z2995⟩,Z4773⟩,⟨⟨(R u96 Z1450 96),Z6348,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,Z7802,Z3207,Z3207⟩,Z5072⟩⟩,⟨⟨⟨Z382,Z5410,Z382,Z382⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6792 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2458 48),Z7453,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3559⟩,⟨⟨Z721,Z5737,Z721,Z721⟩,⟨Z1954,(R Z6935 u89 89),Z1954,Z1954⟩,⟨Z2797,(R (R Z7634 u85 85) u89 89),Z2797,Z2797⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),(R Z6026 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,(R Z7086 u82 82),Z2159,Z2159⟩,⟨Z3044,(R Z7711 u89 89),Z3044,Z3044⟩,Z4866⟩,⟨⟨Z1508,(R Z6532 u89 89),Z1508,Z1508⟩,⟨Z2309,(R Z7247 u89 89),Z2309,Z2309⟩,⟨Z3264,(R (R Z7834 u54 54) u118 118),Z3264,Z3264⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5186,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u96 Z1556 96),(R (R Z6636 u54 54) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,(R (R Z7283 u54 54) u118 118),Z2341,Z2341⟩,Z3392⟩,⟨⟨(R Z508 u73 73),Z5463,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1765,(R (R Z6832 u68 68) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z7488,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5811,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2018,(R Z6991 u89 89),Z2018,Z2018⟩,⟨Z2891,(R Z7659 u85 85),Z2891,Z2891⟩,Z3874⟩,⟨⟨Z1316,(R Z6186 u85 85),Z1316,Z1316⟩,⟨Z2189,Z7149,Z2189,Z2189⟩,⟨Z3107,(R (R Z7743 u54 54) u118 118),Z3107,Z3107⟩,Z4986⟩⟩,⟨⟨⟨Z291,Z5259,Z291,Z291⟩,⟨(R u96 Z1604 96),(R Z6724 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z7408 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨(R u75 Z595 75),Z5603,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1845,(R (R (R Z6858 u54 54) u68 68) u118 118),Z1845,Z1845⟩,⟨Z2647,(R (R Z7518 u82 82) u89 89),Z2647,Z2647⟩,Z3710⟩,⟨⟨(R u83 Z1022 83),Z5866,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u112 Z2061 112),Z7018,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,(R (R (R Z7679 u54 54) u85 85) u118 118),Z2978,Z2978⟩,Z4512⟩,⟨⟨(R u83 Z1404 83),Z6228,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u75 Z2233 75),Z7193,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3154,Z7779,Z3154,Z3154⟩,Z5060⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5305,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z6761 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R Z7438 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩,⟨⟨Z678,Z5707,Z678,Z678⟩,⟨Z1899,(R Z6882 u68 68),Z1899,Z1899⟩,⟨(R u49 Z2693 49),(R Z7544 u82 82),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3793⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z5970 u68 68),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2121,Z7043,Z2121,Z2121⟩,⟨Z2999,(R Z7698 u89 89),Z2999,Z2999⟩,Z4802⟩,⟨⟨(R u96 Z1458 96),(R Z6390 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z7231 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R (R Z7810 u54 54) u118 118),Z3222,Z3222⟩,Z5091⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5415,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1723,(R (R Z6799 u68 68) u82 82),Z1723,Z1723⟩,⟨(R u48 Z2467 48),Z7458,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3574⟩,⟨⟨Z739,Z5745,Z739,Z739⟩,⟨Z1968,(R (R Z6941 u54 54) u118 118),Z1968,Z1968⟩,⟨Z2821,(R (R Z7639 u85 85) u89 89),Z2821,Z2821⟩,Z3854⟩,⟨⟨(R u32 Z1218 32),(R Z6048 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2167,(R Z7093 u82 82),Z2167,Z2167⟩,⟨(R Z3050 u115 115),(R Z7717 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4904⟩,⟨⟨(R Z1516 u85 85),Z6548,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2313,(R (R Z7260 u54 54) u118 118),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7844 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5140⟩⟩⟩,⟨⟨⟨⟨Z159,Z5203,Z159,Z159⟩,⟨(R u32 Z1573 32),(R (R Z6682 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z7289,Z2345,Z2345⟩,Z3399⟩,⟨⟨(R u75 Z545 75),Z5480,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1796,(R (R Z6837 u68 68) u89 89),Z1796,Z1796⟩,⟨(R u113 Z2509 113),(R (R Z7504 u82 82) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3666⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5816,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2022,Z7002,Z2022,Z2022⟩,⟨(R u113 Z2927 113),(R Z7664 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩,⟨⟨Z1333,Z6198,Z1333,Z1333⟩,⟨(R Z2214 u11 11),(R (R Z7158 u54 54) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3121,(R (R Z7749 u54 54) u118 118),Z3121,Z3121⟩,Z5007⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5263,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1608 96),(R Z6729 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),(R Z7424 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3460⟩,⟨⟨Z622,Z5624,Z622,Z622⟩,⟨Z1852,(R Z6862 u68 68),Z1852,Z1852⟩,⟨Z2670,(R (R (R Z7526 u54 54) u82 82) u118 118),Z2670,Z2670⟩,Z3759⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5871,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u112 Z2070 112),Z7023,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,(R Z7683 u85 85),Z2986,Z2986⟩,Z4732⟩,⟨⟨(R u32 Z1425 32),(R Z6304 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z7199,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z7785,Z3158,Z3158⟩,Z5064⟩⟩,⟨⟨⟨Z357,Z5342,Z357,Z357⟩,⟨(R u96 Z1652 96),(R (R Z6781 u68 68) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R Z7442 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨Z702,Z5715,Z702,Z702⟩,⟨(R Z1919 u69 69),(R (R Z6896 u54 54) u118 118),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u49 Z2700 49),(R (R (R Z7552 u54 54) u82 82) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3821⟩,⟨⟨(R Z1174 u19 19),(R Z5990 u68 68),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R Z2135 u73 73),Z7052,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3018,(R Z7703 u89 89),Z3018,Z3018⟩,Z4831⟩,⟨⟨Z1476,(R (R Z6452 u85 85) u89 89),Z1476,Z1476⟩,⟨(R u112 Z2285 112),(R Z7236 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7816,Z3235,Z3235⟩,Z5100⟩⟩,⟨⟨⟨Z475,Z5432,Z475,Z475⟩,⟨Z1749,(R (R Z6805 u68 68) u82 82),Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R (R Z7469 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩,⟨⟨Z748,Z5750,Z748,Z748⟩,⟨Z1977,(R (R (R Z6954 u54 54) u82 82) u118 118),Z1977,Z1977⟩,⟨Z2828,(R Z7643 u85 85),Z2828,Z2828⟩,Z3860⟩,⟨⟨(R u96 Z1236 96),(R (R Z6081 u54 54) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2171,(R (R (R Z7113 u54 54) u85 85) u118 118),Z2171,Z2171⟩,⟨Z3075,(R (R (R Z7723 u54 54) u89 89) u118 118),Z3075,Z3075⟩,Z4911⟩,⟨⟨(R u32 Z1521 32),Z6578,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z7264,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7851,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24017 ok24017)
